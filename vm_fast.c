/**
 * @file vm_fast.c
 * @brief The virtual machine's fast dispatch loop
 *
 * vm_dispatch (vm.c) defines what every instruction does. vm_run_fast runs
 * the frequent case of the frequent ones - operands of the expected type, a
 * hit in the inline cache, room in the nursery and on the stack - with the
 * instruction pointer and stack pointers in locals, and leaves everything
 * else to it: an instruction that is not the frequent case goes to `slow`
 * before it has changed anything, which writes the locals back to vm and
 * returns, and vm_dispatch then executes that instruction in full (or finds
 * that the instruction pointer has run off the code, or reports the error).
 * So nothing here reports an error or runs a collection, except for the
 * primitives OP_PRIM calls.
 *
 * It only runs verified code: every opcode is a known one with all of its
 * operands present, jumps go to instruction boundaries, and the code ends in
 * an OP_COUNT word that goes to `slow` (see vm_registered_code_is_well_formed).
 * Stack bounds are not part of what the verifier checks, so they are checked
 * here.
 *
 * Rules for what follows:
 *   - `code`, `env` and the frame's `bp` mirror vm->code, vm->env and vm->bp,
 *     which are written whenever the locals are. vm->ip, vm->sp and vm->fp
 *     are stale while in the loop; SYNC_ROOTS brings up to date what a
 *     collection looks at, SYNC everything.
 *   - Allocation is by nursery_has_room and the inline allocators, which
 *     then cannot collect.
 */

#include "bytecode.h"
#include "context.h"
#include "env.h"
#include "eval_internal.h"
#include "prim_internal.h"
#include "primitives.h"
#include "vm_internal.h"
#include <stdint.h>
#include <string.h>

// The loop is one function with a label per opcode and an indirect jump at
// the end of each, rather than a switch: each jump then has its own history
// in the branch predictor. Both compilers vesper supports have the extension.

#define FIX_BOTH(a, b) ((a) & (b) & FIXNUM_TAG)
// A fixnum's payload shifted to the top of an int32_t: order and signed
// overflow then agree with those of the value.
#define FIX_HIGH(v) ((int32_t)((v) << 1))
#define FIX_FROM_HIGH(h) (((uint32_t)(h) >> 1) | FIXNUM_TAG)

static inline double vm_flonum(unsigned v)
{
    union {
        int64_t i;
        double d;
    } u = {.i = CELL_ID(v)};
    return u.d;
}

// A flonum or a fixnum as a double.
static inline bool vm_double_operand(unsigned v, double *out)
{
    if (IS_FIXNUM(v)) {
        *out = FIXNUM_VALUE(v);
        return true;
    }
    if (!IS_INEXACT(v))
        return false;
    *out = vm_flonum(v);
    return true;
}

// Both operands of + - or a comparison as doubles, at least one of them a
// flonum.
static inline bool vm_double_operands(unsigned a, unsigned b, double *x,
                                      double *y)
{
    return !FIX_BOTH(a, b) && vm_double_operand(a, x) &&
           vm_double_operand(b, y);
}

// The same for * and /, which exact zero is left out of: times or over a
// flonum it is exact zero.
static inline bool vm_double_factors(unsigned a, unsigned b, double *x,
                                       double *y)
{
    return a != MAKE_FIXNUM(0) && b != MAKE_FIXNUM(0) &&
           vm_double_operands(a, b, x, y);
}

// An ordinary primitive: vm_apply_special_primitive has nothing to say
// about it.
static inline bool vm_is_plain_primitive(unsigned prim_id)
{
    switch (prim_id) {
    case PLIST:
    case PVALUES:
    case PVECTOR:
    case PVECAPPEND:
    case PINTERACTIONENV:
        return false;
    default:
        return prim_id < PRIM_COUNT &&
               !(primitive_table[prim_id].flags & PRIM_SPECIAL);
    }
}

// The element vec[idx] of a vector (or, for a record, payload), or NULL if
// the operands are not a valid vector and a fixnum index in range.
static inline unsigned *vm_vector_slot(unsigned vec, unsigned idx)
{
    if (!IS_VECTOR(vec) || !IS_FIXNUM(idx))
        return NULL;
    vector_data *vd = GET_VECTOR_PTR(vec);
    if (!vector_data_well_formed(vd))
        return NULL;
    int32_t i = FIXNUM_VALUE(idx);
    return i >= 0 && (unsigned)i < vd->len ? &vd->data[i] : NULL;
}

// a op b for exact integers that fit an int64_t but not both a fixnum, or
// whose result does not: OP_ADD, OP_SUB, OP_MUL or OP_MOD. 0, which is no
// number, if they are something else, the result needs a bignum, or there is
// no room for it. Kept out of the loop, whose registers it would take.
static inline bool vm_int64_operand(unsigned v, int64_t *out)
{
    if (IS_FIXNUM(v))
        *out = FIXNUM_VALUE(v);
    else if (IS_NUM(v))
        *out = CELL_ID(v);
    else
        return false;
    return true;
}

__attribute__((noinline)) static unsigned vm_int64_arith(unsigned op,
                                                         unsigned a,
                                                         unsigned b)
{
    int64_t x, y, result;
    if (!vm_int64_operand(a, &x) || !vm_int64_operand(b, &y))
        return 0;
    switch (op) {
    case OP_ADD:
        if (__builtin_add_overflow(x, y, &result))
            return 0;
        break;
    case OP_SUB:
        if (__builtin_sub_overflow(x, y, &result))
            return 0;
        break;
    case OP_MUL:
        if (__builtin_mul_overflow(x, y, &result))
            return 0;
        break;
    case OP_MOD:
        if (y == 0)
            return 0;
        result = y == -1 ? 0 : x % y;
        if (result != 0 && (result ^ y) < 0)
            result += y;
        break;
    default:
        return 0;
    }
    if (FITS_FIXNUM(result))
        return MAKE_FIXNUM((int32_t)result);
    return nursery_has_room(1) ? store(result) : 0;
}

// -1, 0 or 1 as a is less than, equal to or greater than b, for the same
// kind of operands; 2 for any other.
__attribute__((noinline)) static int vm_int64_order(unsigned a, unsigned b)
{
    int64_t x, y;
    if (!vm_int64_operand(a, &x) || !vm_int64_operand(b, &y))
        return 2;
    return (x > y) - (x < y);
}

// Walk list for as long as it is a list of modest length: the pairs passed,
// and in *end what follows them, a pair if there are more.
static inline unsigned vm_short_list(unsigned list, unsigned *end)
{
    unsigned length = 0;
    for (; IS_PAIR(list) && length < 1000; list = CELL_CDR(list))
        length++;
    *end = list;
    return length;
}

// The names of valid formals (a b . rest), or just rest, as a list. The
// caller has made room for it.
static unsigned vm_copy_formals(unsigned formals)
{
    if (!IS_PAIR(formals))
        return alloc_cons(formals, 0);
    unsigned rest = vm_copy_formals(CELL_CDR(formals));
    return alloc_cons(CELL_CAR(formals), rest);
}

// The most arguments a call takes the short way when they become a list.
#define VM_FAST_ARGS 64

void vm_run_fast(vm_state *vm)
{
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Winitializer-overrides"
#elif defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Woverride-init"
#endif
    static const void *const labels[OP_COUNT + 1] = {
        [0 ... OP_COUNT] = &&slow,
        [OP_FIXNUM] = &&op_fixnum,
        [OP_CONST] = &&op_const,
        [OP_POP] = &&op_pop,
        [OP_DUP] = &&op_dup,
        [OP_LOOKUP_CACHED] = &&op_lookup_cached,
        [OP_SET] = &&op_set,
        [OP_SET_VOID] = &&op_set_void,
        [OP_CLOSURE] = &&op_closure,
        [OP_CALL] = &&op_call,
        [OP_TAILCALL] = &&op_tailcall,
        [OP_TAILCALL_TRMC] = &&op_tailcall_trmc,
        [OP_RECURSE] = &&op_recurse,
        [OP_CWV_FINISH] = &&op_cwv_finish,
        [OP_DEFINE] = &&op_define,
        [OP_LETREC_MARK] = &&op_letrec_mark,
        [OP_LETREC_DONE] = &&op_letrec_done,
        [OP_RETURN] = &&op_return,
        [OP_RETURN_LOCALS] = &&op_return_locals,
        [OP_JUMP] = &&op_jump,
        [OP_JUMPIF] = &&op_jumpif,
        [OP_JUMPIFNOT] = &&op_jumpifnot,
        [OP_JUMPIFNULL] = &&op_jumpifnull,
        [OP_JUMPIFNOTNULL] = &&op_jumpifnotnull,
        [OP_JUMPIFZERO] = &&op_jumpifzero,
        [OP_JUMPIFNOTZERO] = &&op_jumpifnotzero,
        [OP_GUARD_PRIMITIVE] = &&op_guard_primitive,
        [OP_PRIM] = &&op_prim,
        [OP_PUSHENV] = &&op_pushenv,
        [OP_POPENV] = &&op_popenv,
        [OP_LOCAL_GET] = &&op_local_get,
        [OP_LOCAL_GET0] = &&op_local_get0,
        [OP_LOCAL_GET1] = &&op_local_get1,
        [OP_LOCAL_GET2] = &&op_local_get2,
        [OP_LOCAL_GET3] = &&op_local_get3,
        [OP_LOCAL_SET_VOID] = &&op_local_set_void,
        [OP_RESERVE_LOCALS] = &&op_reserve_locals,
        [OP_TRMC_INIT] = &&op_trmc_init,
        [OP_TRMC_APPEND] = &&op_trmc_append,
        [OP_CAR] = &&op_car,
        [OP_CDR] = &&op_cdr,
        [OP_CAAR] = &&op_caar,
        [OP_CADR] = &&op_cadr,
        [OP_CDAR] = &&op_cdar,
        [OP_CDDR] = &&op_cddr,
        [OP_CONS] = &&op_cons,
        [OP_LIST1] = &&op_list1,
        [OP_LIST2] = &&op_list2,
        [OP_LIST3] = &&op_list3,
        [OP_SETCAR] = &&op_setcar,
        [OP_SETCDR] = &&op_setcdr,
        [OP_LISTP] = &&op_listp,
        [OP_LENGTH] = &&op_length,
        [OP_REVERSE] = &&op_reverse,
        [OP_NULLP] = &&op_nullp,
        [OP_PAIRP] = &&op_pairp,
        [OP_NOT] = &&op_not,
        [OP_SYMBOLP] = &&op_symbolp,
        [OP_VECTORP] = &&op_vectorp,
        [OP_STRINGP] = &&op_stringp,
        [OP_EQ] = &&op_eq,
        [OP_ADD1] = &&op_add1,
        [OP_SUB1] = &&op_sub1,
        [OP_ZEROP] = &&op_zerop,
        [OP_ABS] = &&op_abs,
        [OP_ADD] = &&op_add,
        [OP_SUB] = &&op_sub,
        [OP_MUL] = &&op_mul,
        [OP_DIV] = &&op_div,
        [OP_MOD] = &&op_mod,
        [OP_LT] = &&op_lt,
        [OP_GT] = &&op_gt,
        [OP_LE] = &&op_le,
        [OP_GE] = &&op_ge,
        [OP_NUMEQ] = &&op_numeq,
        [OP_LT_JUMPIFNOT] = &&op_lt_jumpifnot,
        [OP_GT_JUMPIFNOT] = &&op_gt_jumpifnot,
        [OP_LE_JUMPIFNOT] = &&op_le_jumpifnot,
        [OP_GE_JUMPIFNOT] = &&op_ge_jumpifnot,
        [OP_NUMEQ_JUMPIFNOT] = &&op_numeq_jumpifnot,
        [OP_VECTORREF] = &&op_vectorref,
        [OP_VECTORSET] = &&op_vectorset,
        [OP_VECTORLEN] = &&op_vectorlen,
        [OP_RECORDOF] = &&op_recordof,
        [OP_RECORDREF] = &&op_recordref,
    };
#if defined(__clang__)
#pragma clang diagnostic pop
#elif defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

    code_object *code = vm->code;
    unsigned env = vm->env;
    unsigned *stack = vm->stack;
    unsigned *limit = stack + vm->stack_cap;
    unsigned *pc = code->code + vm->ip;
    unsigned *sp = stack + vm->sp;
    unsigned *bp = stack + vm->bp;
    vm_frame *frames = vm->frames;
    vm_frame *fr = frames + vm->fp;
    // An activation about to begin (see call and enter), and a primitive about to be
    // applied (see apply_primitive).
    struct {
        code_object *code;
        unsigned env;
        unsigned argc;
        unsigned *args;
        unsigned *base;
        unsigned *next;
        bool tail;
    } to;
    unsigned fn;
    unsigned prim_id, prim_argc;

#define SYNC_ROOTS()                                                           \
    (vm->sp = (unsigned)(sp - stack), vm->fp = (unsigned)(fr - frames))
#define SYNC() (SYNC_ROOTS(), vm->ip = (unsigned)(pc - code->code))
#define NEXT goto *labels[*pc]
#define SLOW_UNLESS(cond)                                                      \
    do {                                                                       \
        if (__builtin_expect(!(cond), 0))                                      \
            goto slow;                                                         \
    } while (0)
#define NEED(n) SLOW_UNLESS(sp - stack >= (n))
#define ROOM(n) SLOW_UNLESS(limit - sp >= (n))
// The result of a predicate, which replaces the operands from `result` up;
// cond finds them there, just above the new top. One that only decides a
// branch goes straight to it.
#define PREDICATE_RESULT(size, result, cond)                                   \
    do {                                                                       \
        sp = (result);                                                         \
        bool holds_ = (cond);                                                  \
        pc += (size);                                                          \
        if (*pc == OP_JUMPIFNOT) {                                             \
            pc = holds_ ? pc + 2 : code->code + pc[1];                         \
            NEXT;                                                              \
        }                                                                      \
        *sp++ = holds_ ? CELL_ATOM_TRUE : CELL_ATOM_FALSE;                     \
        NEXT;                                                                  \
    } while (0)

    NEXT;

op_fixnum:
    ROOM(1);
    *sp++ = pc[1];
    pc += 2;
    NEXT;

op_const:
    // A constant that fits a fixnum was turned into OP_FIXNUM.
    SLOW_UNLESS(pc[1] < code->const_len);
    ROOM(1);
    *sp++ = code->constants[pc[1]];
    pc += 2;
    NEXT;

op_pop:
    NEED(1);
    sp--;
    pc++;
    NEXT;

op_dup:
    NEED(1);
    ROOM(1);
    *sp = sp[-1];
    sp++;
    pc++;
    NEXT;

op_lookup_cached: {
    // ic_lookup, for an instruction whose cache words have been filled: the
    // second one is then the name's stamp bucket.
    ROOM(1);
    const struct vm_ic_entry *e = &code->ic_entries[pc[2]];
    unsigned value;
    if (__builtin_expect((e->env == env || e->outer) &&
                             e->stamp == env_bind_stamps[pc[3]] + env_gc_epoch,
                         1))
        value = car(e->cell);
    else
        value = ic_lookup_slow(code, (unsigned)(pc + 2 - code->code), pc[1],
                               env);
    if (!IS_FIXNUM(value)) {
        SLOW_UNLESS(IS_CELL(value) || value == 0);
        int type = CELL_TYPE(value);
        if (type == BT_NUM)
            value = vm_unbox_fixnum_if_possible(value);
        else
            SLOW_UNLESS(value != TOK_ERROR && type != BT_BINDING_REF &&
                        type != BT_UNASSIGNED);
    }
    *sp++ = value;
    pc += 4;
    NEXT;
}

op_set:
op_set_void: {
    NEED(1);
    unsigned value = sp[-1];
    if (IS_FIXNUM(value)) {
        SLOW_UNLESS(nursery_has_room(1));
        value = store(FIXNUM_VALUE(value));
    }
    unsigned cell =
        ic_set_cell(code, (unsigned)(pc + 2 - code->code), pc[1], env);
    SLOW_UNLESS(cell);
    unsigned old = car(cell);
    SLOW_UNLESS(!IS_BINDING_REF(old) && !IS_BUILTIN(old));
    cell_set_car(cell, value);
    if (*pc == OP_SET)
        sp[-1] = old == CELL_UNASSIGNED ? CELL_UNSPECIFIC : old;
    else
        sp--;
    pc += 4;
    NEXT;
}

op_closure: {
    ROOM(1);
    SLOW_UNLESS(pc[1] < code->children_len && nursery_has_room(2));
    code_object *child = code->children[pc[1]];
    SLOW_UNLESS(child && child->verified);
    unsigned marker = ctx.nursery_ptr;
    ctx.nursery_ptr += 2;
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = child;
    init_cons(marker + 1, marker, env);
    CELL_TYPE(marker + 1) = BT_VMCLOSURE;
    *sp++ = marker + 1;
    pc += 2;
    NEXT;
}

op_tailcall_trmc:
    // While nothing is pending this is an ordinary tail call.
    if (code->trmc_mode != TRMC_MODE_NONE) {
        unsigned *pending = bp + code->trmc_slot +
                            (code->trmc_mode == TRMC_MODE_HOLE);
        SLOW_UNLESS(pending < sp && *pending == 0);
    }
op_tailcall:
    // Outside any frame a tail call pushes one, like OP_CALL.
    SLOW_UNLESS(fr > frames);
op_call: {
    unsigned argc = pc[1];
    SLOW_UNLESS((size_t)(sp - stack) > argc);
    to.args = to.base = sp - 1 - argc;
    to.next = pc + 2;
    to.tail = *pc != OP_CALL;
    fn = sp[-1];
    to.argc = argc;
}
call:
    // Apply fn to the to.argc values at to.args, from where they may have to
    // be moved down to to.base. The slot after them is free. Nothing has been
    // changed yet, so this can still leave for `slow`.
    if (!vm_is_closure_cell(fn)) {
        SLOW_UNLESS(IS_BUILTIN(fn));
        prim_id = (unsigned)CELL_ID(fn);
        SLOW_UNLESS(vm_is_plain_primitive(prim_id));
        prim_argc = to.argc;
        if (to.args != to.base)
            memmove(to.base, to.args, prim_argc * sizeof(*to.base));
        sp = to.base + prim_argc;
        pc = to.next;
        goto apply_primitive;
    }
    SLOW_UNLESS(to.tail || fr < frames + vm->frames_cap);
    to.code = GET_CLOSURE_CODE(fn);
    SLOW_UNLESS(to.code);
    to.env = GET_CLOSURE_ENV(fn);
    if (to.code->fast_argc != to.argc) {
        // The extra arguments become a list, which takes one slot: that of
        // the first of them, or the free one. A cell for each of these and to
        // box it, or for each argument, to box it and to name it; and four
        // for the rest list's name and value, the frame and its link.
        unsigned fixed = to.code->arity;
        SLOW_UNLESS(to.code->fast_rest && to.argc >= fixed &&
                    to.argc <= VM_FAST_ARGS &&
                    nursery_has_room(3 * to.argc + 4));
        unsigned rest = 0;
        while (to.argc > fixed)
            rest = alloc_cons(ensure_boxed(to.args[--to.argc]), rest);
        to.args[to.argc++] = rest;
    } else {
        SLOW_UNLESS(to.code->use_locals ||
                    (to.argc <= VM_FAST_ARGS &&
                     nursery_has_room(2 * to.argc + 2)));
    }
enter:
    // Enter to.code in to.env with the to.argc arguments at to.args, all that
    // is above to.base being done with, to return to to.next. A tail call has
    // a frame to return through already; another has room to push one.
    if (!to.code->use_locals) {
        // The parameters live in an environment frame, which holds boxed
        // integers: one cell per argument, at most one more to box it, and
        // two for the frame and its link.
        unsigned list = 0;
        for (unsigned i = to.argc; i-- > 0;)
            list = alloc_cons(ensure_boxed(to.args[i]), list);
        unsigned names = to.code->constants[to.code->params];
        if (to.code->has_rest)
            names = vm_copy_formals(names);
        to.env = alloc_cons(alloc_cons(names, list), to.env);
        to.argc = 0;
    }
    if (to.tail) {
        // Drop the caller's locals.
        if (code->use_locals)
            to.base = bp;
    } else {
        fr->code = code;
        fr->ip = (unsigned)(to.next - code->code);
        fr->bp = (unsigned)(bp - stack);
        fr->sp = (unsigned)(to.base - stack);
        fr->env = env;
        fr++;
    }
    if (to.args != to.base) {
        for (unsigned i = 0; i < to.argc; i++)
            to.base[i] = to.args[i];
    }
    sp = to.base + to.argc;
    if (to.code->use_locals)
        bp = to.base;
    vm->bp = (unsigned)(bp - stack);
    vm->env = env = to.env;
    vm->code = code = to.code;
    pc = code->code;
    NEXT;

op_cwv_finish: {
    // Stack: [.., consumer, producer-result]. Unpack the result where the
    // consumer is and tail call that with it.
    SLOW_UNLESS(fr > frames);
    NEED(2);
    unsigned consumer = sp[-2], result = sp[-1];
    SLOW_UNLESS(vm_is_closure_cell(consumer));
    to.code = GET_CLOSURE_CODE(consumer);
    SLOW_UNLESS(to.code);
    to.env = GET_CLOSURE_ENV(consumer);
    to.args = to.base = sp - 2;
    to.next = pc + 1;
    to.tail = true;
    to.argc = 1;
    if (IS_MULTIVAL(result)) {
        unsigned count = to.code->fast_argc, rest = CELL_CAR(result);
        SLOW_UNLESS(count <= VM_FAST_ARGS);
        ROOM(count);
        // The operands are overwritten only once all is known to be well.
        for (unsigned i = 0; i < count; i++, rest = CELL_CDR(rest)) {
            SLOW_UNLESS(IS_PAIR(rest));
            sp[i] = CELL_CAR(rest);
        }
        SLOW_UNLESS(rest == 0 &&
                    (to.code->use_locals || nursery_has_room(2 * count + 2)));
        for (unsigned i = 0; i < count; i++)
            to.args[i] = sp[i];
        to.argc = count;
    } else {
        SLOW_UNLESS(to.code->fast_argc == 1 &&
                    (to.code->use_locals || nursery_has_room(4)));
        to.args[0] = result;
    }
    goto enter;
}

op_recurse: {
    // target argc depth: call this very closure again, in place.
    unsigned argc = pc[2];
    unsigned depth = pc[3];
    SLOW_UNLESS((size_t)(sp - stack) > argc);
    fn = sp[-1];
    SLOW_UNLESS(code->use_locals && code->fast_argc == argc &&
                vm_is_closure_cell(fn) && GET_CLOSURE_CODE(fn) == code);
    unsigned entry_env = env;
    for (; depth && IS_PAIR(entry_env); depth--)
        entry_env = cdr(entry_env);
    SLOW_UNLESS(!depth && GET_CLOSURE_ENV(fn) == entry_env);
    unsigned extra = code->trmc_mode == TRMC_MODE_HOLE   ? 2
                     : code->trmc_mode == TRMC_MODE_FOLD ? 1
                                                         : 0;
    unsigned *args = sp - 1 - argc;
    SLOW_UNLESS(args >= bp && (size_t)(args - bp) >= (size_t)argc + extra);
    for (unsigned i = 0; i < argc; i++)
        bp[i] = args[i];
    sp = bp + argc + extra;
    vm->env = env = entry_env;
    pc = code->code + pc[1];
    NEXT;
}

op_return:
    // The value stays on top; nothing of this activation is below it.
    SLOW_UNLESS(fr > frames);
    NEED(1);
    goto pop_frame;

op_return_locals: {
    SLOW_UNLESS(fr > frames);
    NEED(1);
    unsigned value = sp[-1];
    if (code->trmc_mode != TRMC_MODE_NONE) {
        unsigned *acc = bp + code->trmc_slot;
        SLOW_UNLESS(acc + 1 < sp);
        if (code->trmc_mode == TRMC_MODE_HOLE) {
            SLOW_UNLESS(acc + 2 < sp);
            // Close the list built so far, if any, with the value.
            unsigned last = acc[1];
            if (last) {
                SLOW_UNLESS(IS_PAIR(last));
                cell_set_cdr(last, value);
                value = acc[0];
            }
        } else {
            SLOW_UNLESS(acc[0] == 0);
        }
    }
    sp = stack + fr[-1].sp;
    *sp++ = value;
}
pop_frame:
    fr--;
    vm->code = code = fr->code;
    vm->env = env = fr->env;
    vm->bp = fr->bp;
    bp = stack + fr->bp;
    pc = code->code + fr->ip;
    // error_return_code is never verified, and runs in vm_dispatch.
    SLOW_UNLESS(code->verified);
    NEXT;

op_jump:
    pc = code->code + pc[1];
    NEXT;

op_jumpif:
    NEED(1);
    pc = IS_FALSE(*--sp) ? pc + 2 : code->code + pc[1];
    NEXT;

op_jumpifnot:
    NEED(1);
    pc = IS_FALSE(*--sp) ? code->code + pc[1] : pc + 2;
    NEXT;

op_jumpifnull:
    NEED(1);
    pc = IS_NIL(*--sp) ? code->code + pc[1] : pc + 2;
    NEXT;

op_jumpifnotnull:
    NEED(1);
    pc = IS_NIL(*--sp) ? pc + 2 : code->code + pc[1];
    NEXT;

op_jumpifzero:
    NEED(1);
    SLOW_UNLESS(IS_FIXNUM(sp[-1]));
    pc = *--sp == MAKE_FIXNUM(0) ? code->code + pc[1] : pc + 2;
    NEXT;

op_jumpifnotzero:
    NEED(1);
    SLOW_UNLESS(IS_FIXNUM(sp[-1]));
    pc = *--sp == MAKE_FIXNUM(0) ? pc + 2 : code->code + pc[1];
    NEXT;

op_guard_primitive:
    if (__builtin_expect(!env_primitive_guard_stable(pc[2]), 0)) {
        // Reassigned at some time, or an alias (a macro's renamed reference):
        // look at what the name holds now.
        fn = ic_lookup(code, (unsigned)(pc + 6 - code->code), pc[2], env);
        SLOW_UNLESS(fn != TOK_ERROR && IS_BUILTIN(fn) && CELL_ID(fn) == pc[3]);
    }
    pc += 8;
    NEXT;

op_define: {
    NEED(1);
    // A cell to box the value, and what env_define_local takes.
    SLOW_UNLESS(nursery_has_room(1 + ENV_DEFINE_LOCAL_CELLS));
    unsigned value = ensure_boxed(sp[-1]);
    SLOW_UNLESS(env_define_local(pc[1], value, env));
    sp--;
    pc += 2;
    NEXT;
}

op_letrec_mark:
    SLOW_UNLESS(vm->letrec_depth < vm->letrec_cap);
    vm->letrecs[vm->letrec_depth].frame = env;
    vm->letrecs[vm->letrec_depth].count = pc[1];
    vm->letrec_depth++;
    pc += 2;
    NEXT;

op_letrec_done:
    SLOW_UNLESS(vm->letrec_depth);
    vm->letrec_depth--;
    pc++;
    NEXT;

op_prim:
    prim_id = pc[1];
    prim_argc = pc[2] & ~PRIM_TAIL_FLAG;
    // A call in tail position may have to freeze the accumulator first
    // (vm_prepare_tailcall).
    SLOW_UNLESS(!(pc[2] & PRIM_TAIL_FLAG) || code->trmc_mode == TRMC_MODE_NONE);
    SLOW_UNLESS((size_t)(sp - stack) >= prim_argc);
    ROOM(1);
    if (__builtin_expect(!vm_is_plain_primitive(prim_id), 0)) {
        if (prim_id == PVALUES)
            goto prim_values;
        if (prim_id == PCALLWITHVALUES)
            goto prim_call_with_values;
        if (prim_id == PAPPLY)
            goto prim_apply;
        goto slow;
    }
    pc += 3;
apply_primitive: {
    // An ordinary primitive, applied as vm_dispatch would, to the prim_argc
    // values on top of the stack.
    SYNC();
    unsigned *argv = sp - prim_argc;
    if (!(primitive_table[prim_id].flags & PRIM_FIXNUM_ARGS)) {
        for (unsigned i = 0; i < prim_argc; i++)
            argv[i] = ensure_boxed(argv[i]);
    }
    unsigned result = apply_primitive_argv(prim_id, prim_argc, argv);
    sp = argv;
    if (__builtin_expect(result == TOK_ERROR, 0)) {
        vm->sp = (unsigned)(sp - stack);
        vm_signal_error(vm, ctx.last_error[0] ? ctx.last_error
                                             : "primitive error");
        return;
    }
    env = vm->env; // moved, if there was a collection
    *sp++ = result;
    NEXT;
}

prim_apply: {
    // Spread the arguments above the stack, and call from there.
    SLOW_UNLESS(prim_argc >= 2);
    to.base = sp - prim_argc;
    to.args = sp;
    to.argc = prim_argc - 2;
    to.next = pc + 3;
    to.tail = (pc[2] & PRIM_TAIL_FLAG) && fr > frames;
    fn = to.base[0];
    unsigned rest = sp[-1];
    SLOW_UNLESS(limit - sp > (ptrdiff_t)to.argc);
    for (unsigned i = 0; i < to.argc; i++)
        sp[i] = to.base[i + 1];
    // One slot has to stay free.
    for (; IS_PAIR(rest); rest = CELL_CDR(rest)) {
        SLOW_UNLESS(limit - sp > (ptrdiff_t)to.argc + 1);
        sp[to.argc++] = CELL_CAR(rest);
    }
    SLOW_UNLESS(IS_NIL(rest));
    goto call;
}

prim_values: {
    if (prim_argc != 1) {
        SLOW_UNLESS(prim_argc && prim_argc <= VM_FAST_ARGS &&
                    nursery_has_room(2 * prim_argc + 1));
        unsigned list = 0;
        for (unsigned i = 0; i < prim_argc; i++)
            list = alloc_cons(ensure_boxed(*--sp), list);
        list = alloc_cons(list, 0);
        CELL_TYPE(list) = BT_MULTIVAL;
        *sp++ = list;
    }
    pc += 3;
    NEXT;
}

prim_call_with_values: {
    // As vm_handle_call_with_values: the producer returns to the finisher,
    // which finds the consumer below the result.
    SLOW_UNLESS(prim_argc == 2 && frames + vm->frames_cap - fr >= 2);
    unsigned producer = sp[-2], consumer = sp[-1];
    SLOW_UNLESS(vm_is_closure_cell(producer));
    to.code = GET_CLOSURE_CODE(producer);
    code_object *finish = cwv_finish_code;
    SLOW_UNLESS(to.code && to.code->fast_argc == 0 && finish &&
                finish->verified &&
                (to.code->use_locals || nursery_has_room(2)));
    to.env = GET_CLOSURE_ENV(producer);
    to.tail = false;
    to.argc = 0;
    sp -= 2;
    if ((pc[2] & PRIM_TAIL_FLAG) && fr > frames) {
        if (fr[-1].sp <= (unsigned)(sp - stack))
            sp = stack + fr[-1].sp;
    } else {
        fr->code = code;
        fr->ip = (unsigned)(pc + 3 - code->code);
        fr->bp = (unsigned)(bp - stack);
        fr->sp = (unsigned)(sp - stack);
        fr->env = env;
        fr++;
    }
    *sp++ = consumer;
    to.args = to.base = sp;
    vm->code = code = finish;
    to.next = code->code;
    goto enter;
}

op_pushenv: {
    SLOW_UNLESS(nursery_has_room(2));
    vm->env = env = alloc_cons(alloc_cons(0, 0), env);
    pc++;
    NEXT;
}

op_popenv:
    SLOW_UNLESS(env && (vm->letrec_depth == 0 ||
                        vm->letrecs[vm->letrec_depth - 1].frame != env));
    vm->env = env = cdr(env);
    pc++;
    NEXT;

op_local_get0:
    SLOW_UNLESS(bp < sp && sp < limit);
    *sp++ = bp[0];
    pc++;
    NEXT;

op_local_get1:
    SLOW_UNLESS(bp + 1 < sp && sp < limit);
    *sp++ = bp[1];
    pc++;
    NEXT;

op_local_get2:
    SLOW_UNLESS(bp + 2 < sp && sp < limit);
    *sp++ = bp[2];
    pc++;
    NEXT;

op_local_get3:
    SLOW_UNLESS(bp + 3 < sp && sp < limit);
    *sp++ = bp[3];
    pc++;
    NEXT;

op_local_get:
    SLOW_UNLESS(bp + pc[1] < sp && sp < limit);
    *sp = bp[pc[1]];
    sp++;
    pc += 2;
    NEXT;

op_local_set_void:
    SLOW_UNLESS(bp + pc[1] < sp - 1);
    bp[pc[1]] = *--sp;
    pc += 2;
    NEXT;

op_reserve_locals: {
    unsigned n = pc[1];
    SLOW_UNLESS((size_t)(limit - sp) >= n);
    for (unsigned i = 0; i < n; i++)
        *sp++ = 0;
    pc += 2;
    NEXT;
}

op_trmc_init:
    ROOM(2);
    *sp++ = 0;
    if (code->trmc_mode == TRMC_MODE_HOLE)
        *sp++ = 0;
    pc++;
    NEXT;

op_trmc_append: {
    unsigned *acc = bp + code->trmc_slot;
    SLOW_UNLESS(acc + 2 < sp && nursery_has_room(1));
    unsigned last = acc[1];
    SLOW_UNLESS(last == 0 || IS_PAIR(last));
    unsigned cell = alloc_cons(*--sp, 0);
    if (last)
        cell_set_cdr(last, cell);
    else
        acc[0] = cell;
    acc[1] = cell;
    pc++;
    NEXT;
}

op_car:
    NEED(1);
    SLOW_UNLESS(IS_PAIR(sp[-1]));
    sp[-1] = car(sp[-1]);
    pc++;
    NEXT;

op_cdr:
    NEED(1);
    SLOW_UNLESS(IS_PAIR(sp[-1]));
    sp[-1] = cdr(sp[-1]);
    pc++;
    NEXT;

#define CXR(outer, inner)                                                      \
    do {                                                                       \
        NEED(1);                                                               \
        SLOW_UNLESS(IS_PAIR(sp[-1]));                                          \
        unsigned pair_ = inner(sp[-1]);                                        \
        SLOW_UNLESS(IS_PAIR(pair_));                                           \
        sp[-1] = outer(pair_);                                                 \
        pc++;                                                                  \
        NEXT;                                                                  \
    } while (0)
op_caar:
    CXR(car, car);
op_cadr:
    CXR(car, cdr);
op_cdar:
    CXR(cdr, car);
op_cddr:
    CXR(cdr, cdr);
#undef CXR

op_cons:
    NEED(2);
    SLOW_UNLESS(nursery_has_room(1));
    sp[-2] = alloc_cons(sp[-2], sp[-1]);
    sp--;
    pc++;
    NEXT;

op_list1:
    NEED(1);
    SLOW_UNLESS(nursery_has_room(1));
    sp[-1] = alloc_cons(sp[-1], 0);
    pc++;
    NEXT;

op_list2:
    NEED(2);
    SLOW_UNLESS(nursery_has_room(2));
    sp[-2] = alloc_cons(sp[-2], alloc_cons(sp[-1], 0));
    sp--;
    pc++;
    NEXT;

op_list3:
    NEED(3);
    SLOW_UNLESS(nursery_has_room(3));
    sp[-3] = alloc_cons(sp[-3], alloc_cons(sp[-2], alloc_cons(sp[-1], 0)));
    sp -= 2;
    pc++;
    NEXT;

op_setcar:
    NEED(2);
    SLOW_UNLESS(IS_PAIR(sp[-2]));
    cell_set_car(sp[-2], sp[-1]);
    sp--;
    sp[-1] = CELL_UNSPECIFIC;
    pc++;
    NEXT;

op_setcdr:
    NEED(2);
    SLOW_UNLESS(IS_PAIR(sp[-2]));
    cell_set_cdr(sp[-2], sp[-1]);
    sp--;
    sp[-1] = CELL_UNSPECIFIC;
    pc++;
    NEXT;

op_listp: {
    NEED(1);
    unsigned end;
    vm_short_list(sp[-1], &end);
    SLOW_UNLESS(!IS_PAIR(end));
    PREDICATE_RESULT(1, sp - 1, end == 0);
}

op_length: {
    NEED(1);
    unsigned end;
    unsigned length = vm_short_list(sp[-1], &end);
    SLOW_UNLESS(end == 0);
    sp[-1] = MAKE_FIXNUM((int32_t)length);
    pc++;
    NEXT;
}

op_reverse: {
    NEED(1);
    unsigned end;
    unsigned length = vm_short_list(sp[-1], &end);
    SLOW_UNLESS(end == 0 && nursery_has_room(length));
    unsigned reversed = 0;
    for (unsigned rest = sp[-1]; rest; rest = CELL_CDR(rest))
        reversed = alloc_cons(CELL_CAR(rest), reversed);
    sp[-1] = reversed;
    pc++;
    NEXT;
}

op_nullp:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_NIL(*sp));

op_pairp:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_PAIR(*sp));

op_not:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_FALSE(*sp));

op_symbolp:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_SYMBOL(*sp));

op_vectorp:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_VECTOR(*sp));

op_stringp:
    NEED(1);
    PREDICATE_RESULT(1, sp - 1, IS_STRING(*sp));

op_eq:
    NEED(2);
    PREDICATE_RESULT(1, sp - 2, vm_eq(sp[0], sp[1]));

op_add1: {
    int32_t sum;
    NEED(1);
    if (__builtin_expect(
            IS_FIXNUM(sp[-1]) &&
                !__builtin_add_overflow(FIX_HIGH(sp[-1]), 2, &sum),
            1)) {
        sp[-1] = FIX_FROM_HIGH(sum);
    } else {
        unsigned wide = vm_int64_arith(OP_ADD, sp[-1], MAKE_FIXNUM(1));
        SLOW_UNLESS(wide);
        sp[-1] = wide;
    }
    pc++;
    NEXT;
}

op_sub1: {
    int32_t difference;
    NEED(1);
    if (__builtin_expect(
            IS_FIXNUM(sp[-1]) &&
                !__builtin_sub_overflow(FIX_HIGH(sp[-1]), 2, &difference),
            1)) {
        sp[-1] = FIX_FROM_HIGH(difference);
    } else {
        unsigned wide = vm_int64_arith(OP_SUB, sp[-1], MAKE_FIXNUM(1));
        SLOW_UNLESS(wide);
        sp[-1] = wide;
    }
    pc++;
    NEXT;
}

op_zerop:
    NEED(1);
    SLOW_UNLESS(IS_FIXNUM(sp[-1]) || IS_NUM(sp[-1]) || IS_INEXACT(sp[-1]));
    PREDICATE_RESULT(1, sp - 1,
                     IS_FIXNUM(*sp) ? *sp == MAKE_FIXNUM(0)
                     : IS_NUM(*sp)  ? CELL_ID(*sp) == 0
                                    : vm_flonum(*sp) == 0);

op_abs: {
    NEED(1);
    unsigned value = sp[-1];
    if (IS_FIXNUM(value)) {
        SLOW_UNLESS(value != MAKE_FIXNUM(FIXNUM_MIN));
        if (FIXNUM_VALUE(value) < 0)
            sp[-1] = MAKE_FIXNUM(-FIXNUM_VALUE(value));
    } else {
        SLOW_UNLESS(IS_INEXACT(value) && nursery_has_room(1));
        sp[-1] = store_inexact(fabs(vm_flonum(value)));
    }
    pc++;
    NEXT;
}

// + and -: fixnums, doubles, or integers of up to 64 bits.
#define ADDITIVE(opcode, overflows, op)                                                \
    do {                                                                       \
        NEED(2);                                                               \
        unsigned a_ = sp[-2], b_ = sp[-1];                                     \
        int32_t high_;                                                         \
        double x_, y_;                                                         \
        if (__builtin_expect(FIX_BOTH(a_, b_) &&                               \
                                 !overflows(FIX_HIGH(a_), FIX_HIGH(b_), &high_), \
                             1)) {                                             \
            sp[-2] = FIX_FROM_HIGH(high_);                                     \
        } else if (vm_double_operands(a_, b_, &x_, &y_)) {                     \
            SLOW_UNLESS(nursery_has_room(1));                                  \
            sp[-2] = store_inexact(x_ op y_);                                  \
        } else {                                                               \
            unsigned wide_ = vm_int64_arith(opcode, a_, b_);                   \
            SLOW_UNLESS(wide_);                                                \
            sp[-2] = wide_;                                                    \
        }                                                                      \
        sp--;                                                                  \
        pc++;                                                                  \
        NEXT;                                                                  \
    } while (0)
op_add:
    ADDITIVE(OP_ADD, __builtin_add_overflow, +);
op_sub:
    ADDITIVE(OP_SUB, __builtin_sub_overflow, -);
#undef ADDITIVE

op_mul: {
    NEED(2);
    unsigned a = sp[-2], b = sp[-1];
    double x, y;
    int32_t product; // FIX_HIGH of it
    if (__builtin_expect(FIX_BOTH(a, b) &&
                             !__builtin_mul_overflow(FIX_HIGH(a),
                                                     FIXNUM_VALUE(b), &product),
                         1)) {
        sp[-2] = FIX_FROM_HIGH(product);
    } else if (vm_double_factors(a, b, &x, &y)) {
        SLOW_UNLESS(nursery_has_room(1));
        sp[-2] = store_inexact(x * y);
    } else {
        unsigned wide = vm_int64_arith(OP_MUL, a, b);
        SLOW_UNLESS(wide);
        sp[-2] = wide;
    }
    sp--;
    pc++;
    NEXT;
}

op_div: {
    NEED(2);
    double x, y;
    SLOW_UNLESS(vm_double_factors(sp[-2], sp[-1], &x, &y) && y != 0 &&
                nursery_has_room(1));
    sp[-2] = store_inexact(x / y);
    sp--;
    pc++;
    NEXT;
}

op_mod: {
    NEED(2);
    unsigned a = sp[-2], b = sp[-1];
    if (__builtin_expect(FIX_BOTH(a, b) && b != MAKE_FIXNUM(0), 1)) {
        int32_t divisor = FIXNUM_VALUE(b);
        int32_t r = FIXNUM_VALUE(a) % divisor;
        if (r != 0 && (r ^ divisor) < 0)
            r += divisor;
        sp[-2] = MAKE_FIXNUM(r);
    } else {
        unsigned wide = vm_int64_arith(OP_MOD, a, b);
        SLOW_UNLESS(wide);
        sp[-2] = wide;
    }
    sp--;
    pc++;
    NEXT;
}

// A comparison: `holds` is set from fixnums, doubles or 64-bit integers.
#define COMPARE(op)                                                            \
    do {                                                                       \
        NEED(2);                                                               \
        unsigned a_ = sp[-2], b_ = sp[-1];                                     \
        if (__builtin_expect(FIX_BOTH(a_, b_), 1)) {                           \
            holds = FIX_HIGH(a_) op FIX_HIGH(b_);                              \
        } else {                                                               \
            double x_, y_;                                                     \
            if (vm_double_operands(a_, b_, &x_, &y_)) {                        \
                holds = x_ op y_;                                              \
            } else {                                                           \
                int order_ = vm_int64_order(a_, b_);                           \
                SLOW_UNLESS(order_ != 2);                                      \
                holds = order_ op 0;                                           \
            }                                                                  \
        }                                                                      \
    } while (0)
#define COMPARE_OPCODES(name, op)                                              \
    op_##name:                                                                 \
    {                                                                          \
        bool holds;                                                            \
        COMPARE(op);                                                           \
        PREDICATE_RESULT(1, sp - 2, holds);                                    \
    }                                                                          \
    op_##name##_jumpifnot:                                                     \
    {                                                                          \
        bool holds;                                                            \
        COMPARE(op);                                                           \
        sp -= 2;                                                               \
        pc = holds ? pc + 2 : code->code + pc[1];                              \
        NEXT;                                                                  \
    }
COMPARE_OPCODES(lt, <)
COMPARE_OPCODES(gt, >)
COMPARE_OPCODES(le, <=)
COMPARE_OPCODES(ge, >=)
COMPARE_OPCODES(numeq, ==)
#undef COMPARE_OPCODES
#undef COMPARE

op_vectorref: {
    NEED(2);
    const unsigned *slot = vm_vector_slot(sp[-2], sp[-1]);
    SLOW_UNLESS(slot);
    sp[-2] = vm_unbox_fixnum_if_possible(*slot);
    sp--;
    pc++;
    NEXT;
}

op_vectorset: {
    NEED(3);
    unsigned *slot = vm_vector_slot(sp[-3], sp[-2]);
    SLOW_UNLESS(slot);
    unsigned value = sp[-1];
    if (IS_FIXNUM(value)) {
        SLOW_UNLESS(nursery_has_room(1));
        value = store(FIXNUM_VALUE(value));
    }
    write_barrier(sp[-3], value);
    *slot = value;
    sp -= 2;
    sp[-1] = CELL_UNSPECIFIC;
    pc++;
    NEXT;
}

op_vectorlen: {
    NEED(1);
    SLOW_UNLESS(IS_VECTOR(sp[-1]));
    const vector_data *vd = GET_VECTOR_PTR(sp[-1]);
    SLOW_UNLESS(vector_data_well_formed(vd) && vd->len <= FIXNUM_MAX);
    sp[-1] = MAKE_FIXNUM(vd->len);
    pc++;
    NEXT;
}

op_recordof:
    NEED(2);
    PREDICATE_RESULT(1, sp - 2, record_of_type(sp[0], sp[1]));

op_recordref: {
    NEED(4);
    unsigned rec = sp[-4], idx = sp[-2];
    SLOW_UNLESS(IS_FIXNUM(idx) && record_of_type(rec, sp[-3]));
    const vector_data *vd = GET_VECTOR_PTR(rec);
    int32_t i = FIXNUM_VALUE(idx);
    SLOW_UNLESS(i >= 0 && (unsigned)i < vd->len - RECORD_FIELDS_START);
    sp -= 3;
    sp[-1] = vm_unbox_fixnum_if_possible(vd->data[RECORD_FIELDS_START + i]);
    pc++;
    NEXT;
}

slow:
    SYNC();
#undef SYNC_ROOTS
#undef SYNC
#undef NEXT
#undef SLOW_UNLESS
#undef NEED
#undef ROOM
#undef PREDICATE_RESULT
}
