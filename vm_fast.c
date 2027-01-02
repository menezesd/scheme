/**
 * @file vm_fast.c
 * @brief The virtual machine's fast dispatch loop
 *
 * vm_dispatch (vm.c) defines what every instruction does. vm_run_fast runs
 * translated code (vm_internal.h, vm_translate.c) and handles the frequent
 * case of the frequent instructions - operands of the expected type, a hit
 * in the inline cache, room in the nursery and on the stack - with the
 * instruction pointer and stack pointers in locals. Everything else it
 * leaves to vm_dispatch: an instruction that is not the frequent case goes
 * to `slow` before it has changed anything, which writes the locals back to
 * vm and returns, and vm_dispatch then executes the bytecode instruction it
 * stands for in full, or reports the error. So nothing here reports an error
 * or runs a collection, except for the primitives it calls.
 *
 * The translator has proved the bounds of the stack within an activation:
 * they are checked here only where one begins (max_stack).
 *
 * Rules for what follows:
 *   - vm's own registers are stale while in the loop. SYNC writes the locals
 *     back to them, before leaving it or calling a primitive.
 *   - Allocation is by nursery_has_room and the inline allocators, which
 *     then cannot collect.
 */

#include "bytecode.h"
#include "context.h"
#include "env.h"
#include "eval_internal.h"
#include "prim_internal.h"
#include "primitives.h"
#include "utf8.h"
#include "vm_internal.h"
#include <math.h>
#include <stdint.h>
#include <string.h>

// ============================================================================
// Operations
// ============================================================================
//
// What the unary and binary instructions compute. Each returns false, having
// changed nothing, for a case the loop leaves to vm_dispatch. Tests and
// comparisons return an answer instead.

// The type tests here are of values the program holds, which are fixnums or
// cells: IS_CELL's test for numbers that are neither is not needed.
static inline bool has_type(unsigned v, int type)
{
    return !IS_FIXNUM(v) && CELL_TYPE(v) == type;
}

// The cell of a pair, or NULL if v is something else.
static inline const cons_cell *pair_cell(unsigned v)
{
    if (IS_FIXNUM(v))
        return NULL;
    const cons_cell *cell = &cons_cells[v];
    return cell->type == BT_CONS ? cell : NULL;
}

static inline bool is_pair(unsigned v)
{
    return pair_cell(v) != NULL;
}

static inline bool is_vector(unsigned v)
{
    return has_type(v, BT_VECTOR);
}

static inline bool is_flonum(unsigned v)
{
    return has_type(v, BT_INEXACT);
}

struct answer {
    bool decided;
    bool holds;
};
#define UNDECIDED ((struct answer){false, false})

static inline struct answer answer(bool holds)
{
    return (struct answer){true, holds};
}

#define FIX_BOTH(a, b) ((a) & (b) & FIXNUM_TAG)
// A fixnum's payload shifted to the top of an int32_t: order and signed
// overflow then agree with those of the value.
#define FIX_HIGH(v) ((int32_t)((v) << 1))
#define FIX_FROM_HIGH(h) (((uint32_t)(h) >> 1) | FIXNUM_TAG)

static inline double flonum(unsigned v)
{
    union {
        int64_t i;
        double d;
    } u = {.i = CELL_ID(v)};
    return u.d;
}

// A flonum or a fixnum as a double.
static inline bool double_operand(unsigned v, double *out)
{
    if (IS_FIXNUM(v)) {
        *out = FIXNUM_VALUE(v);
        return true;
    }
    if (!is_flonum(v))
        return false;
    *out = flonum(v);
    return true;
}

// Both operands of + - or a comparison as doubles, at least one of them a
// flonum.
static inline bool double_operands(unsigned a, unsigned b, double *x,
                                   double *y)
{
    return !FIX_BOTH(a, b) && double_operand(a, x) && double_operand(b, y);
}

// The same for * and /, which exact zero is left out of: times or over a
// flonum it is exact zero.
static inline bool double_factors(unsigned a, unsigned b, double *x, double *y)
{
    return a != MAKE_FIXNUM(0) && b != MAKE_FIXNUM(0) &&
           double_operands(a, b, x, y);
}

static inline bool int64_operand(unsigned v, int64_t *out)
{
    if (IS_FIXNUM(v))
        *out = FIXNUM_VALUE(v);
    else if (IS_NUM(v))
        *out = CELL_ID(v);
    else
        return false;
    return true;
}

static inline bool make_flonum(double value, unsigned *out)
{
    if (!nursery_has_room(1))
        return false;
    *out = store_inexact(value);
    return true;
}

// a op b for exact integers that fit an int64_t but not both a fixnum, or
// whose result does not; NO_VALUE for what the loop leaves to vm_dispatch.
// These are kept out of the loop, whose registers they would take, and return
// their result so that the loop can have its own in a register.
#define NO_VALUE TOK_ERROR

static unsigned make_int64(int64_t value)
{
    if (FITS_FIXNUM(value))
        return MAKE_FIXNUM((int32_t)value);
    return nursery_has_room(1) ? store(value) : NO_VALUE;
}

#define INT64_OPERATION(name, possible, result)                                \
    __attribute__((noinline)) static unsigned int64_##name(unsigned a,         \
                                                           unsigned b)         \
    {                                                                          \
        int64_t x, y, r;                                                       \
        if (!int64_operand(a, &x) || !int64_operand(b, &y) || !(possible))     \
            return NO_VALUE;                                                   \
        return make_int64(result);                                             \
    }
INT64_OPERATION(add, !__builtin_add_overflow(x, y, &r), r)
INT64_OPERATION(sub, !__builtin_sub_overflow(x, y, &r), r)
INT64_OPERATION(mul, !__builtin_mul_overflow(x, y, &r), r)
// INT64_MIN over -1 is out of range, and its remainder is a trap too.
INT64_OPERATION(quotient, y != 0 && (y != -1 || x != INT64_MIN), (r = x / y))
INT64_OPERATION(remainder, y != 0, (r = y == -1 ? 0 : x % y))
INT64_OPERATION(mod, y != 0,
                (r = y == -1 ? 0 : x % y, r != 0 && (r ^ y) < 0 ? r + y : r))
#undef INT64_OPERATION

static inline bool has_value(unsigned value, unsigned *out)
{
    *out = value;
    return value != NO_VALUE;
}

// -1, 0 or 1 as a is less than, equal to or greater than b; 2 if they are not
// both such integers.
__attribute__((noinline)) static int int64_order(unsigned a, unsigned b)
{
    int64_t x, y;
    if (!int64_operand(a, &x) || !int64_operand(b, &y))
        return 2;
    return (x > y) - (x < y);
}

static inline bool do_ADD(unsigned a, unsigned b, unsigned *out)
{
    int32_t high;
    double x, y;
    if (__builtin_expect(FIX_BOTH(a, b) && !__builtin_add_overflow(
                                               FIX_HIGH(a), FIX_HIGH(b), &high),
                         1)) {
        *out = FIX_FROM_HIGH(high);
        return true;
    }
    if (double_operands(a, b, &x, &y))
        return make_flonum(x + y, out);
    return has_value(int64_add(a, b), out);
}

static inline bool do_SUB(unsigned a, unsigned b, unsigned *out)
{
    int32_t high;
    double x, y;
    if (__builtin_expect(FIX_BOTH(a, b) && !__builtin_sub_overflow(
                                               FIX_HIGH(a), FIX_HIGH(b), &high),
                         1)) {
        *out = FIX_FROM_HIGH(high);
        return true;
    }
    if (double_operands(a, b, &x, &y))
        return make_flonum(x - y, out);
    return has_value(int64_sub(a, b), out);
}

static inline bool do_MUL(unsigned a, unsigned b, unsigned *out)
{
    int32_t high;
    double x, y;
    if (__builtin_expect(FIX_BOTH(a, b) &&
                             !__builtin_mul_overflow(FIX_HIGH(a),
                                                     FIXNUM_VALUE(b), &high),
                         1)) {
        *out = FIX_FROM_HIGH(high);
        return true;
    }
    if (double_factors(a, b, &x, &y))
        return make_flonum(x * y, out);
    return has_value(int64_mul(a, b), out);
}

static inline bool do_DIV(unsigned a, unsigned b, unsigned *out)
{
    double x, y;
    return double_factors(a, b, &x, &y) && y != 0 && make_flonum(x / y, out);
}

static inline bool do_MOD(unsigned a, unsigned b, unsigned *out)
{
    if (__builtin_expect(!FIX_BOTH(a, b) || b == MAKE_FIXNUM(0), 0))
        return has_value(int64_mod(a, b), out);
    int32_t divisor = FIXNUM_VALUE(b);
    int32_t r = FIXNUM_VALUE(a) % divisor;
    if (r != 0 && (r ^ divisor) < 0)
        r += divisor;
    *out = MAKE_FIXNUM(r);
    return true;
}

static inline bool do_QUOTIENT(unsigned a, unsigned b, unsigned *out)
{
    if (__builtin_expect(!FIX_BOTH(a, b) || FIXNUM_VALUE(b) <= 0, 0))
        return has_value(int64_quotient(a, b), out);
    *out = MAKE_FIXNUM(FIXNUM_VALUE(a) / FIXNUM_VALUE(b));
    return true;
}

static inline bool do_REMAINDER(unsigned a, unsigned b, unsigned *out)
{
    if (__builtin_expect(!FIX_BOTH(a, b) || b == MAKE_FIXNUM(0), 0))
        return has_value(int64_remainder(a, b), out);
    *out = MAKE_FIXNUM(FIXNUM_VALUE(a) % FIXNUM_VALUE(b));
    return true;
}

static inline bool do_CONS(unsigned a, unsigned b, unsigned *out)
{
    if (!nursery_has_room(1))
        return false;
    *out = alloc_cons(a, b);
    return true;
}

// The element vec[idx] of a vector (or, for a record, payload), or NULL if
// the operands are not a valid vector and a fixnum index in range.
static inline unsigned *vector_slot(unsigned vec, unsigned idx)
{
    if (!is_vector(vec) || !IS_FIXNUM(idx))
        return NULL;
    vector_data *vd = GET_VECTOR_PTR(vec);
    if (!vector_data_well_formed(vd))
        return NULL;
    int32_t i = FIXNUM_VALUE(idx);
    return i >= 0 && (unsigned)i < vd->len ? &vd->data[i] : NULL;
}

static inline bool set_vector_slot(unsigned vec, unsigned idx, unsigned value)
{
    unsigned *slot = vector_slot(vec, idx);
    if (!slot)
        return false;
    write_barrier(vec, value);
    *slot = value;
    return true;
}

static inline bool do_VECTORREF(unsigned vec, unsigned idx, unsigned *out)
{
    const unsigned *slot = vector_slot(vec, idx);
    if (!slot)
        return false;
    *out = vm_unbox_fixnum_if_possible(*slot);
    return true;
}

static inline bool do_VECTORLEN(unsigned vec, unsigned *out)
{
    if (!is_vector(vec))
        return false;
    const vector_data *vd = GET_VECTOR_PTR(vec);
    if (!vector_data_well_formed(vd) || vd->len > FIXNUM_MAX)
        return false;
    *out = MAKE_FIXNUM(vd->len);
    return true;
}

__attribute__((noinline)) static bool do_STRREF(unsigned str, unsigned idx,
                                                unsigned *out)
{
    const char *s = string_cell_data(str);
    uint32_t code;
    if (!s || !IS_FIXNUM(idx) || FIXNUM_VALUE(idx) < 0 ||
        !scheme_utf8_char_at(s, (size_t)FIXNUM_VALUE(idx), &code) ||
        !nursery_has_room(1))
        return false;
    *out = make_char((int)code);
    return true;
}

__attribute__((noinline)) static bool do_STRLEN(unsigned str, unsigned *out)
{
    const char *s = string_cell_data(str);
    size_t length;
    if (!s || !string_is_registered(s) ||
        !scheme_utf8_count_chars(s, &length, NULL) || length > FIXNUM_MAX)
        return false;
    *out = MAKE_FIXNUM((int32_t)length);
    return true;
}

static inline bool do_CHARCODE(unsigned c, unsigned *out)
{
    if (!IS_CHAR(c))
        return false;
    *out = MAKE_FIXNUM((int32_t)CELL_ID(c));
    return true;
}

static inline bool do_CAR(unsigned a, unsigned *out)
{
    const cons_cell *pair = pair_cell(a);
    if (!pair)
        return false;
    *out = pair->car;
    return true;
}

static inline bool do_CDR(unsigned a, unsigned *out)
{
    const cons_cell *pair = pair_cell(a);
    if (!pair)
        return false;
    *out = pair->cdr;
    return true;
}

static inline bool do_CAAR(unsigned a, unsigned *out)
{
    return do_CAR(a, &a) && do_CAR(a, out);
}

static inline bool do_CADR(unsigned a, unsigned *out)
{
    return do_CDR(a, &a) && do_CAR(a, out);
}

static inline bool do_CDAR(unsigned a, unsigned *out)
{
    return do_CAR(a, &a) && do_CDR(a, out);
}

static inline bool do_CDDR(unsigned a, unsigned *out)
{
    return do_CDR(a, &a) && do_CDR(a, out);
}

static inline bool do_ABS(unsigned a, unsigned *out)
{
    if (!IS_FIXNUM(a))
        return is_flonum(a) && make_flonum(fabs(flonum(a)), out);
    if (a == MAKE_FIXNUM(FIXNUM_MIN))
        return false;
    *out = FIXNUM_VALUE(a) < 0 ? MAKE_FIXNUM(-FIXNUM_VALUE(a)) : a;
    return true;
}

// Handle short lists inline. For longer lists, length and list? start
// cycle detection at the remaining tail. Even a cycle that starts in
// the prefix is still reachable from there.
enum { LIST_SCAN_PREFIX = 64 };

static inline unsigned list_prefix(unsigned list, unsigned limit, unsigned *end)
{
    unsigned length = 0;
    for (; is_pair(list) && length < limit; list = CELL_CDR(list))
        length++;
    *end = list;
    return length;
}

static inline bool do_LENGTH(unsigned a, unsigned *out)
{
    unsigned end;
    unsigned length = list_prefix(a, LIST_SCAN_PREFIX, &end);
    if (end) {
        unsigned rest, tail;
        if (!pair_chain_length_and_tail(end, &rest, &tail) || tail)
            return false; // Normal dispatch reports the error.
        length += rest;
    }
    _Static_assert(2u * SEMISPACE_SIZE <= FIXNUM_MAX, "list length fits");
    *out = MAKE_FIXNUM((int32_t)length);
    return true;
}

static inline bool do_REVERSE(unsigned a, unsigned *out)
{
    unsigned end;
    unsigned length = list_prefix(a, 1000, &end);
    if (end != 0 || !nursery_has_room(length))
        return false;
    unsigned reversed = 0;
    for (; a; a = CELL_CDR(a))
        reversed = alloc_cons(CELL_CAR(a), reversed);
    *out = reversed;
    return true;
}

static inline struct answer do_LISTP(unsigned a)
{
    unsigned end;
    list_prefix(a, LIST_SCAN_PREFIX, &end);
    return answer(end == 0 || proper_list_silent(end));
}

static inline struct answer do_ZEROP(unsigned a)
{
    if (IS_FIXNUM(a))
        return answer(a == MAKE_FIXNUM(0));
    if (IS_NUM(a))
        return answer(CELL_ID(a) == 0);
    return is_flonum(a) ? answer(flonum(a) == 0) : UNDECIDED;
}

static inline struct answer do_NULLP(unsigned a) { return answer(IS_NIL(a)); }
static inline struct answer do_PAIRP(unsigned a) { return answer(is_pair(a)); }
static inline struct answer do_NOT(unsigned a) { return answer(IS_FALSE(a)); }
static inline struct answer do_SYMBOLP(unsigned a)
{
    return answer(IS_SYMBOL(a));
}
static inline struct answer do_VECTORP(unsigned a)
{
    return answer(is_vector(a));
}
static inline struct answer do_STRINGP(unsigned a)
{
    return answer(IS_STRING(a));
}

#define ORDERING(name, op)                                                     \
    static inline struct answer do_##name(unsigned a, unsigned b)                \
    {                                                                          \
        if (__builtin_expect(FIX_BOTH(a, b), 1))                               \
            return answer(FIX_HIGH(a) op FIX_HIGH(b));                         \
        double x, y;                                                           \
        if (double_operands(a, b, &x, &y))                                     \
            return answer(x op y);                                             \
        int order = int64_order(a, b);                                         \
        return order == 2 ? UNDECIDED : answer(order op 0);                    \
    }
ORDERING(LT, <)
ORDERING(GT, >)
ORDERING(LE, <=)
ORDERING(GE, >=)
ORDERING(NUMEQ, ==)
#undef ORDERING

static inline struct answer do_EQ(unsigned a, unsigned b)
{
    return answer(vm_eq(a, b));
}

static inline struct answer do_CHARP(unsigned a) { return answer(IS_CHAR(a)); }

static inline struct answer do_CHAREQ(unsigned a, unsigned b)
{
    return IS_CHAR(a) && IS_CHAR(b) ? answer(CELL_ID(a) == CELL_ID(b))
                                    : UNDECIDED;
}

static inline struct answer do_CHARLT(unsigned a, unsigned b)
{
    return IS_CHAR(a) && IS_CHAR(b) ? answer(CELL_ID(a) < CELL_ID(b))
                                    : UNDECIDED;
}

static inline struct answer do_RECORDOF(unsigned obj, unsigned rtd)
{
    return answer(record_data(obj, rtd) != NULL);
}

// The value cell of the binding e is for, in env, if there is a quick way to
// tell; else 0. The binding is e->offset places into the frame e->depth links
// out, as it was in the environment e was filled from, another activation of
// the same code - if that is where the name is found (see ic_revalidate, whose
// other cases this leaves to it).
static inline unsigned frame_cell(struct vm_ic_entry *e, unsigned symbol,
                                  unsigned env)
{
    if (e->offset == IC_NO_OFFSET)
        return 0;
    unsigned at = env;
    for (unsigned d = e->depth; d; d--) {
        unsigned between;
        if (!do_CAR(at, &between) ||
            (e->probe && ic_frame_may_bind(between, symbol)))
            return 0;
        do_CDR(at, &at);
    }
    unsigned frame, vars, vals;
    if (!do_CAR(at, &frame) || !do_CAR(frame, &vars) || !do_CDR(frame, &vals))
        return 0;
    for (unsigned o = e->offset; o; o--)
        if (!do_CDR(vars, &vars) || !do_CDR(vals, &vals))
            return 0;
    do_CAR(vars, &vars); // unless it is a rest parameter
    if (!is_pair(vals) || CELL_TYPE(vars) != BT_ATOM || CELL_ID(vars) != symbol)
        return 0;
    // The next lookup is likely to be from this environment too.
    e->env = env;
    e->frame = frame;
    e->cell = vals;
    if (e->probe)
        env_note_binding_cached(symbol);
    return vals;
}

// The value cell e has for a name with this stamp bucket, looked up from
// env, if it can tell without a search; else 0.
static inline unsigned cached_cell(struct vm_ic_entry *e,
                                   unsigned symbol, unsigned bucket,
                                   unsigned env)
{
    if (__builtin_expect(e->stamp != env_bind_stamps[bucket] + env_gc_epoch, 0))
        return 0;
    if (__builtin_expect(e->env == env || e->outer, 1))
        return e->cell;
    return frame_cell(e, symbol, env);
}

// The value a variable's binding holds, as the stack holds it. False if there
// is none yet, or it takes more finding.
static inline bool variable_value(unsigned held, unsigned *out)
{
    if (!IS_FIXNUM(held)) {
        if (!IS_CELL(held) && held != 0)
            return false;
        int type = CELL_TYPE(held);
        if (type == BT_BINDING_REF && is_pair(CELL_CAR(held)))
            return variable_value(car(CELL_CAR(held)), out);
        if (type == BT_NUM)
            held = vm_unbox_fixnum_if_possible(held);
        else if (held == TOK_ERROR || type == BT_BINDING_REF ||
                 type == BT_UNASSIGNED)
            return false;
    }
    *out = held;
    return true;
}

// The caller has reserved two nursery cells.
static inline unsigned new_closure(code_object *child, unsigned env)
{
    unsigned marker = ctx.nursery_ptr;
    ctx.nursery_ptr += 2;
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = child;
    init_cons(marker + 1, marker, env);
    CELL_TYPE(marker + 1) = BT_VMCLOSURE;
    vm_count_closure(child);
    return marker + 1;
}

// Is fn a closure that a call with argc arguments can enter with them where
// they are?
static inline bool is_simple_closure(unsigned fn, unsigned argc)
{
    if (!vm_is_closure_cell(fn))
        return false;
    const code_object *code = GET_CLOSURE_CODE(fn);
    return code && code->fast_argc == argc && code->use_locals;
}

// What the variable of the call instruction at pc holds, if there is a quick
// way to tell, else 0.
static inline unsigned find_callee(const code_object *code, const unsigned *pc,
                                   unsigned env)
{
    unsigned cell = cached_cell(&code->ic_entries[pc[5]], pc[4], pc[6], env);
    return cell ? car(cell) : 0;
}

// Note, for the next times, the cell of the variable that the lookup at pc
// has just found the value of. If there is more to finding it, have the lookup
// do so every time.
static void note_cell(const code_object *code, unsigned *pc)
{
    const struct vm_ic_entry *e = &code->ic_entries[pc[3]];
    if (vm_is_steady(code, e) && e->stamp == env_binding_stamp(pc[2]) &&
        !IS_BINDING_REF(car(e->cell)) && env_note_steady(pc[2], STEADY_CELL)) {
        pc[5] = e->cell;
        pc[6] = env_steady_epoch;
    } else {
        *pc = FAST_LOOKUP;
    }
}

// What define-record-type defines are closures that only apply %record-of?,
// %record-ref or %record-set! to their arguments and to variables they
// captured. If callee, whose variable is steady, is one, note those. The
// instruction to call it with, which may do its work without entering it.
static enum fast_op note_record_procedure(struct callee *callee)
{
    struct {
        unsigned value; // or the number of an argument
        bool is_argument;
    } operands[5];
    unsigned count = 0;
    const unsigned *pc = callee->code->fast;
    for (pc += *pc; count < 5; count++) {
        unsigned value = pc[2];
        if (*pc == FAST_LOOKUP || *pc == FAST_LOOKUP_STEADY) {
            unsigned cell = env_find_binding_cell(pc[2], callee->env);
            if (!cell || !variable_value(car(cell), &value) ||
                !env_note_steady(pc[2], STEADY_CELL | STEADY_VALUE))
                break;
        } else if (*pc != FAST_PUSH_L && *pc != FAST_PUSH_K) {
            break;
        }
        operands[count].value = value;
        operands[count].is_argument = *pc == FAST_PUSH_L;
        pc += operands[count].is_argument || *pc == FAST_PUSH_K ? 3 : 7;
    }
    if (count < 2 || !operands[0].is_argument || operands[0].value != 0 ||
        operands[1].is_argument)
        return FAST_CALL_VAR_STEADY;
    callee->rtd = operands[1].value;
    if (count == 2)
        return *pc == FAST_RECORDOF_SS && pc[4] == FAST_RETURN_LOCALS_S
                   ? FAST_CALL_RECORDOF
                   : FAST_CALL_VAR_STEADY;
    unsigned index = operands[2].value;
    if (operands[2].is_argument || !IS_FIXNUM(index) || FIXNUM_VALUE(index) < 0)
        return FAST_CALL_VAR_STEADY;
    callee->field = RECORD_FIELDS_START + (unsigned)FIXNUM_VALUE(index);
    if (count == 4 && *pc == FAST_RECORDREF && pc[2] == FAST_RETURN_LOCALS_S)
        return FAST_CALL_RECORDREF;
    if (count == 5 && *pc == FAST_PRIM && pc[4] == PRECORDSET &&
        pc[5] == FAST_RETURN_LOCALS_S && operands[3].is_argument &&
        operands[3].value == 1)
        return FAST_CALL_RECORDSET;
    return FAST_CALL_VAR_STEADY;
}

// Note, for the next times, that the call instruction at pc calls fn, a simple
// closure that find_callee has found. If the variable is not steady, have the
// call look for it every time, and return false.
static bool note_callee(const code_object *code, unsigned *pc, unsigned fn)
{
    bool tail = *pc == FAST_TAILCALL_VAR_STEADY;
    if (!vm_is_steady(code, &code->ic_entries[pc[5]]) ||
        !env_note_steady(pc[4], STEADY_CELL | STEADY_VALUE)) {
        *pc = tail ? FAST_TAILCALL_VAR : FAST_CALL_VAR;
        return false;
    }
    struct callee *callee = (struct callee *)&pc[7];
    callee->code = GET_CLOSURE_CODE(fn);
    callee->env = GET_CLOSURE_ENV(fn);
    callee->epoch = env_steady_epoch;
    if (!tail)
        *pc = note_record_procedure(callee);
    return true;
}

// The names of valid formals (a b . rest), or just rest, as a list. The
// caller has made room for it.
static unsigned copy_formals(unsigned formals)
{
    if (!is_pair(formals))
        return alloc_cons(formals, 0);
    unsigned rest = copy_formals(CELL_CDR(formals));
    return alloc_cons(CELL_CAR(formals), rest);
}

// ============================================================================
// The loop
// ============================================================================

// The loop is one function with a label per opcode and an indirect jump at
// the end of each, rather than a switch: each jump then has its own history
// in the branch predictor. Both compilers vesper supports have the extension.
void vm_run_fast(vm_state *vm)
{
    static const void *const labels[] = {
#define FAST_X(name) &&name,
        FAST_EVERY_OP
#undef FAST_X
    };

    if (vm_translations_are_stale()) {
        vm_drop_translations();
        return;
    }
    code_object *code = vm->code;
    unsigned *pc = code->fast;
    if (!pc[vm->ip])
        return; // nothing to resume at here
    pc += pc[vm->ip];
    if (vm->stack_cap - vm->sp < code->max_stack &&
        (VM_MAX_STACK_SIZE - vm->sp < code->max_stack ||
         !vm_reserve_stack(vm, code->max_stack)))
        return;

    const uint64_t guard_epoch = env_prim_guard_epoch;
    unsigned env = vm->env;
    unsigned *stack = vm->stack;
    unsigned *limit = stack + vm->stack_cap;
    unsigned *sp = stack + vm->sp;
    unsigned *bp = stack + vm->bp;
    vm_frame *frames = vm->frames;
    vm_frame *fr = frames + vm->fp;
    const vm_frame *frames_end = frames + vm->frames_cap;
    // An activation about to begin (see call and enter).
    struct {
        code_object *code;
        unsigned env;
        unsigned argc;
        unsigned *args;
        unsigned *base;
        unsigned next; // instruction pointer to return to
        bool tail;
    } to;
    unsigned fn;
    // A primitive about to be applied (see apply_primitive): which, to how
    // many values, and the size of this instruction.
    unsigned prim_id, prim_argc, prim_size;

#define SYNC(next_ip)                                                          \
    (vm->code = code, vm->env = env, vm->ip = (next_ip),                       \
     vm->sp = (unsigned)(sp - stack), vm->bp = (unsigned)(bp - stack),         \
     vm->fp = (unsigned)(fr - frames))
#define NEXT goto *labels[*pc]
#define ADVANCE(size)                                                          \
    do {                                                                       \
        pc += (size);                                                          \
        NEXT;                                                                  \
    } while (0)
#define MOVE_BY(word)                                                          \
    do {                                                                       \
        pc += (int32_t)(word);                                                 \
        NEXT;                                                                  \
    } while (0)
#define SLOW_UNLESS(cond)                                                      \
    do {                                                                       \
        if (__builtin_expect(!(cond), 0))                                      \
            goto SLOW;                                                         \
    } while (0)
// Save where to return to: next_ip, with the stack cut back to new_top.
#define PUSH_FRAME(next_ip, new_top)                                           \
    do {                                                                       \
        fr->code = code;                                                       \
        fr->ip = (next_ip);                                                    \
        fr->bp = (unsigned)(bp - stack);                                       \
        fr->sp = (unsigned)((new_top) - stack);                                \
        fr->env = env;                                                         \
        fr++;                                                                  \
    } while (0)
// Start running procedure, whose activation begins at new_base.
#define ENTER(procedure, procedure_env, new_base)                              \
    do {                                                                       \
        bp = (new_base);                                                       \
        env = (procedure_env);                                                 \
        code = (procedure);                                                    \
        pc = code->fast;                                                       \
        pc += pc[0];                                                           \
        NEXT;                                                                  \
    } while (0)
// Call a simple procedure (is_simple_closure) with the arguments at args, for
// the call instruction at pc.
#define CALL_PROCEDURE(procedure, procedure_env, args)                         \
    do {                                                                       \
        code_object *callee_ = (procedure);                                    \
        unsigned *args_ = (args);                                              \
        SLOW_UNLESS(fr < frames_end &&                                         \
                    (size_t)(limit - args_) >= callee_->max_stack);            \
        PUSH_FRAME(pc[3], args_);                                              \
        sp = args_ + pc[2];                                                    \
        ENTER(callee_, procedure_env, args_);                                  \
    } while (0)
// The same in place of this activation, whose locals go.
#define TAILCALL_PROCEDURE(procedure, procedure_env, args)                     \
    do {                                                                       \
        code_object *callee_ = (procedure);                                    \
        unsigned callee_env_ = (procedure_env), argc_ = pc[2];                 \
        unsigned *args_ = (args);                                              \
        SLOW_UNLESS((size_t)(limit - args_) >= callee_->max_stack);            \
        unsigned *base_ = code->use_locals ? bp : args_;                       \
        for (unsigned i_ = 0; i_ < argc_; i_++)                                \
            base_[i_] = args_[i_];                                             \
        sp = base_ + argc_;                                                    \
        ENTER(callee_, callee_env_, base_);                                    \
    } while (0)
// Set `held` to what the binding of the variable at pc[at] holds.
#define VARIABLE(held, at)                                                     \
    do {                                                                       \
        struct vm_ic_entry *entry_ = &code->ic_entries[pc[(at) + 1]];    \
        unsigned cell_ = cached_cell(entry_, pc[at], pc[(at) + 2], env);       \
        if (__builtin_expect(!cell_ || !variable_value(car(cell_), &(held)),   \
                             0))                                               \
            SLOW_UNLESS(variable_value(                                        \
                ic_lookup_slow(code, entry_->word, pc[at], env), &(held)));    \
    } while (0)

    NEXT;

    // Where each form finds its operands, and leaves its result.
#define OPERAND_S                                                              \
    unsigned a = sp[-1], *result = sp - 1;
#define OPERAND_L                                                              \
    unsigned a = bp[pc[2]], *result = sp;
#define OPERANDS_SS                                                            \
    unsigned a = sp[-2], b = sp[-1], *result = sp - 2;
#define OPERANDS_SL                                                            \
    unsigned a = sp[-1], b = bp[pc[2]], *result = sp - 1;
#define OPERANDS_SK                                                            \
    unsigned a = sp[-1], b = pc[2], *result = sp - 1;
#define OPERANDS_LL                                                            \
    unsigned a = bp[pc[2]], b = bp[pc[3]], *result = sp;
#define OPERANDS_LK                                                            \
    unsigned a = bp[pc[2]], b = pc[3], *result = sp;

#define VALUE(operands, size, computed)                                        \
    {                                                                          \
        operands;                                                              \
        unsigned value;                                                        \
        SLOW_UNLESS(computed);                                                 \
        *result = value;                                                       \
        sp = result + 1;                                                       \
        ADVANCE(size);                                                         \
    }
#define ANSWER(operands, size, answered)                                       \
    {                                                                          \
        operands;                                                              \
        struct answer answer_ = (answered);                                    \
        SLOW_UNLESS(answer_.decided);                                          \
        *result = answer_.holds ? CELL_ATOM_TRUE : CELL_ATOM_FALSE;            \
        sp = result + 1;                                                       \
        ADVANCE(size);                                                         \
    }
#define BRANCH(operands, size, answered)                                       \
    {                                                                          \
        operands;                                                              \
        struct answer answer_ = (answered);                                    \
        SLOW_UNLESS(answer_.decided);                                          \
        sp = result;                                                           \
        if (answer_.holds)                                                     \
            MOVE_BY(pc[size]);                                                 \
        MOVE_BY(pc[(size) + 1]);                                               \
    }

#define UNARY(name)                                                            \
    name##_S : VALUE(OPERAND_S, 3, do_##name(a, &value))                       \
    name##_L : VALUE(OPERAND_L, 3, do_##name(a, &value))
#define TEST(name)                                                             \
    name##_S : ANSWER(OPERAND_S, 3, do_##name(a))                              \
    name##_L : ANSWER(OPERAND_L, 3, do_##name(a))                              \
    name##_BRANCH_S : BRANCH(OPERAND_S, 3, do_##name(a))                       \
    name##_BRANCH_L : BRANCH(OPERAND_L, 3, do_##name(a))
#define BINARY(name)                                                           \
    name##_SS : VALUE(OPERANDS_SS, 4, do_##name(a, b, &value))                 \
    name##_SL : VALUE(OPERANDS_SL, 4, do_##name(a, b, &value))                 \
    name##_SK : VALUE(OPERANDS_SK, 4, do_##name(a, b, &value))                 \
    name##_LL : VALUE(OPERANDS_LL, 4, do_##name(a, b, &value))                 \
    name##_LK : VALUE(OPERANDS_LK, 4, do_##name(a, b, &value))
#define COMPARE(name)                                                          \
    name##_SS : ANSWER(OPERANDS_SS, 4, do_##name(a, b))                        \
    name##_SL : ANSWER(OPERANDS_SL, 4, do_##name(a, b))                        \
    name##_SK : ANSWER(OPERANDS_SK, 4, do_##name(a, b))                        \
    name##_LL : ANSWER(OPERANDS_LL, 4, do_##name(a, b))                        \
    name##_LK : ANSWER(OPERANDS_LK, 4, do_##name(a, b))                        \
    name##_BRANCH_SS : BRANCH(OPERANDS_SS, 4, do_##name(a, b))                 \
    name##_BRANCH_SL : BRANCH(OPERANDS_SL, 4, do_##name(a, b))                 \
    name##_BRANCH_SK : BRANCH(OPERANDS_SK, 4, do_##name(a, b))                 \
    name##_BRANCH_LL : BRANCH(OPERANDS_LL, 4, do_##name(a, b))                 \
    name##_BRANCH_LK : BRANCH(OPERANDS_LK, 4, do_##name(a, b))
    FAST_UNARY_OPS(UNARY)
    FAST_PRIM_UNARY_OPS(UNARY)
    FAST_BINARY_OPS(BINARY)
    FAST_PRIM_BINARY_OPS(BINARY)
    FAST_TEST_OPS(TEST)
    FAST_PRIM_TEST_OPS(TEST)
    FAST_COMPARE_OPS(COMPARE)
    FAST_PRIM_COMPARE_OPS(COMPARE)
#undef UNARY
#undef BINARY
#undef TEST
#undef COMPARE

    // Moving values about.

PUSH_L:
    *sp++ = bp[pc[2]];
    ADVANCE(3);

PUSH_K:
    *sp++ = pc[2];
    ADVANCE(3);

PUSH_CONST:
    *sp++ = code->constants[pc[2]];
    ADVANCE(3);

TAKE_SECOND:
    sp[-2] = sp[-1];
POP:
    sp--;
    ADVANCE(2);

DUP:
    *sp = sp[-1];
    sp++;
    ADVANCE(2);

PRODUCT_SUM: {
    unsigned a = bp[pc[2]], b = bp[pc[3]], c = bp[pc[4]], d = bp[pc[5]];
    unsigned value;
    double x, y, z, w;
    if (double_factors(a, b, &x, &y) && double_factors(c, d, &z, &w)) {
        // Scheme rounds each multiplication before the addition.
        volatile double left = x * y, right = z * w;
        SLOW_UNLESS(make_flonum(left + right, &value));
    } else {
        unsigned left, right;
        SLOW_UNLESS(do_MUL(a, b, &left) && do_MUL(c, d, &right) &&
                    do_ADD(left, right, &value));
    }
    *sp++ = value;
    ADVANCE(6);
}

PRODUCT_ADD: {
    unsigned a = bp[pc[2]], b = bp[pc[3]], c = bp[pc[4]], value;
    double x, y, z;
    if (double_factors(a, b, &x, &y) && double_operand(c, &z)) {
        volatile double product = x * y;
        SLOW_UNLESS(make_flonum(product + z, &value));
    } else {
        unsigned product;
        SLOW_UNLESS(do_MUL(a, b, &product) && do_ADD(product, c, &value));
    }
    *sp++ = value;
    ADVANCE(5);
}

ADD_PRODUCT: {
    unsigned a = bp[pc[2]], b = bp[pc[3]], value;
    double x, y, z;
    if (double_factors(a, b, &x, &y) && double_operand(sp[-1], &z)) {
        // Round the product separately even on targets with FMA.
        volatile double product = x * y;
        SLOW_UNLESS(make_flonum(z + product, &value));
    } else {
        unsigned product;
        SLOW_UNLESS(do_MUL(a, b, &product) && do_ADD(sp[-1], product, &value));
    }
    sp[-1] = value;
    ADVANCE(4);
}

ADD_DIFFERENCE: {
    unsigned a = bp[pc[2]], b = bp[pc[3]], c = bp[pc[4]], value;
    double x, y, z;
    if (double_operands(a, b, &x, &y) && double_operand(c, &z)) {
        double difference = x - y;
        SLOW_UNLESS(make_flonum(difference + z, &value));
    } else {
        unsigned difference;
        SLOW_UNLESS(do_SUB(a, b, &difference) && do_ADD(difference, c, &value));
    }
    *sp++ = value;
    ADVANCE(5);
}

// A counted loop with only an increment, an accumulation, and a test.
// Its entire original body stays in place for the generic case and any
// other entries. No call, guard or collection can observe the intermediate
// sums. Round in iteration order, even when the step is constant.
SUM_LOOP: {
    const unsigned *add = pc + 4, *test = pc + 12;
    unsigned i = bp[pc[2]], bound = bp[test[3]];
    unsigned sum = bp[add[2]], step = bp[add[3]];
    // A generic iteration can itself turn an exact sum into a flonum.
    // Keep the loop guard in place so the next iteration can use it.
    if (!is_flonum(sum) || !is_flonum(step) || !FIX_BOTH(i, bound) ||
        FIX_HIGH(i) >= FIX_HIGH(bound))
        goto ADD_LK;
    SLOW_UNLESS(nursery_has_room(1));
    double total = flonum(sum), delta = flonum(step);
    int32_t stop = FIXNUM_VALUE(bound);
    for (int32_t j = FIXNUM_VALUE(i); j < stop; j++)
        total += delta;
    bp[pc[2]] = bound;
    bp[add[4]] = store_inexact(total);
    pc += 12;
    NEXT; // Run the original exit test.
}

// Keep the common fixnum case on do_ADD. A pair of flonums can
// specialize the site again after a run of generic additions.
ADD_STORE_LL:
    if (FIX_BOTH(bp[pc[2]], bp[pc[3]]))
        goto add_store_generic;
ADD_STORE_PROBE:
ADD_STORE_FLOAT: {
    unsigned a = bp[pc[2]], b = bp[pc[3]];
    if (is_flonum(a) && is_flonum(b)) {
        SLOW_UNLESS(nursery_has_room(1));
        if (*pc != FAST_ADD_STORE_FLOAT)
            *pc = FAST_ADD_STORE_FLOAT;
        bp[pc[4]] = store_inexact(flonum(a) + flonum(b));
        ADVANCE(5);
    }
    if (*pc != FAST_ADD_STORE_LL)
        *pc = FAST_ADD_STORE_LL;
}
add_store_generic: {
    unsigned value;
    SLOW_UNLESS(do_ADD(bp[pc[2]], bp[pc[3]], &value));
    bp[pc[4]] = value;
    ADVANCE(5);
}

ADD_STORE_LK: {
    unsigned value;
    SLOW_UNLESS(do_ADD(bp[pc[2]], pc[3], &value));
    bp[pc[4]] = value;
    ADVANCE(5);
}

STORE_S:
    bp[pc[2]] = *--sp;
    ADVANCE(3);

STORE_L:
    bp[pc[2]] = bp[pc[3]];
    ADVANCE(4);

STORE_K:
    bp[pc[2]] = pc[3];
    ADVANCE(4);

RESERVE_LOCALS:
    for (unsigned i = 0; i < pc[2]; i++)
        *sp++ = 0;
    ADVANCE(3);

    // Variables.

LOOKUP: {
    unsigned value;
    VARIABLE(value, 2);
    *sp++ = value;
    ADVANCE(7);
}

LOOKUP_STEADY: {
    unsigned value;
    if (__builtin_expect(pc[6] != env_steady_epoch ||
                             !variable_value(car(pc[5]), &value),
                         0)) {
        VARIABLE(value, 2);
        note_cell(code, pc);
    }
    *sp++ = value;
    ADVANCE(7);
}

SET:
SET_VOID: {
    unsigned cell = ic_set_cell(code, pc[1] + 2, pc[2], env);
    SLOW_UNLESS(cell);
    unsigned old = car(cell);
    SLOW_UNLESS(env_assignment_is_plain(pc[2], old));
    cell_set_car(cell, sp[-1]);
    if (*pc == FAST_SET)
        sp[-1] = old == CELL_UNASSIGNED ? CELL_UNSPECIFIC : old;
    else
        sp--;
    ADVANCE(3);
}

DEFINE:
    SLOW_UNLESS(nursery_has_room(ENV_DEFINE_LOCAL_CELLS));
    SLOW_UNLESS(env_define_local(pc[2], sp[-1], env));
    sp--;
    ADVANCE(3);

INIT:
    SLOW_UNLESS(env_initialize(pc[2], sp[-1], env));
    sp--;
    ADVANCE(3);

PUSHENV:
    SLOW_UNLESS(nursery_has_room(2));
    env = alloc_cons(alloc_cons(0, 0), env);
    ADVANCE(2);

BINDENV: {
    unsigned count = pc[3], values = 0;
    SLOW_UNLESS(nursery_has_room((size_t)count + 2));
    for (; count; count--)
        values = alloc_cons(*--sp, values);
    env = alloc_cons(alloc_cons(code->constants[pc[2]], values), env);
    ADVANCE(4);
}

POPENV:
    SLOW_UNLESS(env && (vm->letrec_depth == 0 ||
                        vm->letrecs[vm->letrec_depth - 1].frame != env));
    env = cdr(env);
    ADVANCE(2);

LETREC_MARK:
    SLOW_UNLESS(vm->letrec_depth < vm->letrec_cap);
    vm->letrecs[vm->letrec_depth].frame = env;
    vm->letrecs[vm->letrec_depth].count = pc[2];
    vm->letrec_depth++;
    ADVANCE(3);

LETREC_DONE:
    SLOW_UNLESS(vm->letrec_depth);
    vm->letrec_depth--;
    ADVANCE(2);

    // Calls.

CLOSURE_SHARED: {
    // A weak cache. Neither the environment nor the closure is a GC root.
    // Check the full collection epoch before dereferencing a cached cell.
    unsigned cached = pc[3];
    if (!cached || pc[4] != (unsigned)env_gc_epoch ||
        pc[5] != (unsigned)(env_gc_epoch >> 32) ||
        GET_CLOSURE_ENV(cached) != env) {
        code_object *child = code->children[pc[2]];
        SLOW_UNLESS(child && child->verified && nursery_has_room(2));
        pc[3] = cached = new_closure(child, env);
        pc[4] = (unsigned)env_gc_epoch;
        pc[5] = (unsigned)(env_gc_epoch >> 32);
    }
    *sp++ = cached;
    ADVANCE(6);
}

CLOSURE: {
    code_object *child = code->children[pc[2]];
    SLOW_UNLESS(child && child->verified && nursery_has_room(2));
    *sp++ = new_closure(child, env);
    ADVANCE(3);
}

GUARD:
TAILGUARD:
    // The primitive's name has been redefined, or is an alias (a macro's
    // renamed reference): look at what it holds now.
    VARIABLE(fn, 4);
    if (IS_BUILTIN(fn) && CELL_ID(fn) == pc[7])
        ADVANCE(8);
    to.tail = *pc == FAST_TAILGUARD;
    prim_size = 0;
    goto call_variable;

    // The procedure is not entered, unless to report an error.
CALL_RECORDOF: {
    const struct callee *callee = (const struct callee *)&pc[7];
    if (__builtin_expect(callee->epoch != env_steady_epoch, 0))
        goto CALL_VAR_STEADY;
    sp[-1] = record_data(sp[-1], callee->rtd) ? CELL_ATOM_TRUE
                                              : CELL_ATOM_FALSE;
    ADVANCE(CALL_VAR_SIZE);
}

CALL_RECORDREF: {
    const struct callee *callee = (const struct callee *)&pc[7];
    if (__builtin_expect(callee->epoch != env_steady_epoch, 0))
        goto CALL_VAR_STEADY;
    const vector_data *vd = record_data(sp[-1], callee->rtd);
    if (__builtin_expect(!vd || callee->field >= vd->len, 0))
        goto CALL_VAR_STEADY;
    sp[-1] = vm_unbox_fixnum_if_possible(vd->data[callee->field]);
    ADVANCE(CALL_VAR_SIZE);
}

CALL_RECORDSET: {
    const struct callee *callee = (const struct callee *)&pc[7];
    if (__builtin_expect(callee->epoch != env_steady_epoch, 0))
        goto CALL_VAR_STEADY;
    vector_data *vd = record_data(sp[-2], callee->rtd);
    if (__builtin_expect(!vd || callee->field >= vd->len, 0))
        goto CALL_VAR_STEADY;
    write_barrier(sp[-2], sp[-1]);
    vd->data[callee->field] = sp[-1];
    sp--;
    sp[-1] = CELL_UNSPECIFIC;
    ADVANCE(CALL_VAR_SIZE);
}

CALL_VAR_STEADY: {
    // Most call the same procedure every time.
    const struct callee *callee = (const struct callee *)&pc[7];
    if (__builtin_expect(callee->epoch != env_steady_epoch, 0)) {
        fn = find_callee(code, pc, env);
        if (!is_simple_closure(fn, pc[2]))
            goto call_other;
        if (!note_callee(code, pc, fn))
            goto CALL_VAR;
    }
    CALL_PROCEDURE(callee->code, callee->env, sp - pc[2]);
}

CALL_VAR:
    fn = find_callee(code, pc, env);
    if (__builtin_expect(is_simple_closure(fn, pc[2]), 1))
        CALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn), sp - pc[2]);
call_other:
    if (!IS_BUILTIN(fn) && !vm_is_closure_cell(fn))
        VARIABLE(fn, 4);
    to.tail = false;
    prim_size = CALL_VAR_SIZE;
    goto call_variable;

TAILCALL_VAR_STEADY: {
    const struct callee *callee = (const struct callee *)&pc[7];
    if (__builtin_expect(callee->epoch != env_steady_epoch, 0)) {
        fn = find_callee(code, pc, env);
        if (!is_simple_closure(fn, pc[2]))
            goto tailcall_other;
        if (!note_callee(code, pc, fn))
            goto TAILCALL_VAR;
    }
    if (__builtin_expect(fr > frames, 1))
        TAILCALL_PROCEDURE(callee->code, callee->env, sp - pc[2]);
}

TAILCALL_VAR:
    fn = find_callee(code, pc, env);
    if (__builtin_expect(is_simple_closure(fn, pc[2]) && fr > frames, 1))
        TAILCALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn),
                           sp - pc[2]);
tailcall_other:
    if (!IS_BUILTIN(fn) && !vm_is_closure_cell(fn))
        VARIABLE(fn, 4);
    to.tail = true;
    prim_size = CALL_VAR_SIZE;
call_variable:
    to.args = to.base = sp - pc[2];
    goto call_with_args;

CALL_LOCAL:
    fn = bp[pc[4]];
    if (__builtin_expect(is_simple_closure(fn, pc[2]), 1))
        CALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn), sp - pc[2]);
    to.tail = false;
    prim_size = 5;
    goto call_variable;

TAILCALL_LOCAL:
    fn = bp[pc[4]];
    if (__builtin_expect(is_simple_closure(fn, pc[2]) && fr > frames, 1))
        TAILCALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn),
                           sp - pc[2]);
    to.tail = true;
    prim_size = 5;
    goto call_variable;

TAILCALL_TRMC: {
    // While nothing is pending this is an ordinary tail call.
    unsigned *pending =
        bp + code->trmc_slot + (code->trmc_mode == TRMC_MODE_HOLE);
    SLOW_UNLESS(pending < sp && *pending == 0);
}
TAILCALL:
    fn = sp[-1];
    if (__builtin_expect(is_simple_closure(fn, pc[2]) && fr > frames, 1))
        TAILCALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn),
                           sp - 1 - pc[2]);
    to.tail = true;
    goto call_top;

CALL:
    fn = sp[-1];
    if (__builtin_expect(is_simple_closure(fn, pc[2]), 1))
        CALL_PROCEDURE(GET_CLOSURE_CODE(fn), GET_CLOSURE_ENV(fn),
                       sp - 1 - pc[2]);
    to.tail = false;
call_top:
    to.args = to.base = sp - 1 - pc[2];
    prim_size = 4;
call_with_args:
    to.argc = pc[2];
    to.next = pc[3];
    // Outside any frame a tail call pushes one, like any other.
    to.tail = to.tail && fr > frames;
call:
    // Apply fn to the to.argc values at to.args, from where they may have to
    // be moved down to to.base. The slot after them is free. Nothing has been
    // changed yet, so this can still leave for `slow`.
    if (!vm_is_closure_cell(fn)) {
        SLOW_UNLESS(IS_BUILTIN(fn) && prim_size);
        prim_id = (unsigned)CELL_ID(fn);
        SLOW_UNLESS(vm_is_plain_primitive(prim_id));
        prim_argc = to.argc;
        if (to.args != to.base)
            memmove(to.base, to.args, prim_argc * sizeof(*to.base));
        sp = to.base + prim_argc;
        goto apply_primitive;
    }
    SLOW_UNLESS(to.tail || fr < frames_end);
    to.code = GET_CLOSURE_CODE(fn);
    SLOW_UNLESS(to.code);
    to.env = GET_CLOSURE_ENV(fn);
    if (to.code->fast_argc != to.argc) {
        // The extra arguments become a list, which takes one slot: that of
        // the first of them, or the free one. A cell for each of these, or for
        // each argument and its name; and four for the rest list's name and
        // value, the frame and its link.
        unsigned fixed = to.code->arity;
        SLOW_UNLESS(to.code->fast_rest && to.argc >= fixed &&
                    to.argc <= VM_FAST_ARGS &&
                    (size_t)(limit - to.base) >= to.code->max_stack &&
                    nursery_has_room(2 * to.argc + 4));
        unsigned rest = 0;
        while (to.argc > fixed)
            rest = alloc_cons(to.args[--to.argc], rest);
        to.args[to.argc++] = rest;
    } else {
        SLOW_UNLESS((size_t)(limit - to.base) >= to.code->max_stack);
        SLOW_UNLESS(to.code->use_locals ||
                    (to.argc <= VM_FAST_ARGS &&
                     nursery_has_room(to.argc + 2)));
    }
enter:
    // Enter to.code, which has a translation and room for it, in to.env with
    // the to.argc arguments at to.args, all that is above to.base being done
    // with, to return to to.next. A tail call has a frame to return through
    // already; another has room to push one.
    if (!to.code->use_locals) {
        // The parameters live in an environment frame: a cell per argument,
        // and two for the frame and its link.
        unsigned list = 0;
        for (unsigned i = to.argc; i-- > 0;)
            list = alloc_cons(to.args[i], list);
        unsigned names = to.code->constants[to.code->params];
        if (to.code->has_rest)
            names = copy_formals(names);
        to.env = alloc_cons(alloc_cons(names, list), to.env);
        to.argc = 0;
    }
    if (to.tail) {
        // Drop the caller's locals.
        if (code->use_locals)
            to.base = bp;
    } else {
        PUSH_FRAME(to.next, to.base);
    }
    if (to.args != to.base) {
        for (unsigned i = 0; i < to.argc; i++)
            to.base[i] = to.args[i];
    }
    sp = to.base + to.argc;
    if (to.code->use_locals)
        bp = to.base;
    env = to.env;
    code = to.code;
    pc = code->fast;
    pc += pc[0];
    NEXT;

RECURSE: {
    // Call this very closure again, in place.
    unsigned argc = pc[2];
    fn = sp[-1];
    SLOW_UNLESS(code->fast_argc == argc && vm_is_closure_cell(fn) &&
                GET_CLOSURE_CODE(fn) == code);
    unsigned entry_env = env;
    unsigned depth = pc[3];
    for (; depth && is_pair(entry_env); depth--)
        entry_env = cdr(entry_env);
    SLOW_UNLESS(!depth && GET_CLOSURE_ENV(fn) == entry_env);
    // The accumulator of a TRMC body stays, above the parameters.
    unsigned extra = code->trmc_mode == TRMC_MODE_HOLE   ? 2
                     : code->trmc_mode == TRMC_MODE_FOLD ? 1
                                                         : 0;
    unsigned *args = sp - 1 - argc;
    for (unsigned i = 0; i < argc; i++)
        bp[i] = args[i];
    sp = bp + argc + extra;
    env = entry_env;
    MOVE_BY(pc[4]);
}

APPLY:
TAILAPPLY: {
    // Spread the arguments above the stack, and call from there.
    unsigned count = pc[2];
    to.base = sp - count;
    to.args = sp;
    to.argc = count - 2;
    to.next = pc[3];
    to.tail = *pc == FAST_TAILAPPLY && fr > frames;
    fn = to.base[0];
    prim_size = 4;
    unsigned rest = sp[-1];
    SLOW_UNLESS((size_t)(limit - sp) > to.argc);
    for (unsigned i = 0; i < to.argc; i++)
        sp[i] = to.base[i + 1];
    // One slot has to stay free.
    for (; is_pair(rest); rest = CELL_CDR(rest)) {
        SLOW_UNLESS((size_t)(limit - sp) > to.argc + 1);
        sp[to.argc++] = CELL_CAR(rest);
    }
    SLOW_UNLESS(IS_NIL(rest));
    goto call;
}

PRIM:
    prim_argc = pc[2];
    prim_id = pc[4];
    to.next = pc[3];
    prim_size = 5;
apply_primitive: {
    // Apply an ordinary primitive, as vm_dispatch would, to the prim_argc
    // values on top of the stack. The word at to.next, which vm->ip becomes,
    // is after a call of it.
    SYNC(to.next);
    unsigned *argv = sp - prim_argc;
    if (!(primitive_table[prim_id].flags & PRIM_FIXNUM_ARGS)) {
        for (unsigned i = 0; i < prim_argc; i++)
            argv[i] = ensure_boxed(argv[i]);
    }
    unsigned result = apply_primitive_rooted(prim_id, prim_argc, argv);
    sp = argv;
    if (__builtin_expect(result == TOK_ERROR, 0)) {
        vm->sp = (unsigned)(sp - stack);
        vm_signal_error(vm, ctx.last_error[0] ? ctx.last_error
                                             : "primitive error");
        return;
    }
    *sp++ = result;
    if (__builtin_expect(env_prim_guard_epoch != guard_epoch, 0)) {
        // It redefined a primitive: this translation is out of date, and
        // may be gone already.
        vm->sp = (unsigned)(sp - stack);
        return;
    }
    env = vm->env; // moved, if there was a collection
    ADVANCE(prim_size);
}

VALUES: {
    unsigned count = pc[2];
    if (count != 1) {
        SLOW_UNLESS(count <= VM_FAST_ARGS && nursery_has_room(count + 1));
        unsigned list = 0;
        for (unsigned i = 0; i < count; i++)
            list = alloc_cons(*--sp, list);
        list = alloc_cons(list, 0);
        CELL_TYPE(list) = BT_MULTIVAL;
        *sp++ = list;
    }
    ADVANCE(3);
}

CALL_WITH_VALUES:
TAILCALL_WITH_VALUES: {
    // As vm_handle_call_with_values: the producer returns to the finisher,
    // which finds the consumer below the result.
    SLOW_UNLESS(frames_end - fr >= 2);
    unsigned producer = sp[-2], consumer = sp[-1];
    SLOW_UNLESS(vm_is_closure_cell(producer));
    to.code = GET_CLOSURE_CODE(producer);
    code_object *finish = cwv_finish_code;
    SLOW_UNLESS(to.code && to.code->fast_argc == 0 && finish && finish->fast &&
                (size_t)(limit - sp) >=
                    (size_t)to.code->max_stack + finish->max_stack &&
                (to.code->use_locals || nursery_has_room(2)));
    to.env = GET_CLOSURE_ENV(producer);
    to.tail = false;
    to.argc = 0;
    sp -= 2;
    if (*pc == FAST_TAILCALL_WITH_VALUES && fr > frames) {
        if (fr[-1].sp <= (unsigned)(sp - stack))
            sp = stack + fr[-1].sp;
    } else {
        PUSH_FRAME(pc[2], sp);
    }
    *sp++ = consumer;
    to.args = to.base = sp;
    code = finish;
    to.next = 0;
    goto enter;
}

CWV_FINISH: {
    // Stack: [.., consumer, producer-result]. Unpack the result where the
    // consumer is and tail call that with it.
    SLOW_UNLESS(fr > frames);
    unsigned consumer = sp[-2], result = sp[-1];
    SLOW_UNLESS(vm_is_closure_cell(consumer));
    to.code = GET_CLOSURE_CODE(consumer);
    SLOW_UNLESS(to.code);
    to.env = GET_CLOSURE_ENV(consumer);
    to.args = to.base = sp - 2;
    to.tail = true;
    to.argc = 1;
    if (IS_MULTIVAL(result)) {
        unsigned count = to.code->fast_argc, rest = CELL_CAR(result);
        SLOW_UNLESS(count <= VM_FAST_ARGS &&
                    (size_t)(limit - sp) >= to.code->max_stack + count);
        // The operands are overwritten only once all is known to be well.
        for (unsigned i = 0; i < count; i++, rest = CELL_CDR(rest)) {
            SLOW_UNLESS(is_pair(rest));
            sp[i] = CELL_CAR(rest);
        }
        SLOW_UNLESS(rest == 0 &&
                    (to.code->use_locals || nursery_has_room(2 * count + 2)));
        for (unsigned i = 0; i < count; i++)
            to.args[i] = sp[i];
        to.argc = count;
    } else {
        SLOW_UNLESS(to.code->fast_argc == 1 &&
                    (size_t)(limit - sp) >= to.code->max_stack &&
                    (to.code->use_locals || nursery_has_room(4)));
        to.args[0] = result;
    }
    goto enter;
}

    // Returns, and jumps.

RETURN:
    // The value stays on top; nothing of this activation is below it.
    SLOW_UNLESS(fr > frames);
    goto pop_frame;

    {
        unsigned value;
RETURN_LOCALS_S:
        value = sp[-1];
        goto return_locals;
RETURN_LOCALS_L:
        value = bp[pc[2]];
        goto return_locals;
RETURN_LOCALS_K:
        value = pc[2];
        goto return_locals;
RETURN_TRMC: {
    value = sp[-1];
    unsigned *acc = bp + code->trmc_slot;
    if (code->trmc_mode == TRMC_MODE_HOLE) {
        SLOW_UNLESS(fr > frames);
        // Close the list built so far, if any, with the value.
        unsigned last = acc[1];
        if (last) {
            SLOW_UNLESS(is_pair(last));
            cell_set_cdr(last, value);
            value = acc[0];
        }
    } else {
        SLOW_UNLESS(acc[0] == 0);
    }
}
return_locals:
        SLOW_UNLESS(fr > frames);
        sp = stack + fr[-1].sp;
        *sp++ = value;
    }
pop_frame:
    fr--;
    code = fr->code;
    env = fr->env;
    bp = stack + fr->bp;
    pc = code->fast;
    if (__builtin_expect(!pc || !pc[fr->ip], 0)) {
        SYNC(fr->ip);
        return;
    }
    pc += pc[fr->ip];
    NEXT;

JUMP:
    MOVE_BY(pc[2]);

    // Lists built in place (tail recursion modulo cons), and other data.

TRMC_INIT:
    *sp++ = 0;
    if (code->trmc_mode == TRMC_MODE_HOLE)
        *sp++ = 0;
    ADVANCE(2);

TRMC_APPEND: {
    unsigned *acc = bp + code->trmc_slot;
    unsigned last = acc[1];
    SLOW_UNLESS(nursery_has_room(1) && (last == 0 || is_pair(last)));
    unsigned cell = alloc_cons(*--sp, 0);
    if (last)
        cell_set_cdr(last, cell);
    else
        acc[0] = cell;
    acc[1] = cell;
    ADVANCE(2);
}

LIST: {
    unsigned count = pc[2];
    SLOW_UNLESS(nursery_has_room(count));
    unsigned list = 0;
    for (unsigned i = 0; i < count; i++)
        list = alloc_cons(*--sp, list);
    *sp++ = list;
    ADVANCE(3);
}

SETCAR:
    SLOW_UNLESS(is_pair(sp[-2]));
    cell_set_car(sp[-2], sp[-1]);
    sp--;
    sp[-1] = CELL_UNSPECIFIC;
    ADVANCE(2);

SETCDR:
    SLOW_UNLESS(is_pair(sp[-2]));
    cell_set_cdr(sp[-2], sp[-1]);
    sp--;
    sp[-1] = CELL_UNSPECIFIC;
    ADVANCE(2);

VECTORSET_LLL:
    SLOW_UNLESS(set_vector_slot(bp[pc[2]], bp[pc[3]], bp[pc[4]]));
    ADVANCE(5);

VECTORSET_LLK:
    SLOW_UNLESS(set_vector_slot(bp[pc[2]], bp[pc[3]], pc[4]));
    ADVANCE(5);

VECTORSET:
    SLOW_UNLESS(set_vector_slot(sp[-3], sp[-2], sp[-1]));
    sp -= 2;
    sp[-1] = CELL_UNSPECIFIC;
    ADVANCE(2);

RECORDREF: {
    // Stack: [.., record, its type, the field's index, a name for errors].
    unsigned record = sp[-4], index = sp[-2];
    const vector_data *vd = record_data(record, sp[-3]);
    SLOW_UNLESS(vd && IS_FIXNUM(index));
    int32_t i = FIXNUM_VALUE(index);
    SLOW_UNLESS(i >= 0 && (unsigned)i < vd->len - RECORD_FIELDS_START);
    sp -= 3;
    sp[-1] = vm_unbox_fixnum_if_possible(vd->data[RECORD_FIELDS_START + i]);
    ADVANCE(2);
}

SLOW:
    SYNC(pc[1]);
}
