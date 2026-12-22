/**
 * @file vm.c
 * @brief Stack-based virtual machine for compiled Scheme bytecode
 *
 * Executes bytecode produced by the compiler. Uses a value stack for
 * operands and a call stack for function invocations.
 *
 * ## Execution Model
 * - Fetch-decode-execute loop
 * - Stack-based: operations pop operands, push results
 * - Tail calls reuse the current frame (no stack growth)
 * - Continuations capture entire VM state
 */

#include "bytecode.h"
#include "compiled_pattern.h"
#include "compile_internal.h"
#include "context.h"
#include "env.h"
#include "eval.h"
#include "eval_internal.h"
#include "macros.h"
#include "prim_internal.h"
#include "primitives.h"
#include "reader.h"
#include "writer.h"
#include <float.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// ============================================================================
// VM Constants
// ============================================================================

#define INITIAL_STACK_SIZE 1024
#define INITIAL_FRAMES_SIZE 256
#define MAX_STACK_SIZE VM_MAX_STACK_SIZE
#define MAX_FRAMES_SIZE VM_MAX_FRAMES_SIZE

static void protect_and_box2(unsigned *a, unsigned *b)
{
    gc_protect(a);
    gc_protect(b);
    *a = ensure_boxed(*a);
    *b = ensure_boxed(*b);
}

// Error handling macro - reduces boilerplate in dispatch loop
#define VM_ERROR(vm, msg)                                                      \
    do {                                                                       \
        (vm)->error = true;                                                    \
        (vm)->error_msg = (msg);                                               \
        (vm)->running = false;                                                 \
    } while (0)

// Error handling with break for use in switch cases
#define VM_ERROR_BREAK(vm, msg)                                                \
    do {                                                                       \
        VM_ERROR(vm, msg);                                                     \
        goto vm_dispatch_error;                                                \
    } while (0)

// The message for operands an arithmetic or comparison opcode's slow path
// rejected: the operation is redone as its primitive, so the error is worded
// as a first-class call of the primitive - and the interpreter - word it.
// Only reached on the error path.
static const char *vm_primitive_error(unsigned prim_id, unsigned a, unsigned b)
{
    unsigned argv[2] = {a, b};
    // The rerun reports this same error again; what the opcode's own
    // operation already reported for it goes.
    discard_error_diagnostic();
    ctx.last_error[0] = '\0';
    if (apply_primitive_argv(prim_id, 2, argv) == TOK_ERROR &&
        ctx.last_error[0])
        return ctx.last_error;
    return "invalid operands";
}

// MIT's wording for a bad operand of an inline opcode. Formatted only on the
// error path, into a buffer that holds it until the error is signalled.
static char vm_error_message[512];

static const char *vm_wrong_type_message(unsigned obj, unsigned argpos,
                                         const char *who)
{
    format_wrong_type_message(vm_error_message, sizeof(vm_error_message),
                              obj, argpos, who);
    return vm_error_message;
}

static const char *vm_bad_range_message(unsigned obj, unsigned argpos,
                                        const char *who)
{
    format_bad_range_message(vm_error_message, sizeof(vm_error_message), obj,
                             argpos, who);
    return vm_error_message;
}

static vector_data *vm_expect_vector_data(vm_state *vm, unsigned vec,
                                          const char *who)
{
    if (!IS_VECTOR(vec) || !vector_data_well_formed(GET_VECTOR_PTR(vec))) {
        VM_ERROR(vm, vm_wrong_type_message(vec, 1, who));
        return NULL;
    }
    return GET_VECTOR_PTR(vec);
}

// The vector and index operands of vector-ref or vector-set! (who), checked
// as the primitive does.
static bool vm_expect_vector_index(vm_state *vm, unsigned vec, unsigned idx,
                                   const char *who, vector_data **vd_out,
                                   unsigned *idx_out)
{
    vector_data *vd = vm_expect_vector_data(vm, vec, who);
    if (!vd)
        return false;

    int64_t i = 0;
    if (IS_FIXNUM(idx)) {
        i = FIXNUM_VALUE(idx);
    } else if (IS_NUM(idx)) {
        i = CELL_ID(idx);
    } else {
        VM_ERROR(vm, IS_EXACT_INT(idx) ? vm_bad_range_message(idx, 2, who)
                                           : vm_wrong_type_message(idx, 2, who));
        return false;
    }

    if (i < 0 || (uint64_t)i >= vd->len) {
        VM_ERROR(vm, vm_bad_range_message(idx, 2, who));
        return false;
    }

    if (vd_out)
        *vd_out = vd;
    *idx_out = (unsigned)i;
    return true;
}

static bool instruction_boundary(const unsigned char *boundaries,
                                 unsigned offset)
{
    return (boundaries[offset / CHAR_BIT] & (1u << (offset % CHAR_BIT))) != 0;
}

// Only meaningful after vm_code_is_well_formed(code) succeeded, which is what
// fills the boundary map; anything else is treated as "not a boundary".
static bool vm_instruction_starts_at(const code_object *code, unsigned target)
{
    return code && code->verified && code->instruction_boundaries &&
           target <= code->code_len &&
           instruction_boundary(code->instruction_boundaries, target);
}

static inline unsigned vm_unbox_fixnum_if_possible(unsigned val)
{
    if (IS_NUM(val)) {
        int64_t n = CELL_ID(val);
        if (FITS_FIXNUM(n))
            return MAKE_FIXNUM((int32_t)n);
    }
    return val;
}

// Are code's formals identifiers, as many as it has parameters, with one for
// the rest list? The binders are noted as bind_params would.
static bool vm_rest_formals_are_plain(const code_object *code)
{
    if (code->params >= code->const_len)
        return false;
    unsigned formals = code->constants[code->params];
    if (!IS_ATOM(formals) && !lambda_params_valid(formals))
        return false;
    unsigned fixed = 0;
    for (; IS_PAIR(formals); formals = cdr(formals), fixed++)
        note_binder(car(formals));
    if (!IS_ATOM(formals))
        return false;
    note_binder(formals);
    return fixed == code->arity && fixed <= 16;
}

// Prepare verified code for vm_run_fast: end it in an opcode that is none, so
// that running off the end needs no check at every instruction; put constants
// that fit a fixnum in the instructions; and note the argument count a call
// may use fast_argc for.
static bool vm_finish_verification(code_object *code)
{
    if (code->code_len == code->code_cap) {
        if (code->code_cap == UINT_MAX)
            return false;
        unsigned *grown = checked_realloc_array(
            code->code, code->code_cap + 1, sizeof(unsigned));
        if (!grown)
            return false;
        code->code = grown;
        code->code_cap++;
    }
    code->code[code->code_len] = OP_COUNT;

    for (unsigned i = 0; i < code->code_len;
         i += instruction_size(code->code[i])) {
        unsigned *instruction = &code->code[i];
        if (instruction[0] == OP_CONST &&
            instruction[1] < code->const_len) {
            unsigned value =
                vm_unbox_fixnum_if_possible(code->constants[instruction[1]]);
            if (IS_FIXNUM(value)) {
                instruction[0] = OP_FIXNUM;
                instruction[1] = value;
            }
        } else if (instruction[0] == OP_FIXNUM) {
            instruction[1] |= FIXNUM_TAG;
        } else if (instruction[0] == OP_LOOKUP_CACHED) {
            // Only ic_lookup_miss may say that the cache words are good.
            instruction[0] = OP_LOOKUP;
        }
    }

    if (!code->has_rest && !code->optional_max_plus_one &&
        (code->use_locals || code->params < code->const_len))
        code->fast_argc = code->arity;
    code->fast_rest = code->has_rest && !code->optional_max_plus_one &&
                      (code->use_locals || vm_rest_formals_are_plain(code));
    return true;
}

// vm_code_is_well_formed for a code object already known to be registered.
static bool vm_registered_code_is_well_formed(code_object *code)
{
    if (!code->code ||
        code->code_len == 0 || code->code_len > code->code_cap ||
        code->const_len > code->const_cap ||
        code->children_len > code->children_cap ||
        (code->const_len != 0 && !code->constants) ||
        (code->children_len != 0 && !code->children))
        return false;
    if (code->verified)
        return true;

    free(code->instruction_boundaries);
    code->instruction_boundaries = NULL;
    unsigned char *boundaries =
        checked_calloc_array((size_t)code->code_len / CHAR_BIT + 1,
                             sizeof(*boundaries));
    if (!boundaries)
        return false;

    unsigned end = code->code_len;
    unsigned first_jump = end;
    for (unsigned i = 0; i < end;) {
        unsigned op = code->code[i];
        unsigned size = instruction_size(op);
        if (size == 0 || size > end - i)
            goto invalid;
        boundaries[i / CHAR_BIT] |= (unsigned char)(1u << (i % CHAR_BIT));
        if (first_jump == end && is_jump_opcode(op)) {
            unsigned target = code->code[i + 1];
            if (target > end)
                goto invalid;
            if (target > i)
                first_jump = i;
            else if (!instruction_boundary(boundaries, target))
                goto invalid;
        }
        i += size;
    }
    boundaries[end / CHAR_BIT] |= (unsigned char)(1u << (end % CHAR_BIT));

    for (unsigned i = first_jump; i < end;) {
        unsigned op = code->code[i];
        if (is_jump_opcode(op)) {
            unsigned target = code->code[i + 1];
            if (target > end || !instruction_boundary(boundaries, target))
                goto invalid;
        }
        i += instruction_size(op);
    }
    if (!vm_finish_verification(code))
        goto invalid;
    code->instruction_boundaries = boundaries;
    code->verified = true;
    return true;

invalid:
    free(boundaries);
    return false;
}

static bool vm_code_is_well_formed(code_object *code)
{
    // Code objects are GC-managed and their backing arrays are only valid
    // while the object remains registered.  Check the metadata before
    // inspecting any array so malformed C API inputs cannot cause an
    // out-of-bounds access below.
    return code && code_object_is_registered(code) &&
           vm_registered_code_is_well_formed(code);
}

// A closure cell's shape: is_bytecode_closure_object without asking the
// code registry whether its code is live, for paths that know it is (see
// vm_apply).
static inline bool vm_is_closure_cell(unsigned c)
{
    return IS_CELL(c) && CELL_TYPE(c) == BT_VMCLOSURE &&
           IS_CELL(CELL_CAR(c)) && CELL_TYPE(CELL_CAR(c)) == BT_CLOSURE;
}

static bool vm_get_const(code_object *code, unsigned idx, unsigned *val_out)
{
    if (!code || idx >= code->const_len)
        return false;
    *val_out = code->constants[idx];
    return true;
}

static bool vm_local_index(vm_state *vm, unsigned slot, unsigned *idx_out)
{
    if (slot > UINT_MAX - vm->bp || vm->bp + slot >= vm->sp) {
        VM_ERROR(vm, "local slot out of bounds");
        return false;
    }
    *idx_out = vm->bp + slot;
    return true;
}

// Flip the payload sign bit to give tagged fixnums unsigned numeric order.
static inline unsigned vm_fixnum_order_key(unsigned value)
{
    return value ^ (FIXNUM_TAG >> 1);
}

static unsigned vm_store_integer_result(int64_t n)
{
    return FITS_FIXNUM(n) ? MAKE_FIXNUM((int32_t)n) : store(n);
}

// A variable read from env failed: it is unbound, or bound but unassigned
// (ic_lookup reports both as TOK_ERROR; this tells them apart, off the hot
// path).
static void vm_show_undefined_variable(int64_t sym_id, unsigned env)
{
    show_variable_read_error(sym_id, env);
}

// The operation has already freed at least one stack slot.
static inline void vm_push_integer_result_in_freed_slot(vm_state *vm, int64_t value)
{
    unsigned result = vm_store_integer_result(value);
    vm->stack[vm->sp++] = result;
}

// n + delta for delta = 1 or -1: (+ n 1) or (- n 1), the slow path of
// OP_ADD1 and OP_SUB1. A machine integer is done here; anything else,
// overflow included, goes through the generic primitive. TOK_ERROR,
// reported, if n is not a number.
static unsigned vm_add_one(unsigned n, int delta)
{
    if (IS_NUM(n) && (delta > 0 ? CELL_ID(n) < INT64_MAX
                                : CELL_ID(n) > INT64_MIN))
        return vm_store_integer_result(CELL_ID(n) + delta);
    GC_GUARD;
    n = ensure_boxed(n);
    gc_protect(&n);
    unsigned one = store(1);
    unsigned argv[2] = {n, one};
    gc_protect(&argv[0]);
    gc_protect(&argv[1]);
    return delta > 0 ? prim_plus(2, argv) : prim_minus(2, argv);
}

static unsigned vm_store_bignum_neg(vm_state *vm, const bignum *bn,
                                    const char *name)
{
    bignum *result = bn_neg(bn);
    if (!result) {
        VM_ERROR(vm, name);
        return TOK_ERROR;
    }
    return store_integer(result);
}

static unsigned vm_compare_numbers(unsigned *a, unsigned *b, cmp_op op)
{
    int64_t left, right;
    bool left_integer = exact_int64_value(*a, &left);
    bool right_integer = exact_int64_value(*b, &right);
    if (left_integer && right_integer)
        return APPLY_CMP_OP(op, left, right) ? ctx.atom_true : ctx.atom_false;

    // Convert only integers that a double can represent without rounding.
    const int64_t exact_limit = INT64_C(1) << DBL_MANT_DIG;
    bool left_as_double = left_integer ? left >= -exact_limit && left <= exact_limit
                                       : IS_INEXACT(*a);
    bool right_as_double = right_integer ? right >= -exact_limit && right <= exact_limit
                                         : IS_INEXACT(*b);
    if (left_as_double && right_as_double) {
        double x = left_integer ? (double)left : to_double(*a);
        double y = right_integer ? (double)right : to_double(*b);
        return APPLY_CMP_OP(op, x, y) ? ctx.atom_true : ctx.atom_false;
    }
    int order;
    if (IS_EXACT_INT(*a) && IS_EXACT_INT(*b) &&
        compare_exact_integers(*a, *b, &order))
        return APPLY_CMP_OP(op, order, 0) ? ctx.atom_true : ctx.atom_false;

    unsigned argv[] = {*a, *b};
    // numeric_compare accepts tagged integers and roots argv before allocating.
    unsigned result = numeric_compare(2, argv, op);
    *a = argv[0];
    *b = argv[1];
    return result;
}

// Compare a non-fixnum with zero and retain the forwarded operand for errors.
static unsigned vm_numeq_zero(unsigned *n)
{
    if (IS_NUM(*n))
        return CELL_ID(*n) == 0 ? ctx.atom_true : ctx.atom_false;
    if (IS_INEXACT(*n))
        return to_double(*n) == 0.0 ? ctx.atom_true : ctx.atom_false;
    unsigned zero = MAKE_FIXNUM(0);
    int order;
    if (IS_RATIONAL(*n) && is_numeric(*n) &&
        compare_exact_integers(CELL_CAR(*n), zero, &order))
        return order == 0 ? ctx.atom_true : ctx.atom_false;
    return vm_compare_numbers(n, &zero, CMP_EQ);
}

// Type check macro that breaks on failure (handles fixnums safely)
// val must be a pair; otherwise obj, the operation's first argument (val
// itself, or the list a cadr-style accessor was walking), is reported as the
// wrong type for who.
#define VM_CHECK_PAIR(vm, val, obj, who)                                       \
    do {                                                                       \
        if ((vm)->error)                                                       \
            goto vm_dispatch_error;                                            \
        if (IS_FIXNUM(val) || !IS_PAIR(val))                                   \
            VM_ERROR_BREAK(vm, vm_wrong_type_message(obj, 1, who));            \
    } while (0)

// ============================================================================
// Inline Cached Lookup
// ============================================================================
//
// OP_LOOKUP and OP_GUARD_PRIMITIVE (and OP_SET and OP_SET_VOID, see ic_set)
// each carry two cache words. The compiler sets the first to 0xFFFFFFFF;
// once the instruction has run it indexes code->ic_entries, whose entry
// records where the last full lookup found the binding - its value cell,
// the frame holding it, and that frame's depth and offset - with the
// environment it was found from and the name's binding stamp at the time
// (env.h). The second word of an OP_LOOKUP_CACHED, which an OP_LOOKUP becomes
// when its entry is filled, is the bucket of that stamp (env_bind_bucket); in
// the other instructions it is unused.
//
// While the stamp is unchanged, none of the frames the entry was validated
// against has gained a binding for the name, and no collection has moved a
// cell, so:
//
//   - From the same environment, the cached cell is the answer: one compare
//     and one load, the common case for loops and global procedures.
//   - From a different environment - another activation of the same code -
//     the frames between this instruction and the binding come from the same
//     lambdas and bodies as before, and differ only in what internal defines
//     have added to them. Until the name has been defined in a nested frame
//     somewhere (env_binding_dynamic), no such define can be shadowing it,
//     so the binding frame is found by following `depth` links, stopping
//     early where the chain joins the one already validated. That frame is
//     the same one (a global, a closure's captured frame) or another
//     activation of it, which must hold the name at `offset`.
//   - Once the name has been defined in a nested frame, the frames of this
//     environment that the validated one does not share are searched for it
//     as well - which is what every hit used to do for every frame.
//   - A binding found in a top-level frame (env_is_toplevel: the outermost
//     frame, or the user environment's frame in front of the system one),
//     for a name never defined in a nested frame (`outer`), is the answer
//     from every environment, with no walk at all. Every activation of a
//     code object ends in the same chain of top-level frames - the one its
//     top-level unit ran in (see below) - and each of those is a single
//     object, never a per-activation copy, so the binding frame is the same
//     frame, at the same depth. The frames in between come from the same
//     lambdas and bodies, hold only the names they were created with plus
//     what defvar added since, and neither can be this name: the former
//     because the filling lookup passed over the same lambdas' frames
//     without finding it, the latter because a define in a nested frame
//     flags the name and so changes its stamp. A top-level frame between
//     the instruction and the binding (the user frame, for a stdlib name) is
//     shared by every activation too, so a define of the name there - the
//     user shadowing a stdlib procedure - changes the stamp like any new
//     binding, and the entry is refilled. Defining the name afresh in the
//     binding frame itself is impossible while it is bound there (defvar
//     assigns in place), assignment is seen through the cell, and a
//     collection changes the stamp. This is where most lookups of a global
//     procedure from inside another procedure land.
//
// Anything else falls back to the full lookup, which refills the entry. An
// entry belongs to the instruction whose cache word indexes it (`word`),
// whose name never changes. The cell indices in an entry are not GC roots;
// a collection changes every stamp, so they are never used after one.
//
// This rests on how environments are built and changed. A code object only
// runs in environments laid out by its own lexical structure: top-level and
// eval code runs once, in the environment it was compiled for, and a closure
// runs in its captured environment extended by its own frames, whose
// variables come from its parameter list (or start empty, for a let body).
// So every environment a code object runs in ends in the frames of the one
// its top-level unit (or eval) ran in.
// After that, environments change shape only through env.c: defvar adds
// bindings (and changes stamps), nothing removes them. Rewiring a frame or
// an environment spine with set-car!/set-cdr! is not tracked - as it is not
// by env.c's frame index - although assigning a binding's value that way is:
// the cell is read on every hit.

#define IC_NO_OFFSET 0xFFFFFFFFu // binding found through a frame index

struct vm_ic_entry {
    uint64_t stamp;      // env_binding_stamp(name) when last validated
    unsigned word;       // the cache word owning this entry
    unsigned env;        // environment last validated
    unsigned cell;       // the binding's value cell
    unsigned frame;      // frame holding it, seen from env
    unsigned depth : 30; // links from env to frame
    unsigned probe : 1;  // search unshared frames (env_binding_dynamic)
    unsigned outer : 1;  // the same cell from every environment (above)
    unsigned offset;     // position of the binding in frame, or IC_NO_OFFSET
};
_Static_assert(sizeof(struct vm_ic_entry) == 32, "two entries per cache line");

static bool vm_try_deref_binding_value(unsigned val, unsigned *out)
{
    if (IS_BINDING_REF(val)) {
        unsigned target = CELL_CAR(val);
        if (!IS_PAIR(target))
            return false;
        *out = car(target);
        return true;
    }
    *out = val;
    return true;
}

static bool vm_try_env_frame(unsigned env_cell, unsigned *frame_out,
                             unsigned *next_out)
{
    if (!IS_PAIR(env_cell))
        return false;
    unsigned frame = car(env_cell);
    if (!IS_PAIR(frame))
        return false;
    *frame_out = frame;
    *next_out = cdr(env_cell);
    return true;
}

typedef enum {
    IC_ABSENT, // the frame does not bind the name
    IC_FOUND,  // it does, and *value/*cell/*offset say where
    IC_BAD,    // it is malformed, or its binding cannot be read
} ic_frame_result;

// Search one frame the way lookup does: through its side index when it is
// large enough to have one, else by walking its binding list.
static ic_frame_result ic_find_in_frame(unsigned frame, int64_t symbol,
                                        unsigned *value, unsigned *cell_out,
                                        unsigned *offset_out)
{
    unsigned cell = 0;
    if (env_frame_index_lookup(frame, symbol, &cell)) {
        if (!cell)
            return IC_ABSENT;
        if (!IS_PAIR(cell) || !vm_try_deref_binding_value(car(cell), value))
            return IC_BAD;
        *cell_out = cell;
        *offset_out = IC_NO_OFFSET;
        return IC_FOUND;
    }
    unsigned vars = car(frame);
    unsigned vals = cdr(frame);
    if (!env_binding_list_acyclic(vars))
        return IC_BAD;
    for (unsigned i = 0; vars; i++) {
        bool rest = IS_ATOM(vars);
        if ((!rest && !IS_PAIR(vars)) || !IS_PAIR(vals))
            return IC_BAD;
        unsigned var = rest ? vars : car(vars);
        if (!IS_ATOM(var))
            return IC_BAD;
        if (CELL_ID(var) == symbol) {
            if (!vm_try_deref_binding_value(car(vals), value))
                return IC_BAD;
            *cell_out = vals;
            *offset_out = i;
            return IC_FOUND;
        }
        if (rest)
            break;
        vars = cdr(vars);
        vals = cdr(vals);
    }
    return IC_ABSENT;
}

// Below this many bindings a frame is searched directly: env.c indexes only
// frames several times larger, so its index has nothing to say about one, and
// a walk that reaches the end of the variable list has itself shown the list
// is not cyclic.
#define VM_SHORT_FRAME 16

// Can frame bind symbol? False only when it certainly does not - which is
// when the full lookup would pass over it too. Anything else, a binding or a
// frame too malformed to be sure about, is left to the full lookup.
static bool ic_frame_may_bind(unsigned frame, int64_t symbol)
{
    if (!IS_PAIR(frame))
        return true;
    unsigned vars = car(frame);
    for (unsigned n = 0; IS_PAIR(vars); vars = cdr(vars)) {
        unsigned var = car(vars);
        if (!IS_ATOM(var) || CELL_ID(var) == symbol)
            return true;
        if (++n == VM_SHORT_FRAME) {
            unsigned cell = 0;
            if (env_frame_index_lookup(frame, symbol, &cell))
                return cell != 0;
            if (!env_binding_list_acyclic(car(frame)))
                return true;
            for (vars = cdr(vars); IS_PAIR(vars); vars = cdr(vars)) {
                var = car(vars);
                if (!IS_ATOM(var) || CELL_ID(var) == symbol)
                    return true;
            }
            break;
        }
    }
    return vars && (!IS_ATOM(vars) || CELL_ID(vars) == symbol);
}

// The binding of symbol as the full lookup finds it, and where it was found.
// *cacheable is false when a frame on the way was malformed: such a frame is
// passed over, as lookup does, but nothing about it is safe to remember.
static unsigned ic_resolve(int64_t symbol, unsigned env,
                           struct vm_ic_entry *site, bool *cacheable)
{
    *cacheable = true;
    if (!env_chain_acyclic(env))
        return TOK_ERROR;
    unsigned depth = 0;
    for (unsigned e = env; e; depth++) {
        unsigned frame = 0;
        unsigned next = 0;
        if (!vm_try_env_frame(e, &frame, &next))
            return TOK_ERROR;
        unsigned value = 0, cell = 0, offset = 0;
        switch (ic_find_in_frame(frame, symbol, &value, &cell, &offset)) {
        case IC_FOUND:
            site->env = env;
            site->frame = frame;
            site->cell = cell;
            site->depth = depth;
            site->offset = offset;
            site->outer = env_is_toplevel(e);
            return value;
        case IC_BAD:
            *cacheable = false;
            break;
        case IC_ABSENT:
            break;
        }
        e = next;
    }
    return TOK_ERROR;
}

// The entry for the cache word at code->code[word], allocated on first use.
// NULL if none can be had; the lookup then simply goes uncached.
static struct vm_ic_entry *ic_entry_for(code_object *code, unsigned word)
{
    unsigned idx = code->code[word];
    if (idx < code->ic_len && code->ic_entries[idx].word == word)
        return &code->ic_entries[idx];
    if (code->ic_len == code->ic_cap) {
        // Every cached instruction spans several words, so code_len entries
        // are more than the instructions could ever claim between them.
        if (code->ic_cap >= code->code_len)
            return NULL;
        unsigned cap = code->ic_cap ? code->ic_cap * 2 : 4;
        if (cap > code->code_len)
            cap = code->code_len;
        struct vm_ic_entry *grown = checked_realloc_array(
            code->ic_entries, cap, sizeof(struct vm_ic_entry));
        if (!grown)
            return NULL;
        code->ic_entries = grown;
        code->ic_cap = cap;
    }
    idx = code->ic_len++;
    code->code[word] = idx;
    struct vm_ic_entry *e = &code->ic_entries[idx];
    e->word = word;
    return e;
}

// Record site, resolved under stamp, as the entry for the cache word. False
// if there is no entry to be had.
static bool ic_fill(code_object *code, unsigned word, int64_t symbol,
                    uint64_t stamp, const struct vm_ic_entry *site)
{
    struct vm_ic_entry *e = ic_entry_for(code, word);
    if (!e)
        return false;
    e->stamp = stamp;
    e->env = site->env;
    e->frame = site->frame;
    e->cell = site->cell;
    e->depth = site->depth;
    e->offset = site->offset;
    e->probe = env_binding_dynamic(symbol);
    e->outer = site->outer && !e->probe;
    if (e->probe)
        env_note_binding_cached(symbol);
    return true;
}

__attribute__((noinline)) static unsigned
ic_lookup_miss(code_object *code, unsigned word, int64_t symbol, unsigned env)
{
    uint64_t stamp = env_binding_stamp(symbol);
    struct vm_ic_entry site;
    bool cacheable = true;
    unsigned value = ic_resolve(symbol, env, &site, &cacheable);
    if (value == TOK_ERROR || !cacheable)
        return value;
    // The cache words of OP_GUARD_PRIMITIVE follow other operands, one of
    // which may look like the opcode.
    if (ic_fill(code, word, symbol, stamp, &site) && code->verified &&
        code->code[word - 2] == OP_LOOKUP &&
        instruction_boundary(code->instruction_boundaries, word - 2)) {
        code->code[word - 2] = OP_LOOKUP_CACHED;
        code->code[word + 1] = env_bind_bucket(symbol);
    }
    return value;
}

// Walk env out to the entry's depth, alongside the environment the entry
// was last validated against. Returns the link at that depth, or 0 if env
// is too short; *shared is set when the walk met that environment, past
// which everything was validated already: those frames were searched when
// the entry was filled, and a binding added to one since would have changed
// the stamp. A searching entry (probe) checks each frame before that point.
static inline unsigned ic_walk(const struct vm_ic_entry *e, int64_t symbol,
                               unsigned env, bool probe, bool *shared)
{
    unsigned node = env;
    unsigned seen = e->env;
    for (unsigned d = e->depth; d; d--) {
        if (!IS_PAIR(node))
            return 0;
        if (probe && ic_frame_may_bind(car(node), symbol))
            return 0;
        node = cdr(node);
        seen = IS_PAIR(seen) ? cdr(seen) : 0;
        if (node == seen) {
            *shared = true;
            return node;
        }
    }
    return IS_PAIR(node) ? node : 0;
}

// A hit whose stamp matched, from an environment other than the one last
// validated. Returns the binding's value cell, or 0 to take the full lookup.
static unsigned ic_revalidate(struct vm_ic_entry *e, int64_t symbol,
                              unsigned env)
{
    bool shared = false;
    unsigned node = e->probe ? ic_walk(e, symbol, env, true, &shared)
                             : ic_walk(e, symbol, env, false, &shared);
    if (!node)
        return 0;
    unsigned frame = shared ? e->frame : car(node);
    if (frame != e->frame) {
        // Another activation of the frame the binding was found in. Its
        // bindings were laid out by the same code, so the name sits at the
        // same offset unless an internal define has since prepended others;
        // check rather than assume.
        if (e->offset == IC_NO_OFFSET || !IS_PAIR(frame))
            return 0;
        unsigned vars = car(frame);
        unsigned vals = cdr(frame);
        for (unsigned o = e->offset; o; o--) {
            if (!IS_PAIR(vars) || !IS_PAIR(vals))
                return 0;
            vars = cdr(vars);
            vals = cdr(vals);
        }
        unsigned var = IS_PAIR(vars) ? car(vars) : vars;
        if (!IS_PAIR(vals) || !IS_ATOM(var) || CELL_ID(var) != symbol)
            return 0;
        e->frame = frame;
        e->cell = vals;
    }
    e->env = env;
    // Only a searching entry needs the mark: while the name has never been
    // defined in a nested frame, the next such define changes its stamp
    // regardless (note_binding_added in env.c).
    if (e->probe)
        env_note_binding_cached(symbol);
    return e->cell;
}

// Everything but the commonest hit: a different environment, a binding
// reached through a reference, or a miss.
__attribute__((noinline)) static unsigned
ic_lookup_slow(code_object *code, unsigned word, int64_t symbol, unsigned env)
{
    unsigned idx = code->code[word];
    if (idx < code->ic_len) {
        struct vm_ic_entry *e = &code->ic_entries[idx];
        if (e->word == word && e->stamp == env_binding_stamp(symbol)) {
            unsigned cell = env == e->env || e->outer
                                ? e->cell
                                : ic_revalidate(e, symbol, env);
            unsigned value = 0;
            if (cell && vm_try_deref_binding_value(car(cell), &value))
                return value == CELL_UNASSIGNED ? TOK_ERROR : value;
        }
    }
    unsigned value = ic_lookup_miss(code, word, symbol, env);
    return value == CELL_UNASSIGNED ? TOK_ERROR : value;
}

// Look up symbol from env through the cache whose first word is
// code->code[word]. TOK_ERROR if unbound or unassigned (the caller tells
// them apart with vm_show_undefined_variable). A cached cell holding the
// unassigned marker - a letrec variable or internal definition read before
// its initializer ran - takes the slow path, which rejects it.
static inline unsigned ic_lookup(code_object *code, unsigned word,
                                 int64_t symbol, unsigned env)
{
    unsigned idx = code->code[word];
    if (__builtin_expect(idx < code->ic_len, 1)) {
        const struct vm_ic_entry *e = &code->ic_entries[idx];
        if (__builtin_expect(e->word == word &&
                                 (e->env == env || e->outer) &&
                                 e->stamp == env_binding_stamp(symbol),
                             1)) {
            unsigned value = car(e->cell);
            if (__builtin_expect(value != CELL_UNASSIGNED &&
                                     !IS_BINDING_REF(value),
                                 1))
                return value;
        }
    }
    return ic_lookup_slow(code, word, symbol, env);
}

// ============================================================================
// Inline Cached Assignment
// ============================================================================
//
// OP_SET and OP_SET_VOID carry the same two cache words as OP_LOOKUP, and
// their entries mean the same thing: the cell is the value cell set! would
// find, valid while the stamp is unchanged. Assignment then writes through
// that cell exactly as setvar does once it has found it
// (env_assign_binding_cell): through to the target of an alias, demoting a
// primitive's guards when the cell held one. Unlike a lookup, an unassigned
// cell is no reason to leave the cache - set! of a letrec variable before
// its initializer has run is allowed.
//
// setvar refuses a binding found in an immutable environment, so such a
// binding is never cached: the miss path checks the frame before filling the
// entry, and leaves the assignment, and its error, to setvar. Marking a frame
// immutable later changes every stamp (mark_immutable_environment). A
// revalidation that moves an entry to another activation of its frame
// checks that frame again.
//
// The cell an entry holds is not a GC root, and a collection may move it;
// like every stamp, the entry's is stale after one. The caller must
// therefore consult the cache only after anything that can allocate - boxing
// the value being stored - and must not allocate between that and the write.

// The value cell to assign, or 0 if the cache cannot vouch for one.
static inline unsigned ic_set_cell(code_object *code, unsigned word,
                                   int64_t symbol, unsigned env)
{
    unsigned idx = code->code[word];
    if (__builtin_expect(idx < code->ic_len, 1)) {
        struct vm_ic_entry *e = &code->ic_entries[idx];
        if (__builtin_expect(e->word == word &&
                                 e->stamp == env_binding_stamp(symbol),
                             1)) {
            if (__builtin_expect(e->env == env || e->outer, 1))
                return e->cell;
            unsigned frame = e->frame;
            unsigned cell = ic_revalidate(e, symbol, env);
            if (!cell || e->frame == frame || !env_frame_is_immutable(e->frame))
                return cell;
            // The entry now describes a binding set! must refuse. Stamps
            // only grow, so this one will never match again.
            e->stamp = env_binding_stamp(symbol) - 1;
        }
    }
    return 0;
}

// set! without a usable entry: resolve the binding as setvar would, fill
// the entry, and assign. Anything the cache would not keep - no binding, a
// malformed frame on the way, an immutable one holding it - goes to setvar,
// which assigns or reports the error. Returns the old value or TOK_ERROR.
__attribute__((noinline)) static unsigned
ic_set_miss(code_object *code, unsigned word, int64_t symbol, unsigned env,
            unsigned val)
{
    uint64_t stamp = env_binding_stamp(symbol);
    struct vm_ic_entry site;
    bool cacheable = true;
    unsigned found = ic_resolve(symbol, env, &site, &cacheable);
    if (found == TOK_ERROR || !cacheable || env_frame_is_immutable(site.frame))
        return setvar(symbol, val, env);
    ic_fill(code, word, symbol, stamp, &site);
    return env_assign_binding_cell(symbol, site.cell, val);
}

// Assign val (boxed) to symbol from env through the cache whose first word
// is code->code[word], as setvar(symbol, val, env) would. Returns the old
// value, or TOK_ERROR with the error shown.
static inline unsigned ic_set(code_object *code, unsigned word, int64_t symbol,
                              unsigned env, unsigned val)
{
    unsigned cell = ic_set_cell(code, word, symbol, env);
    if (__builtin_expect(cell != 0, 1)) {
        unsigned old = car(cell);
        if (__builtin_expect(!IS_BINDING_REF(old) && !IS_BUILTIN(old), 1)) {
            cell_set_car(cell, val);
            return old;
        }
        return env_assign_binding_cell(symbol, cell, val);
    }
    return ic_set_miss(code, word, symbol, env, val);
}

// Global VM state for GC integration
// When the VM is running, this points to the active VM state
// so that GC can update VM roots
static vm_state *active_vm = NULL;

// Enter the dispatch loop using the execution state already stored in vm.
// Unlike vm_run(), this does not reset code/ip/env/stack/frame state, so it
// can resume a continuation after restore_continuation().
static unsigned vm_dispatch(vm_state *vm);
static bool vm_push_arg_list(vm_state *vm, unsigned args, unsigned count);

vm_state *get_active_vm(void)
{
    return active_vm;
}

// A lisp_panic longjmps past every vm_run frame, so active_vm and its parent
// chain point into dead stack memory; the next collection would walk them as
// roots and write through them. The abandoned VMs' stacks are leaked.
void vm_reset_after_panic(void)
{
    active_vm = NULL;
}

// ============================================================================
// VM Initialization
// ============================================================================

void vm_init(vm_state *vm)
{
    memset(vm, 0, sizeof(vm_state));

    vm->stack_cap = INITIAL_STACK_SIZE;
    vm->stack = checked_malloc_array(vm->stack_cap, sizeof(unsigned));
    if (!vm->stack) {
        lisp_panic("vm_init: failed to allocate stack");
    }

    vm->frames_cap = INITIAL_FRAMES_SIZE;
    vm->frames = checked_malloc_array(vm->frames_cap, sizeof(vm_frame));
    if (!vm->frames) {
        free(vm->stack);
        lisp_panic("vm_init: failed to allocate frames");
    }

    vm->running = false;
    vm->error = false;
}

void vm_free(vm_state *vm)
{
    free(vm->stack);
    free(vm->frames);
    free(vm->letrecs);
    memset(vm, 0, sizeof(vm_state));
}

static bool vm_resize_stack(vm_state *vm, unsigned new_cap,
                            const char *error_msg)
{
    unsigned *new_stack =
        checked_realloc_array(vm->stack, new_cap, sizeof(unsigned));
    if (!new_stack) {
        VM_ERROR(vm, error_msg);
        return false;
    }
    vm->stack = new_stack;
    vm->stack_cap = new_cap;
    return true;
}

static bool vm_reserve_stack(vm_state *vm, unsigned count)
{
    if (count > MAX_STACK_SIZE - vm->sp) {
        VM_ERROR(vm, "stack overflow");
        return false;
    }
    unsigned needed = vm->sp + count;
    if (needed > vm->stack_cap) {
        unsigned capacity = vm->stack_cap;
        while (capacity < needed)
            capacity = capacity > MAX_STACK_SIZE / 2 ? MAX_STACK_SIZE
                                                     : capacity * 2;
        if (!vm_resize_stack(vm, capacity, "stack reallocation failed"))
            return false;
    }
    return true;
}

static bool vm_resize_frames(vm_state *vm, unsigned new_cap,
                             const char *error_msg)
{
    vm_frame *new_frames =
        checked_realloc_array(vm->frames, new_cap, sizeof(vm_frame));
    if (!new_frames) {
        VM_ERROR(vm, error_msg);
        return false;
    }
    vm->frames = new_frames;
    vm->frames_cap = new_cap;
    return true;
}

static bool vm_resize_letrecs(vm_state *vm, unsigned new_cap,
                              const char *error_msg)
{
    vm_letrec_state *new_letrecs =
        checked_realloc_array(vm->letrecs, new_cap, sizeof(vm_letrec_state));
    if (!new_letrecs) {
        VM_ERROR(vm, error_msg);
        return false;
    }
    vm->letrecs = new_letrecs;
    vm->letrec_cap = new_cap;
    return true;
}

static bool vm_push_letrec(vm_state *vm, unsigned frame, unsigned count)
{
    if (vm->letrec_depth >= vm->letrec_cap) {
        if (vm->letrec_cap >= VM_MAX_STACK_SIZE) {
            VM_ERROR(vm, "letrec initialization stack overflow");
            return false;
        }
        unsigned new_cap = checked_grow_capacity(
            vm->letrec_cap, sizeof(vm_letrec_state),
            "letrec initialization capacity overflow");
        if (new_cap > VM_MAX_STACK_SIZE)
            new_cap = VM_MAX_STACK_SIZE;
        if (!vm_resize_letrecs(vm, new_cap,
                               "letrec initialization stack reallocation failed"))
            return false;
    }
    vm->letrecs[vm->letrec_depth].frame = frame;
    vm->letrecs[vm->letrec_depth].count = count;
    vm->letrec_depth++;
    return true;
}

// ============================================================================
// Closure Call Helper (for CPS evaluator interop)
// ============================================================================

/**
 * Call a bytecode closure from the CPS evaluator.
 * This creates a temporary VM to execute the closure body.
 *
 * @param closure The bytecode closure (cons cell with BT_CLOSURE marker)
 * @param args    Argument list
 * @return Result value, or TOK_ERROR on error
 */
unsigned vm_call_closure(unsigned closure, unsigned args)
{
    if (!is_bytecode_closure_object(closure)) {
        show_error("invalid bytecode closure");
        return TOK_ERROR;
    }

    code_object *code = GET_CLOSURE_CODE(closure);
    unsigned closure_env = GET_CLOSURE_ENV(closure);

    if (!vm_code_is_well_formed(code)) {
        show_error("invalid bytecode closure");
        return TOK_ERROR;
    }

    unsigned argc = 0;
    if (!list_length_checked(args, &argc, "closure arguments"))
        return TOK_ERROR;

    if (!procedure_accepts(closure, argc)) {
        char message[256];
        format_arity_error(message, sizeof(message), closure, argc);
        show_error("%s", message);
        return TOK_ERROR;
    }

    // Create a temporary VM and run the code
    vm_state vm;
    vm_init(&vm);
    unsigned run_env = closure_env;

    if (code->use_locals) {
        // Fixed arguments go on the stack as they are; a rest parameter's
        // slot holds the remaining list.
        bool ok;
        if (code->has_rest) {
            unsigned rest = args;
            ok = vm_reserve_stack(&vm, code->arity + 1);
            for (unsigned i = 0; ok && i < code->arity; i++, rest = cdr(rest))
                vm.stack[vm.sp++] = car(rest);
            if (ok)
                vm.stack[vm.sp++] = rest;
        } else {
            ok = vm_push_arg_list(&vm, args, argc);
        }
        if (!ok) {
            show_error("VM error: %s", vm.error_msg);
            vm_free(&vm);
            return TOK_ERROR;
        }
    } else {
        // Bind parameters to arguments
        if (code->params >= code->const_len) {
            show_error("invalid bytecode closure parameter metadata");
            vm_free(&vm);
            return TOK_ERROR;
        }
        unsigned params = code->constants[code->params];
        unsigned frame;
        {
            GC_PROTECT_GUARD3(&closure_env, &args, &params);
            frame = bind_params(params, args);
        }
        if (frame == TOK_ERROR) {
            vm_free(&vm);
            return TOK_ERROR;
        }
        {
            GC_PROTECT_GUARD2(&frame, &closure_env);
            run_env = alloc_cons(frame, closure_env);
        }
    }

    unsigned result = vm_run(&vm, code, run_env);
    bool had_error = vm.error;
    const char *error_msg = vm.error_msg;
    vm_free(&vm);

    if (had_error) {
        if (error_msg) {
            show_error("VM error: %s", error_msg);
        }
        return TOK_ERROR;
    }

    return result;
}

// ============================================================================
// Stack Operations
// ============================================================================

void vm_push(vm_state *vm, unsigned val)
{
    if (vm->sp >= vm->stack_cap) {
        if (vm->stack_cap >= MAX_STACK_SIZE) {
            VM_ERROR(vm, "stack overflow");
            return;
        }
        unsigned new_cap =
            checked_grow_capacity(vm->stack_cap, sizeof(unsigned),
                                  "vm_push: stack capacity overflow");
        if (!vm_resize_stack(vm, new_cap, "stack reallocation failed"))
            return;
    }
    LISP_ASSERT_FMT(vm->sp < vm->stack_cap,
                    "vm_push: sp=%u >= stack_cap=%u", vm->sp, vm->stack_cap);
    vm->stack[vm->sp++] = val;
}

// Pushes from here on are inlined while the stack has room; only growing it
// (and the overflow error) goes through the function above.
static inline void vm_push_inline(vm_state *vm, unsigned val)
{
    if (__builtin_expect(vm->sp < vm->stack_cap, 1))
        vm->stack[vm->sp++] = val;
    else
        (vm_push)(vm, val);
}
#define vm_push(vm, val) vm_push_inline((vm), (val))

unsigned vm_pop(vm_state *vm)
{
    if (vm->sp == 0) {
        VM_ERROR(vm, "stack underflow");
        return 0;
    }
    return vm->stack[--vm->sp];
}

static inline bool vm_pop2(vm_state *vm, unsigned *left, unsigned *right)
{
    if (vm->sp < 2) {
        VM_ERROR(vm, "stack underflow");
        return false;
    }
    vm->sp -= 2;
    *left = vm->stack[vm->sp];
    *right = vm->stack[vm->sp + 1];
    return true;
}

static inline unsigned vm_peek(vm_state *vm, unsigned depth)
{
    if (depth >= vm->sp) {
        VM_ERROR(vm, "stack underflow");
        return 0;
    }
    return vm->stack[vm->sp - 1 - depth];
}

// ============================================================================
// Frame Operations
// ============================================================================

static bool push_frame(vm_state *vm, code_object *code, unsigned ip,
                       unsigned bp, unsigned restore_sp, unsigned env)
{
    LISP_ASSERT_MSG(code != NULL, "push_frame: null code object");
    if (vm->fp >= vm->frames_cap) {
        if (vm->frames_cap >= MAX_FRAMES_SIZE) {
            VM_ERROR(vm, "call stack overflow");
            return false;
        }
        unsigned new_cap =
            checked_grow_capacity(vm->frames_cap, sizeof(vm_frame),
                                  "push_frame: frame capacity overflow");
        if (!vm_resize_frames(vm, new_cap, "frame stack reallocation failed"))
            return false;
    }
    LISP_ASSERT_FMT(vm->fp < vm->frames_cap,
                    "push_frame: fp=%u >= frames_cap=%u", vm->fp, vm->frames_cap);
    vm->frames[vm->fp].code = code;
    vm->frames[vm->fp].ip = ip;
    vm->frames[vm->fp].bp = bp;
    vm->frames[vm->fp].sp = restore_sp;
    vm->frames[vm->fp].env = env;
    vm->fp++;
    return true;
}

static inline void pop_frame(vm_state *vm)
{
    if (vm->fp == 0) {
        VM_ERROR(vm, "frame stack underflow");
        return;
    }
    vm->fp--;
    vm->code = vm->frames[vm->fp].code;
    vm->ip = vm->frames[vm->fp].ip;
    vm->bp = vm->frames[vm->fp].bp;
    vm->env = vm->frames[vm->fp].env;
}

// ============================================================================
// Continuation Support
// ============================================================================

// vm_continuation is now defined in bytecode.h for GC access

static unsigned capture_continuation(vm_state *vm)
{
    LISP_ASSERT_MSG(vm != NULL, "capture_continuation: null vm");
    LISP_ASSERT_MSG(vm->stack != NULL, "capture_continuation: null stack");
    LISP_ASSERT_MSG(vm->frames != NULL, "capture_continuation: null frames");

    // Calculate sizes for single allocation
    LISP_ASSERT_MSG(vm->letrec_depth <= VM_MAX_STACK_SIZE,
                    "capture_continuation: letrec depth overflow");
    LISP_ASSERT_MSG(vm->letrec_depth == 0 || vm->letrecs != NULL,
                    "capture_continuation: missing letrec stack");
    unsigned letrec_saved_count = 0;
    for (unsigned i = 0; i < vm->letrec_depth; i++) {
        LISP_ASSERT_MSG(vm->letrecs[i].count <=
                            VM_MAX_STACK_SIZE - letrec_saved_count,
                        "capture_continuation: letrec values overflow");
        letrec_saved_count += vm->letrecs[i].count;
    }

    size_t stack_size, frames_size, letrec_states_size, letrec_values_size;
    size_t total_size;
    LISP_ASSERT_MSG(checked_array_size(vm->sp, sizeof(unsigned), &stack_size),
                    "capture_continuation: stack size overflow");
    LISP_ASSERT_MSG(checked_array_size(vm->fp, sizeof(vm_frame), &frames_size),
                    "capture_continuation: frame size overflow");
    LISP_ASSERT_MSG(checked_array_size(vm->letrec_depth,
                                       sizeof(vm_letrec_state),
                                       &letrec_states_size),
                    "capture_continuation: letrec state size overflow");
    LISP_ASSERT_MSG(checked_array_size(letrec_saved_count, sizeof(unsigned),
                                       &letrec_values_size),
                    "capture_continuation: letrec value size overflow");

    // vm_frame starts with a code_object* and needs pointer alignment, but
    // stack_size (a multiple of sizeof(unsigned) == 4) isn't necessarily a
    // multiple of that when vm->sp is odd - pad up so the frames array
    // that follows the stack array in the single allocation stays aligned.
    size_t frames_align = _Alignof(vm_frame);
    size_t stack_padding =
        (frames_align - (stack_size % frames_align)) % frames_align;

    LISP_ASSERT_MSG(checked_add_size(sizeof(vm_continuation), stack_size,
                                     &total_size),
                    "capture_continuation: size overflow");
    LISP_ASSERT_MSG(checked_add_size(total_size, stack_padding, &total_size),
                    "capture_continuation: size overflow");
    LISP_ASSERT_MSG(checked_add_size(total_size, frames_size, &total_size),
                    "capture_continuation: size overflow");
    LISP_ASSERT_MSG(checked_add_size(total_size, letrec_states_size,
                                     &total_size),
                    "capture_continuation: size overflow");
    LISP_ASSERT_MSG(checked_add_size(total_size, letrec_values_size,
                                     &total_size),
                    "capture_continuation: size overflow");

    // Allocate the wrapper cell before copying VM roots. alloc() can trigger
    // GC, which may update vm->stack/env/frame cells; copying after alloc()
    // ensures the continuation captures forwarded cell IDs.
    unsigned cell = alloc();

    // Single allocation for entire continuation
    char *block = checked_malloc_size(total_size);
    LISP_ASSERT_MSG(block != NULL, "capture_continuation: malloc failed");

    // Place struct at start, arrays after it
    vm_continuation *cont = (vm_continuation *)block;
    cont->stack = (unsigned *)(block + sizeof(vm_continuation));
    cont->frames = (vm_frame *)(block + sizeof(vm_continuation) + stack_size +
                                stack_padding);
    char *letrec_base = (char *)cont->frames + frames_size;
    cont->letrecs = vm->letrec_depth > 0
                        ? (vm_letrec_state *)letrec_base
                        : NULL;
    cont->letrec_saved = letrec_saved_count > 0
                             ? (unsigned *)(letrec_base + letrec_states_size)
                             : NULL;

    // Copy stack
    cont->sp = vm->sp;
    memcpy(cont->stack, vm->stack, stack_size);

    // Copy frames
    cont->fp = vm->fp;
    memcpy(cont->frames, vm->frames, frames_size);

    // Copy execution state
    cont->code = vm->code;
    cont->ip = vm->ip;
    cont->env = vm->env;
    cont->bp = vm->bp;
    cont->signal_handler = vm->signal_handler;

    // Save every active letrec frame and its current binding values. An outer
    // initializer remains active while procedures called from it run.
    cont->letrec_depth = vm->letrec_depth;
    cont->letrec_saved_len = letrec_saved_count;
    if (vm->letrec_depth > 0)
        memcpy(cont->letrecs, vm->letrecs, letrec_states_size);
    unsigned saved_index = 0;
    for (unsigned i = 0; i < vm->letrec_depth; i++) {
        unsigned letrec_frame = vm->letrecs[i].frame;
        LISP_ASSERT_MSG(IS_PAIR(letrec_frame) && IS_PAIR(car(letrec_frame)),
                        "capture_continuation: invalid letrec frame");
        unsigned frame = car(letrec_frame);
        unsigned vals = cdr(frame);
        for (unsigned j = 0; j < vm->letrecs[i].count; j++) {
            LISP_ASSERT_MSG(IS_PAIR(vals),
                            "capture_continuation: truncated letrec values");
            cont->letrec_saved[saved_index++] = car(vals);
            vals = cdr(vals);
        }
    }

    CELL_TYPE(cell) = BT_VMCONT;
    CELL_PTR(cell) = cont;
    vm_continuation_register(cont);
    gc_note_external(cell);

    return cell;
}

static void restore_continuation(vm_state *vm, unsigned cont_cell,
                                 unsigned value)
{
    LISP_ASSERT_MSG(vm != NULL, "restore_continuation: null vm");
    LISP_ASSERT_TYPE(cont_cell, BT_VMCONT);

    vm_continuation *cont = (vm_continuation *)CELL_PTR(cont_cell);
    if (!vm_continuation_is_registered(cont)) {
        VM_ERROR(vm, "restore_continuation: invalid continuation");
        return;
    }

    if (!vm_code_is_well_formed(cont->code) ||
        !vm_instruction_starts_at(cont->code, cont->ip)) {
        VM_ERROR(vm, "restore_continuation: invalid execution state");
        return;
    }
    if (cont->sp >= MAX_STACK_SIZE || cont->sp == UINT_MAX) {
        VM_ERROR(vm, "restore_continuation: stack size overflow");
        return;
    }
    if (cont->fp > MAX_FRAMES_SIZE) {
        VM_ERROR(vm, "restore_continuation: frame size overflow");
        return;
    }
    if (cont->sp > 0 && !cont->stack) {
        VM_ERROR(vm, "restore_continuation: missing stack");
        return;
    }
    if (cont->bp > cont->sp) {
        VM_ERROR(vm, "restore_continuation: invalid base pointer");
        return;
    }
    if (cont->fp > 0 && !cont->frames) {
        VM_ERROR(vm, "restore_continuation: missing frames");
        return;
    }
    for (unsigned i = 0; i < cont->fp; i++) {
        vm_frame *frame = &cont->frames[i];
        if (!vm_code_is_well_formed(frame->code) ||
            !vm_instruction_starts_at(frame->code, frame->ip) ||
            frame->bp > frame->sp || frame->sp > cont->sp) {
            VM_ERROR(vm, "restore_continuation: invalid frame state");
            return;
        }
    }

    if (cont->letrec_depth > VM_MAX_STACK_SIZE ||
        (cont->letrec_depth > 0 && !cont->letrecs)) {
        VM_ERROR(vm, "restore_continuation: invalid letrec stack");
        return;
    }
    if (cont->letrec_saved_len > VM_MAX_STACK_SIZE ||
        (cont->letrec_saved_len > 0 && !cont->letrec_saved)) {
        VM_ERROR(vm, "restore_continuation: invalid letrec values");
        return;
    }

    // Validate every active frame and every binding cell before making any
    // Scheme-visible mutation. The flattened saved array must match the sum
    // of the per-frame binding counts exactly.
    unsigned expected_saved = 0;
    for (unsigned i = 0; i < cont->letrec_depth; i++) {
        vm_letrec_state *state = &cont->letrecs[i];
        if (state->count > VM_MAX_STACK_SIZE - expected_saved) {
            VM_ERROR(vm, "restore_continuation: invalid letrec values");
            return;
        }
        expected_saved += state->count;
        if (!state->frame || !IS_PAIR(state->frame) ||
            !IS_PAIR(car(state->frame))) {
            VM_ERROR(vm, "restore_continuation: invalid letrec frame");
            return;
        }
        unsigned vals = cdr(car(state->frame));
        for (unsigned j = 0; j < state->count; j++) {
            if (!IS_PAIR(vals)) {
                VM_ERROR(vm, "restore_continuation: invalid letrec values");
                return;
            }
            vals = cdr(vals);
        }
    }
    if (expected_saved != cont->letrec_saved_len) {
        VM_ERROR(vm, "restore_continuation: invalid letrec values");
        return;
    }

    // Complete any fallible storage growth before restoring mutable letrec
    // bindings, so a failed restore has no partial semantic side effects.
    if (vm->stack_cap < cont->sp + 1) {
        unsigned new_cap = cont->sp + 1;
        if (!vm_resize_stack(vm, new_cap,
                             "restore_continuation: stack realloc failed"))
            return;
    }
    if (vm->frames_cap < cont->fp) {
        unsigned new_cap = cont->fp;
        if (!vm_resize_frames(vm, new_cap,
                              "restore_continuation: frames realloc failed"))
            return;
    }
    if (vm->letrec_cap < cont->letrec_depth) {
        if (!vm_resize_letrecs(vm, cont->letrec_depth,
                               "restore_continuation: letrec realloc failed"))
            return;
    }

    // Restore binding cells only after all validation and allocation succeeds.
    unsigned saved_index = 0;
    for (unsigned i = 0; i < cont->letrec_depth; i++) {
        vm_letrec_state *state = &cont->letrecs[i];
        unsigned vals = cdr(car(state->frame));
        for (unsigned j = 0; j < state->count; j++, vals = cdr(vals)) {
            cell_set_car(vals, cont->letrec_saved[saved_index++]);
        }
    }

    // Restore stack (with return value on top)
    if (cont->sp > 0)
        memcpy(vm->stack, cont->stack, cont->sp * sizeof(unsigned));
    vm->sp = cont->sp;
    vm->stack[vm->sp++] = value; // Push return value

    // Restore frames
    if (cont->fp > 0)
        memcpy(vm->frames, cont->frames, cont->fp * sizeof(vm_frame));
    vm->fp = cont->fp;

    // Restore active letrec initializations for multi-shot re-entry.
    if (cont->letrec_depth > 0) {
        memcpy(vm->letrecs, cont->letrecs,
               cont->letrec_depth * sizeof(vm_letrec_state));
    }
    vm->letrec_depth = cont->letrec_depth;

    // Restore execution state
    vm->code = cont->code;
    vm->ip = cont->ip;
    vm->env = cont->env;
    vm->bp = cont->bp;
    vm->signal_handler = cont->signal_handler;
}

// Invoke a VM continuation from the CPS evaluator. If the evaluator is
// running as a callback from a VM, restore that VM in place so the callback's
// C frame can hand control back to the normal dispatch loop. Otherwise restore
// the continuation into a temporary VM and resume its saved dispatch state.
vm_cont_call_status vm_call_continuation(unsigned continuation, unsigned args,
                                         unsigned *result_out)
{
    if (result_out)
        *result_out = TOK_ERROR;
    if (!is_vm_continuation_object(continuation)) {
        show_error("invalid continuation");
        return VM_CONT_CALL_ERROR;
    }

    unsigned argc = 0;
    if (!list_length_checked(args, &argc, "continuation arguments"))
        return VM_CONT_CALL_ERROR;

    GC_GUARD;
    gc_protect(&continuation);
    gc_protect(&args);

    if (active_vm) {
        unsigned value = values_from_list(args);
        gc_protect(&value);
        restore_continuation(active_vm, continuation, value);
        if (active_vm->error)
            return VM_CONT_CALL_ERROR;
        active_vm->cps_continuation_transfer = true;
        return VM_CONT_CALL_TRANSFERRED;
    }

    vm_state vm;
    vm_init(&vm);
    unsigned value = values_from_list(args);
    gc_protect(&value);
    restore_continuation(&vm, continuation, value);
    if (vm.error) {
        const char *error_msg = vm.error_msg;
        vm_free(&vm);
        if (error_msg)
            show_error("VM error: %s", error_msg);
        return VM_CONT_CALL_ERROR;
    }
    vm.running = true;
    unsigned result = vm_dispatch(&vm);
    bool had_error = vm.error;
    vm_free(&vm);
    if (had_error || result == TOK_ERROR)
        return VM_CONT_CALL_ERROR;
    if (result_out)
        *result_out = result;
    return VM_CONT_CALL_RETURNED;
}

// ============================================================================
// Function Application
// ============================================================================

// Forward declaration for vm_handle_apply
// Replace the arguments beyond the first `fixed` with a single list, leaving
// fixed + 1 values on the stack (argc is updated). GC safe: everything stays
// on the traced stack while the list is built.
static bool vm_pack_rest_args(vm_state *vm, unsigned fixed, unsigned *argc)
{
    unsigned extra = *argc - fixed;
    if (*argc > vm->sp) {
        VM_ERROR(vm, "stack underflow");
        return false;
    }
    if (extra == 0) {
        vm_push(vm, 0);
        if (vm->error)
            return false;
    } else {
        unsigned base = vm->sp - extra;
        unsigned list = make_list_from_argv(extra, &vm->stack[base]);
        vm->stack[base] = list;
        vm->sp = base + 1;
    }
    *argc = fixed + 1;
    return true;
}

static void vm_apply(vm_state *vm, unsigned fn, unsigned argc, bool tail);

// Pinned singleton code object that call-with-values producer frames return
// into: [OP_CWV_FINISH, OP_RETURN]. Running the producer in the current VM
// (returning here) instead of a nested VM lets continuations captured inside
// the producer restore the whole computation.
static code_object *cwv_finish_code = NULL;

static code_object *get_cwv_finish_code(void)
{
    if (cwv_finish_code)
        return cwv_finish_code;
    code_object *code = code_new();
    if (!code)
        return NULL;
    code_emit(code, OP_CWV_FINISH);
    code_emit(code, OP_RETURN);
    code->gc_pinned = true;
    if (!vm_code_is_well_formed(code))
        return NULL;
    cwv_finish_code = code;
    return code;
}

// Pinned singleton code object that exception-handler frames return into:
// [OP_ERROR_RETURN]. When a handler dispatched by vm_signal_error returns
// normally instead of jumping to a continuation, this marker fires and
// raises the R7RS "handler returned from a non-continuable exception"
// error (Scheme's raise semantics).
static code_object *error_return_code = NULL;

static code_object *get_error_return_code(void)
{
    if (error_return_code)
        return error_return_code;
    code_object *code = code_new();
    if (!code)
        return NULL;
    code_emit(code, OP_ERROR_RETURN);
    code->gc_pinned = true;
    error_return_code = code;
    return code;
}

// ============================================================================
// Backtraces of unhandled errors
// ============================================================================

// The backtrace being built (bt) and the last one finished, waiting for the
// default handler to print its report (pending_backtrace).
static struct {
    FILE *out;
    char *text;
    size_t text_len;
    const void *run_key; // the frame the current run repeats
    unsigned run_line;
    unsigned run_count;
    char run_label[160];
    unsigned lines;    // lines written so far
    unsigned overflow; // frames past the line budget
} bt;
static char *pending_backtrace;

void backtrace_abandon(void)
{
    if (bt.out)
        fclose(bt.out);
    free(bt.text);
    memset(&bt, 0, sizeof(bt));
}

void backtrace_discard_pending(void)
{
    free(pending_backtrace);
    pending_backtrace = NULL;
}

void backtrace_start(void)
{
    backtrace_abandon();
    bt.out = open_memstream(&bt.text, &bt.text_len);
}

static void backtrace_flush_run(void)
{
    if (bt.run_count > 1) {
        if (bt.lines < BACKTRACE_MAX_LINES && bt.run_label[0]) {
            fprintf(bt.out, "  ... %u more frame%s in %s\n", bt.run_count - 1,
                    bt.run_count == 2 ? "" : "s", bt.run_label);
            bt.lines++;
        } else {
            bt.overflow += bt.run_count - 1;
        }
    }
    bt.run_count = 0;
}

bool backtrace_next(const void *key, unsigned line)
{
    if (!bt.out)
        return false;
    if (bt.run_count && key == bt.run_key && line == bt.run_line) {
        bt.run_count++;
        return false;
    }
    backtrace_flush_run();
    bt.run_key = key;
    bt.run_line = line;
    bt.run_count = 1;
    bt.run_label[0] = '\0';
    if (bt.lines >= BACKTRACE_MAX_LINES) {
        bt.overflow++;
        return false;
    }
    return true;
}

void backtrace_describe(const char *label, const char *file, unsigned line)
{
    if (!bt.out)
        return;
    snprintf(bt.run_label, sizeof(bt.run_label), "%s", label);
    fprintf(bt.out, "  in %s", label);
    if (file && line)
        fprintf(bt.out, " at %s:%u", file, line);
    fputc('\n', bt.out);
    bt.lines++;
}

void backtrace_end(void)
{
    if (!bt.out)
        return;
    backtrace_flush_run();
    if (bt.overflow)
        fprintf(bt.out, "  ... %u more frame%s\n", bt.overflow,
                bt.overflow == 1 ? "" : "s");
    fclose(bt.out);
    bt.out = NULL;
    backtrace_discard_pending();
    if (bt.text && bt.text_len)
        pending_backtrace = bt.text;
    else
        free(bt.text);
    bt.text = NULL;
}

void backtrace_print_pending(void)
{
    if (!pending_backtrace)
        return;
    // To the console, after the default handler's report: not into a file
    // that with-output-to-file left current when the error unwound it.
    fputs(pending_backtrace, stdout);
    fflush(stdout);
    free(pending_backtrace);
    pending_backtrace = NULL;
}

bool backtrace_hides(const char *name, const char *file)
{
    if (!file || strcmp(file, "<stdlib>") != 0)
        return false;
    if (!name)
        return true; // the stdlib's anonymous helpers
    static const char *const machinery[] = {
        "raise", "raise-continuable", "error", "syntax-error",
        "with-exception-handler", "dynamic-wind", "%continuation",
        "call-with-current-continuation", "call/cc", "do-wind",
    };
    for (size_t i = 0; i < sizeof(machinery) / sizeof(machinery[0]); i++)
        if (strcmp(name, machinery[i]) == 0)
            return true;
    return false;
}

static void label_append(char *buf, size_t size, size_t *len, const char *s)
{
    if (*len + 1 >= size)
        return;
    int n = snprintf(buf + *len, size - *len, "%s", s);
    if (n > 0)
        *len = *len + (size_t)n < size ? *len + (size_t)n : size - 1;
}

void backtrace_lambda_label(char *buf, size_t size, const char *name,
                            unsigned params)
{
    size_t len = 0;
    buf[0] = '\0';
    label_append(buf, size, &len, name ? "(" : "(lambda ");
    if (name)
        label_append(buf, size, &len, name);
    else if (!IS_PAIR(params) && params)
        ; // (lambda args): the rest symbol stands alone below
    else
        label_append(buf, size, &len, "(");
    bool first = !name;
    unsigned p = params;
    for (unsigned n = 0; n < 64 && IS_PAIR(p); n++, p = cdr(p)) {
        if (!first)
            label_append(buf, size, &len, " ");
        first = false;
        unsigned var = car(p);
        label_append(buf, size, &len,
                     IS_ATOM(var) && atom_is_valid(var)
                         ? ctx.atom_table[CELL_ID(var)]
                         : "?");
    }
    if (p && IS_ATOM(p) && atom_is_valid(p)) {
        if (IS_PAIR(params) || name)
            label_append(buf, size, &len, " . ");
        label_append(buf, size, &len, ctx.atom_table[CELL_ID(p)]);
    }
    if (!name && (IS_PAIR(params) || !params))
        label_append(buf, size, &len, ")");
    label_append(buf, size, &len, ")");
}

void format_arity_text(char *buf, size_t size, const char *repr,
                       unsigned argc, unsigned min, unsigned max, bool bounded)
{
    char requires[64];
    if (bounded && min != max)
        snprintf(requires, sizeof(requires), "between %u and %u arguments",
                 min, max);
    else
        snprintf(requires, sizeof(requires), "%s%u argument%s",
                 bounded ? "exactly " : "at least ", min, min == 1 ? "" : "s");
    snprintf(buf, size,
             "The procedure %s has been called with %u argument%s; it "
             "requires %s.",
             repr, argc, argc == 1 ? "" : "s", requires);
}

void format_arity_error(char *buf, size_t size, unsigned proc, unsigned argc)
{
    unsigned min = 0, max = 0;
    bool bounded = true;
    procedure_arity_bounds(proc, &min, &max, &bounded);
    char repr[160];
    format_object_repr(repr, sizeof(repr), proc);
    format_arity_text(buf, size, repr, argc, min, max, bounded);
}

// A call with the wrong number of arguments. Out of line and cold, so the
// call path in vm_apply stays as small as it was. VM_ERROR keeps a pointer
// to its message until the error is dispatched, which copies it into the
// error object, so the message lives in a static buffer.
static __attribute__((noinline, cold)) void
vm_arity_error(vm_state *vm, unsigned fn, unsigned argc)
{
    static char message[256];
    format_arity_error(message, sizeof(message), fn, argc);
    VM_ERROR(vm, message);
}

// One VM frame: the code it runs and the ip it is at (for a saved frame, its
// return address).
static void vm_backtrace_frame(code_object *code, unsigned ip)
{
    if (!code || !code_object_is_registered(code))
        return;
    // Internal singletons (the call-with-values finisher, the error-return
    // marker, the load driver) and code compiled from data have no source.
    const char *name = code_name(code), *file = code_file(code);
    if (!name && !file)
        return;
    if (backtrace_hides(name, file))
        return;
    // A procedure reports where it was defined, so the frames of a recursion
    // collapse into one run; top-level code reports the form it is in.
    unsigned line = code->toplevel ? code_line_at(code, ip ? ip - 1 : 0)
                                   : code->source_line;
    if (!backtrace_next(code, line))
        return;
    char label[160];
    if (code->toplevel) {
        snprintf(label, sizeof(label), "<top-level>");
    } else {
        unsigned params = code->params < code->const_len
                              ? code->constants[code->params]
                              : 0;
        backtrace_lambda_label(label, sizeof(label), name, params);
    }
    backtrace_describe(label, file, line);
}

// Called where an error is dispatched, before the handler runs: if the
// handler is the default one the error is unhandled, so record the frames
// that are about to be reported, the whole chain of active VMs included.
// Kept out of line: inlined into the dispatch loop it would cost the hot
// path registers for code that runs once per unhandled error.
static __attribute__((noinline, cold)) void
vm_capture_backtrace(vm_state *vm, unsigned handler)
{
    unsigned dflt = lookup_silent(intern("*default-exception-handler*"),
                                  exception_state_env(vm->env));
    if (dflt == TOK_ERROR || handler != dflt)
        return;
    // An error inside the default handler itself (its report failed)
    // leaves the pending backtrace to the error it was reporting.
    code_object *dflt_code = is_bytecode_closure_object(dflt)
                                 ? GET_CLOSURE_CODE(dflt)
                                 : NULL;
    for (vm_state *v = vm; dflt_code && v; v = v->parent) {
        if (v->code == dflt_code)
            return;
        if (!v->frames || v->fp > v->frames_cap)
            continue;
        for (unsigned i = v->fp; i-- > 0;)
            if (v->frames[i].code == dflt_code)
                return;
    }
    backtrace_start();
    for (vm_state *v = vm; v; v = v->parent) {
        vm_backtrace_frame(v->code, v->ip);
        if (!v->frames || v->fp > v->frames_cap)
            continue;
        for (unsigned i = v->fp; i-- > 0;)
            vm_backtrace_frame(v->frames[i].code, v->frames[i].ip);
    }
    backtrace_end();
}

// Route a C-level error (primitive failure, undefined variable) through the
// Scheme exception system instead of aborting the VM: build an error object
// and invoke the current *current-exception-handler* in a new frame whose
// return address is the pinned OP_ERROR_RETURN marker. A handler that jumps
// to a continuation (guard, call/cc) replaces this frame via
// restore_continuation; one that returns normally falls into the marker and
// signals the "handler returned" error. Returns false (falling back to
// VM_ERROR) if the stdlib exception machinery is unavailable.
static bool vm_signal_error(vm_state *vm, const char *msg)
{
    if (!msg)
        msg = "unknown error";
    unsigned handler = lookup_silent(intern("*current-exception-handler*"),
                                     exception_state_env(vm->env));
    if (handler == TOK_ERROR) {
        VM_ERROR(vm, msg);
        return false;
    }
    if (!vm_reserve_stack(vm, 1))
        return false;
    code_object *marker = get_error_return_code();
    if (!marker) {
        VM_ERROR(vm, msg);
        return false;
    }
    GC_GUARD;
    gc_protect(&handler);
    unsigned error_obj = make_error_object_c(msg);
    if (error_obj == TOK_ERROR) {
        VM_ERROR(vm, msg);
        return false;
    }
    vm_capture_backtrace(vm, handler);
    // The handler reports the error now, or catches it.
    discard_error_diagnostic();
    // Run the handler with the marker as its return address.
    vm->signal_handler = handler;
    vm->code = marker;
    vm->ip = 0;
    vm->stack[vm->sp++] = error_obj;
    vm_apply(vm, handler, 1, false);
    return true;
}

// Scheme raise: dispatch OBJ (any object, not just an error object) to the
// current *current-exception-handler* with the pinned OP_ERROR_RETURN marker
// as its return address, so a returning handler falls into the marker which
// distinguishes the default handler (unhandled - already reported, propagate
// silently) from a user handler (R7RS violation). The stdlib raise is
// (raise-now obj); raise-now itself never returns normally - the marker
// terminates, or a handler that jumps to a continuation replaces this frame.
static void vm_handle_raise(vm_state *vm)
{
    unsigned handler = lookup_silent(intern("*current-exception-handler*"),
                                     exception_state_env(vm->env));
    if (handler == TOK_ERROR) {
        vm->sp--;
        VM_ERROR(vm, "raise: no exception handler");
        return;
    }
    code_object *marker = get_error_return_code();
    if (!marker) {
        vm->sp--;
        VM_ERROR(vm, "raise: no exception handler");
        return;
    }
    GC_GUARD;
    gc_protect(&handler);
    vm_capture_backtrace(vm, handler);
    vm->signal_handler = handler;
    vm->code = marker;
    vm->ip = 0;
    // The raised object is already the handler argument on the stack.
    vm_apply(vm, handler, 1, false);
}

// eval runs the compiled expression in THIS VM. A frame is pushed so that
// the unit's RETURN lands back here with its value on the stack, exactly as
// a call would, and the dispatch loop simply continues into the new code.
//
// It used to hand the expression to main.c's eval callback, which compiled
// it and ran it in a second vm_state on the C stack. Continuations do not
// survive that boundary. One captured out here and invoked in there was
// restored into the inner VM, which ran the rest of the program to
// completion - and then vm_run returned normally into this handler, which
// resumed the outer VM's stale state and ran the tail of the program a
// second time. (guard (e ...) (eval ...)) is the everyday shape of that.
// In the other direction, a continuation captured inside the eval'd code
// and re-entered after eval had returned found its frames ending in the
// inner VM's HALT. Run in place, both are ordinary frames of one VM.
static void vm_handle_eval(vm_state *vm, unsigned argc, unsigned *argv)
{
    // R7RS (and MIT Scheme) require the environment argument; the table
    // gives eval exactly 2.
    unsigned expr = argv[0];
    unsigned eval_env = argv[1];
    vm->sp -= argc;
    // Safe point: every live code object is in a frame or on the heap, and
    // nothing has been compiled for this eval yet.
    gc_sweep_code_objects_if_due();
    GC_GUARD;
    gc_protect(&expr);
    gc_protect(&eval_env);
    code_object *code = compile_for_eval(expr, eval_env);
    if (!code) {
        VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error
                                       : "eval: compilation failed");
        return;
    }
    if (!vm_code_is_well_formed(code)) {
        VM_ERROR(vm, "eval: invalid bytecode");
        return;
    }
    if (!push_frame(vm, vm->code, vm->ip, vm->bp, vm->sp, vm->env))
        return;
    vm->code = code;
    vm->ip = 0;
    vm->bp = vm->sp;
    vm->env = eval_env;
}

static void vm_write_arg_list(vm_state *vm, unsigned args)
{
    for (; args; args = cdr(args))
        vm->stack[vm->sp++] = car(args);
}

// Reserve space for an already validated argument list in one resize.
static bool vm_push_arg_list(vm_state *vm, unsigned args, unsigned count)
{
    if (!vm_reserve_stack(vm, count))
        return false;
    vm_write_arg_list(vm, args);
    return true;
}

// Multiple values are represented as a proper list.  Validate that invariant
// before walking it so malformed external payloads cannot trap the VM in a
// circular traversal while dispatching call-with-values.
static bool vm_push_multiple_values(vm_state *vm, unsigned values,
                                    unsigned *argc)
{
    if (!list_length_checked(values, argc, "call-with-values")) {
        VM_ERROR(vm, "call-with-values: invalid multiple values");
        return false;
    }
    return vm_push_arg_list(vm, values, *argc);
}

// Handle (apply proc arg1 ... args-list) - consolidated helper
// Returns true if apply was handled, false on error
static bool vm_handle_apply(vm_state *vm, unsigned argc, unsigned *argv,
                            bool tail)
{
    unsigned proc = argv[0]; // argc >= 1, checked by the caller
    if (argc == 1) { // (apply f), as in MIT, is (f)
        vm->sp -= 1;
        vm_apply(vm, proc, 0, tail);
        return true;
    }
    unsigned last_list = argv[argc - 1];
    unsigned last_count = 0;
    bool dotted;
    if (!apply_arg_list_checked(last_list, &last_count, &dotted)) {
        // Report every argument apply was spreading. argv is on the VM
        // stack, which the collector updates.
        GC_GUARD;
        unsigned all = last_list;
        gc_protect(&all);
        for (unsigned i = argc - 2; i >= 1; i--)
            all = alloc_cons(argv[i], all);
        show_apply_improper_list(all, dotted);
        VM_ERROR(vm, ctx.last_error); // as the interpreter reports it
        return false;
    }

    unsigned middle_count = argc - 2;
    if (middle_count > UINT_MAX - last_count) {
        VM_ERROR(vm, "apply: argument count overflow");
        return false;
    }

    // Reserve any extra space before overwriting the original arguments.
    if (last_count > 2 && !vm_reserve_stack(vm, last_count - 2))
        return false;
    argv = &vm->stack[vm->sp - argc];
    memmove(argv, argv + 1, middle_count * sizeof(*argv));
    vm->sp -= 2;
    vm_write_arg_list(vm, last_list);

    vm_apply(vm, proc, middle_count + last_count, tail);
    return true;
}

// Validate that the top N stack slots exist, then optionally box their fixnum
// values (for passing to primitives/closures). Primitives marked
// PRIM_FIXNUM_ARGS pass box == false, but the underflow check still applies.
static bool vm_prepare_stack_args(vm_state *vm, unsigned argc, bool box)
{
    if (argc > vm->sp) {
        VM_ERROR(vm, "stack underflow");
        return false;
    }
    if (!box)
        return true;
    // Collection updates slots in place and does not resize the VM stack.
    unsigned *argv = vm->stack + (vm->sp - argc);
    for (unsigned i = 0; i < argc; i++) {
        unsigned value = argv[i];
        if (IS_FIXNUM(value))
            argv[i] = store((int64_t)FIXNUM_VALUE(value));
    }
    return true;
}

// Pinned singleton code object that drives load: [OP_LOAD_STEP]. Each loaded
// form runs in a frame that returns here, so the forms run in this VM. The
// remaining forms sit on the stack, which continuations capture: escaping
// out of a loaded file, or re-entering one after load returned, behaves like
// any other call instead of crossing into a nested VM.
static code_object *load_driver_code = NULL;

static code_object *get_load_driver_code(void)
{
    if (load_driver_code)
        return load_driver_code;
    code_object *code = code_new();
    if (!code)
        return NULL;
    code_emit(code, OP_LOAD_STEP);
    code->gc_pinned = true;
    load_driver_code = code;
    return code;
}

// (load filename): read every form up front (as the interpreter does), then
// hand them to the load driver, which evaluates them one at a time in the
// current environment. Each form is compiled only when its turn comes, so a
// macro defined by one form is visible to the next.
static void vm_handle_load(vm_state *vm, unsigned argc, unsigned *argv)
{
    unsigned filename_cell = argv[0];
    vm->sp -= argc;
    code_object *driver = get_load_driver_code();
    if (!driver) {
        VM_ERROR(vm, "load: out of memory");
        return;
    }
    GC_GUARD;
    unsigned forms = 0;
    gc_protect(&forms);
    if (!reader_read_file_forms(filename_cell, &forms)) {
        VM_ERROR(vm, ctx.last_error);
        return;
    }

    // The driver needs both state slots before it can take over.
    if (!vm_reserve_stack(vm, 2))
        return;
    // The driver returns the last form's value through this frame.
    if (!push_frame(vm, vm->code, vm->ip, vm->bp, vm->sp, vm->env))
        return;
    vm->code = driver;
    vm->ip = 0;
    vm->stack[vm->sp++] = forms;
    vm->stack[vm->sp++] = CELL_UNSPECIFIC; // value of an empty file
}

// call-with-values: run the producer in THIS VM rather than a nested one,
// stashing the consumer on the stack and arranging for the producer to
// return into the pinned finisher code, so a continuation captured inside
// the producer snapshots the whole computation. In tail position the
// finisher replaces the current activation (it returns straight to our
// caller) and applies the consumer as a tail call, as R7RS requires.
static void vm_handle_call_with_values(vm_state *vm, unsigned argc,
                                       unsigned *argv, bool tail)
{
    unsigned producer = argv[0];
    unsigned consumer = argv[1];
    vm->sp -= argc;
    code_object *finish = get_cwv_finish_code();
    if (!finish) {
        VM_ERROR(vm, "call-with-values: out of memory");
        return;
    }
    GC_GUARD;
    gc_protect(&producer);
    gc_protect(&consumer);
    if (tail && vm->fp > 0) {
        // Drop this activation's stack window (locals included); the frame
        // that called it records where its operand stack began.
        unsigned base = vm->frames[vm->fp - 1].sp;
        if (base <= vm->sp)
            vm->sp = base;
    } else {
        // The frame's restore point excludes the stashed consumer: the
        // consumer is tail-applied from the finisher, and a stack-local
        // consumer's RETURN_LOCALS restores exactly this stack pointer.
        if (!push_frame(vm, vm->code, vm->ip, vm->bp, vm->sp, vm->env))
            return;
    }
    vm_push(vm, consumer);
    if (vm->error)
        return;
    vm->code = finish;
    vm->ip = 0;
    vm_apply(vm, producer, 0, false);
}

static void vm_build_stack_list(vm_state *vm, unsigned argc)
{
    if (argc == 0) {
        vm_push(vm, 0);
        return;
    }
    // Leave the boxed operands on the GC-traced stack during allocation.
    unsigned base = vm->sp - argc;
    unsigned list = make_list_from_argv(argc, &vm->stack[base]);
    vm->stack[base] = list;
    vm->sp = base + 1;
}

// Primitives handled directly by the VM for control flow or stack access.
// Shared by OP_PRIM (direct calls by name) and vm_apply (first-class uses
// such as (map call-with-values ...) or (apply apply ...)), so the two
// paths cannot disagree. Arguments are boxed and on top of the stack.
// Returns false if prim_id is an ordinary primitive.
static bool vm_apply_special_primitive(vm_state *vm, int64_t prim_id,
                                       unsigned argc, unsigned *argv,
                                       bool tail)
{
    // The control primitives' argument counts come from primitive_table.c,
    // checked here as apply_primitive_argv checks the others'.
    if (primitive_has_flag(prim_id, PRIM_SPECIAL) &&
        !primitive_check_argc((unsigned)prim_id, argc)) {
        vm->sp -= argc;
        vm_signal_error(vm, ctx.last_error);
        return true;
    }
    switch (prim_id) {
    case PLIST:
        vm_build_stack_list(vm, argc);
        return true;
    case PVALUES: {
        if (argc == 1)
            return true; // The sole value already occupies the result slot.
        if (argc == 0 && !vm_reserve_stack(vm, 1))
            return true;
        unsigned result = values_from_list(make_list_from_argv(argc, argv));
        vm->sp -= argc;
        vm->stack[vm->sp++] = result;
        return true;
    }
    case PVECTOR:
    case PVECAPPEND: {
        if (argc == 0 && !vm_reserve_stack(vm, 1))
            return true;
        unsigned result = prim_id == PVECTOR
                              ? make_vector_from_rooted_argv(argc, argv)
                              : make_vector_from_rooted_vectors(argc, argv);
        vm->sp -= argc;
        if (result == TOK_ERROR)
            vm_signal_error(vm, ctx.last_error);
        else
            vm->stack[vm->sp++] = result;
        return true;
    }
    case PCALLCC: {
        // call/cc: pass continuation to procedure
        GC_GUARD;
        unsigned proc = argv[0];
        vm->sp -= argc;
        gc_protect(&proc);
        unsigned cont = capture_continuation(vm);
        // Reuse the procedure's slot for its continuation argument.
        vm->stack[vm->sp++] = cont;
        vm_apply(vm, proc, 1, tail);
        return true;
    }
    case PAPPLY:
        vm_handle_apply(vm, argc, argv, tail);
        return true;
    case PRAISENOW:
        vm_handle_raise(vm);
        return true;
    case PCALLWITHVALUES:
        vm_handle_call_with_values(vm, argc, argv, tail);
        return true;
    case PEVAL:
        vm_handle_eval(vm, argc, argv);
        return true;
    case PINTERACTIONENV:
        vm_push(vm, interaction_environment(vm->env));
        return true;
    case PLOAD:
        vm_handle_load(vm, argc, argv);
        return true;
    default:
        return false;
    }
}

static void vm_apply_regular_primitive(vm_state *vm, int64_t prim_id,
                                       unsigned argc, unsigned *argv)
{
    // Keep arguments rooted until the primitive returns.
    unsigned result = apply_primitive_argv(prim_id, argc, argv);
    vm->sp -= argc;
    if (result == TOK_ERROR)
        vm_signal_error(vm, ctx.last_error[0] ? ctx.last_error
                                             : "primitive error");
    else if (argc == 0)
        vm_push(vm, result);
    else
        vm->stack[vm->sp++] = result;
}

static void vm_apply(vm_state *vm, unsigned fn, unsigned argc, bool tail)
{
    // A closure's code is checked when it is first called, not on every
    // call: only OP_CLOSURE makes closure cells, from a validated parent's
    // children, a reachable closure keeps its code registered, and whatever
    // changes the code afterwards (code_emit and friends) clears verified.
    // Closures forged through the C API are checked in full at that
    // boundary (vm_call_closure).
    code_object *code = NULL;
    bool skip_boxing = false;
    if (IS_BUILTIN(fn)) {
        // A primitive marked PRIM_FIXNUM_ARGS reads fixnums directly.
        skip_boxing = primitive_has_flag(CELL_ID(fn), PRIM_FIXNUM_ARGS);
    } else if (vm_is_closure_cell(fn)) {
        code = GET_CLOSURE_CODE(fn);
        if (__builtin_expect(!code || !code->verified, 0) &&
            !vm_code_is_well_formed(code)) {
            VM_ERROR(vm, "closure has invalid code object");
            return;
        }
        // Stack-local parameters stay in their stack slots, where tagged
        // fixnums are at home (OP_RECURSE moves them there unboxed too). A
        // frame or a rest list is heap structure and needs them boxed, as
        // does the arity error, which may show the arguments.
        skip_boxing =
            code->use_locals && !code->has_rest && argc == code->arity;
    }
    // Box every other argument's fixnum into a cell before binding. Protect
    // fn across boxing since store() can trigger GC.
    gc_protect(&fn);
    bool boxed_args = vm_prepare_stack_args(vm, argc, !skip_boxing);
    gc_unprotect(1);
    if (!boxed_args)
        return;
    if (IS_BUILTIN(fn)) {
        int64_t prim_id = CELL_ID(fn);

        // Get pointer to arguments on stack (no list building needed)
        unsigned *argv = &vm->stack[vm->sp - argc];

        // First-class uses of call/cc, apply, call-with-values, eval, ...
        // (apply_primitive_argv rejects them: "must be applied by the
        // evaluator").
        if (vm_apply_special_primitive(vm, prim_id, argc, argv, tail))
            return;

        vm_apply_regular_primitive(vm, prim_id, argc, argv);
        return;
    }

    // VM closure, its code checked above.
    if (code) {
        unsigned closure_env = GET_CLOSURE_ENV(fn);

        // Check arity (procedure_accepts, inlined for the call path). The
        // code object was checked on its first call (see `verified`).
        if ((code->has_rest ? argc < code->arity : argc != code->arity) ||
            (code->optional_max_plus_one &&
             argc >= code->optional_max_plus_one)) {
            vm_arity_error(vm, fn, argc);
            return;
        }

        // A stack-local procedure with a rest parameter keeps the extra
        // arguments as one list in the slot after the fixed ones.
        if (code->use_locals && code->has_rest) {
            // Building the rest list may collect. The callee has already
            // been popped from the VM stack, so keep both its code object
            // and its captured environment alive and forward the latter.
            gc_protect(&fn);
            gc_protect(&closure_env);
            bool packed = vm_pack_rest_args(vm, code->arity, &argc);
            gc_unprotect(2);
            if (!packed)
                return;
        }

        // For tail calls: if the CURRENT function uses locals, clean them up
        // by shifting args down to overwrite the old locals
        if (tail && vm->fp > 0 && vm->code->use_locals) {
            if (argc > vm->sp || vm->bp > vm->stack_cap ||
                argc > vm->stack_cap - vm->bp) {
                VM_ERROR(vm, "tail call stack window out of bounds");
                return;
            }
            // Shift new args down to overwrite old locals at bp
            memmove(&vm->stack[vm->bp], &vm->stack[vm->sp - argc],
                    argc * sizeof(unsigned));
            vm->sp = vm->bp + argc;
        }

        if (code->use_locals) {
            // Stack locals path: args stay on stack, no env frame needed
            unsigned new_bp = vm->sp - argc;

            if (tail && vm->fp > 0) {
                // Tail call to locals fn: args already at bp after shift above
                vm->bp = new_bp;
                vm->code = code;
                vm->ip = 0;
                vm->env = closure_env;
            } else {
                // Regular call: push frame
                // Save new_bp as restore_sp so RETURN_LOCALS restores correctly
                if (!push_frame(vm, vm->code, vm->ip, vm->bp, new_bp, vm->env))
                    return;
                vm->bp = new_bp;
                vm->code = code;
                vm->ip = 0;
                vm->env = closure_env;
            }
        } else {
            // Environment frame path (original): build frame from stack values
            if (code->params >= code->const_len) {
                VM_ERROR(vm, "closure has invalid parameter metadata");
                return;
            }
            gc_protect(&closure_env);
            unsigned params = code->constants[code->params];
            gc_protect(&params);
            // The active VM keeps the arguments rooted until the list is built.
            unsigned args = make_list_from_argv(argc, &vm->stack[vm->sp - argc]);
            vm->sp -= argc;
            gc_protect(&args);
            unsigned frame = code->has_rest ? bind_params(params, args)
                                            : alloc_cons(params, args);
            if (frame == TOK_ERROR) {
                gc_unprotect(3); // args, params, closure_env
                VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error
                                               : "wrong number of arguments");
                return;
            }
            gc_protect(&frame);
            unsigned new_env = alloc_cons(frame, closure_env);
            gc_unprotect(4);

            if (tail && vm->fp > 0) {
                // If caller used locals, those are still on the stack
                // above the saved frame. They need to be cleaned up.
                // (The frame.bp points to before the caller's locals)
                vm->code = code;
                vm->ip = 0;
                vm->env = new_env;
            } else {
                if (!push_frame(vm, vm->code, vm->ip, vm->bp, vm->sp, vm->env))
                    return;
                vm->code = code;
                vm->ip = 0;
                vm->env = new_env;
            }
        }
        return;
    }

    if (IS_FUNCTION(fn)) {
        // Legacy interpreted closure
        unsigned params = car(fn);
        unsigned body_env = cdr(fn);
        unsigned body = car(body_env);
        unsigned def_env = cdr(body_env);

        // Protect these values from GC during argument building
        gc_protect(&params);
        gc_protect(&body);
        gc_protect(&def_env);

        unsigned args = make_list_from_argv(argc, &vm->stack[vm->sp - argc]);
        vm->sp -= argc;
        gc_protect(&args);

        // Bind parameters
        unsigned frame = bind_params(params, args);
        gc_unprotect(1); // args
        if (frame == TOK_ERROR) {
            gc_unprotect(3); // def_env, body, params
            VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error
                                           : "wrong number of arguments");
            return;
        }
        gc_protect(&frame);
        unsigned new_env = alloc_cons(frame, def_env);
        gc_unprotect(4); // frame, def_env, body, params
        gc_protect(&body);
        gc_protect(&new_env);

        // Evaluate body using interpreter
        // For now, fall back to eval_cps
        // This allows mixed mode operation
        unsigned result = 0;
        unsigned expr = body;
        gc_protect(&expr);
        while (expr) {
            result = eval_cps(car(expr), new_env);
            if (vm->cps_continuation_transfer) {
                vm->cps_continuation_transfer = false;
                gc_unprotect(3);
                return;
            }
            expr = cdr(expr);
        }
        gc_unprotect(3);

        if (result == TOK_ERROR) {
            VM_ERROR(vm, "evaluation error");
            return;
        }

        vm_push(vm, result);
        return;
    }

    if (IS_CELL(fn) && CELL_TYPE(fn) == BT_VMCONT) {
        // VM continuation invocation
        if (!is_vm_continuation_object(fn)) {
            VM_ERROR(vm, "invalid continuation");
            return;
        }
        unsigned *argv = &vm->stack[vm->sp - argc];
        unsigned value;
        if (argc == 1) {
            value = argv[0];
        } else {
            GC_GUARD;
            gc_protect(&fn);
            // The VM stack already roots every argument.
            value = values_from_list(make_list_from_argv(argc, argv));
        }
        // A successful restore replaces the stack. On failure, keep the arguments.
        restore_continuation(vm, fn, value);
        return;
    }

    char repr[160];
    format_object_repr(repr, sizeof(repr), fn);
    show_error("The object %s is not applicable.", repr);
    VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error : "not a procedure");
}

// ============================================================================
// Main Execution Loop
// ============================================================================

// A TRMC call is truly tail-position only while no operation is pending.
static bool vm_can_tailcall(vm_state *vm)
{
    if (vm->code->trmc_mode == TRMC_MODE_NONE)
        return true;
    unsigned slot = vm->bp + vm->code->trmc_slot;
    unsigned last = vm->code->trmc_mode == TRMC_MODE_HOLE ? slot + 1 : slot;
    return slot >= vm->bp && last >= slot && last < vm->sp &&
           vm->stack[last] == 0;
}

// Decide whether a call in tail position may really replace this activation
// (see vm_can_tailcall). Sets vm->error if the TRMC state is malformed.
static bool vm_prepare_tailcall(vm_state *vm)
{
    bool tail = vm_can_tailcall(vm);
    if (!tail && vm->code->trmc_mode == TRMC_MODE_HOLE) {
        unsigned tail_idx;
        if (!vm_local_index(vm, vm->code->trmc_slot + 1, &tail_idx))
            return false;
        // A rebound callee may capture a continuation, unlike the statically
        // proven self-call. Freeze the pending prefix: each eventual return
        // must copy it rather than mutate a chain shared with that capture.
        vm->stack[tail_idx] = ctx.atom_false;
    }
    return tail;
}

static void vm_apply_tailcall(vm_state *vm, unsigned fn, unsigned argc)
{
    bool tail = vm_prepare_tailcall(vm);
    if (vm->error)
        return;
    vm_apply(vm, fn, argc, tail);
}

// ============================================================================
// Fast Dispatch Loop
// ============================================================================
//
// vm_dispatch below defines what every instruction does. vm_run_fast runs
// the frequent case of the frequent ones - operands of the expected type, a
// hit in the inline cache, room in the nursery and on the stack - with the
// instruction pointer and stack pointers in locals, and leaves everything
// else to it: an instruction that is not the frequent case goes to `slow`
// before it has changed anything, which writes the locals back to vm and
// returns, and vm_dispatch then executes that instruction in full (or finds
// that the instruction pointer has run off the code, or reports the error).
// So nothing here reports an error or runs a collection, except for the
// primitives OP_PRIM calls.
//
// It only runs verified code: every opcode is a known one with all of its
// operands present, jumps go to instruction boundaries, and the code ends in
// an OP_COUNT word that goes to `slow` (see vm_registered_code_is_well_formed).
// Stack bounds are not part of what the verifier checks, so they are checked
// here.
//
// Rules for what follows:
//   - `code`, `env` and the frame's `bp` mirror vm->code, vm->env and vm->bp,
//     which are written whenever the locals are. vm->ip, vm->sp and vm->fp
//     are stale while in the loop; SYNC_ROOTS brings up to date what a
//     collection looks at, SYNC everything.
//   - Allocation is by nursery_has_room and the inline allocators, which
//     then cannot collect.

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

// eq?: the same object, or two cells for one symbol, integer, character or
// primitive.
static inline bool vm_eq(unsigned a, unsigned b)
{
    if (a == b)
        return true;
    if (IS_FIXNUM(a))
        return IS_NUM(b) && CELL_ID(b) == FIXNUM_VALUE(a);
    if (IS_FIXNUM(b))
        return IS_NUM(a) && CELL_ID(a) == FIXNUM_VALUE(b);
    if (!IS_CELL(a) || !IS_CELL(b) || CELL_TYPE(a) != CELL_TYPE(b))
        return false;
    switch (CELL_TYPE(a)) {
    case BT_ATOM:
    case BT_NUM:
    case BT_CHAR:
    case BT_FUNCTION:
    case BT_BUILTIN:
        return CELL_ID(a) == CELL_ID(b);
    default:
        return false;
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

__attribute__((noinline)) static void vm_run_fast(vm_state *vm)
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

static unsigned vm_dispatch(vm_state *vm)
{
    // Register VM with GC system. Link to the suspended enclosing VM so the
    // GC can forward the entire chain, not just the innermost VM.
    vm_state *saved_active_vm = active_vm;
    vm->parent = saved_active_vm;
    active_vm = vm;

    while (vm->running) {
        if (vm->code && vm->code->verified && vm->ip <= vm->code->code_len) {
            vm_run_fast(vm);
            if (vm->error)
                goto vm_dispatch_error;
        }

        if (!vm->code) {
            VM_ERROR(vm, "null code object");
            break;
        }
        if (!vm->code->code) {
            VM_ERROR(vm, "null code array");
            break;
        }
        if (vm->ip >= vm->code->code_len) {
            VM_ERROR(vm, "instruction pointer out of bounds");
            break;
        }

        unsigned op = vm->code->code[vm->ip++];

        // Fast paths for most common opcodes (skip switch dispatch overhead)
        if (op == OP_CONST) {
            unsigned idx = vm->code->code[vm->ip++];
            unsigned const_val;
            if (!vm_get_const(vm->code, idx, &const_val)) {
                VM_ERROR(vm, "constant index out of bounds");
                break;
            }
            unsigned val = vm_unbox_fixnum_if_possible(const_val);
            if (__builtin_expect(vm->sp < vm->stack_cap, 1)) {
                vm->stack[vm->sp++] = val;
            } else {
                vm_push(vm, val);
            }
            continue;
        }

        if (op == OP_FIXNUM) {
            vm_push(vm, vm->code->code[vm->ip++]);
            goto vm_dispatch_error;
        }

        if (op == OP_LOOKUP || op == OP_LOOKUP_CACHED) {
            int64_t sym_id = vm->code->code[vm->ip];
            unsigned cache_word = vm->ip + 1;
            vm->ip += 3;
            unsigned val = ic_lookup(vm->code, cache_word, sym_id, vm->env);
            if (__builtin_expect(val != TOK_ERROR, 1)) {
                val = vm_unbox_fixnum_if_possible(val);
                if (__builtin_expect(vm->sp < vm->stack_cap, 1)) {
                    vm->stack[vm->sp++] = val;
                } else {
                    vm_push(vm, val);
                }
                continue;
            }
            vm_show_undefined_variable(sym_id, vm->env);
            vm_signal_error(vm, ctx.last_error);
            continue; // continue the dispatch loop (handler may have been set up)
        }

        // OP_CONST and OP_LOOKUP never reach the switch: the fast paths
        // above handle every instance.
        switch (op) {
        case OP_POP:
            vm_pop(vm);
            break;

        case OP_DUP: {
            unsigned val = vm_peek(vm, 0);
            if (!vm->error)
                vm_push(vm, val);
            break;
        }

        case OP_SWAP: {
            if (vm->sp < 2)
                VM_ERROR_BREAK(vm, "stack underflow");
            unsigned top = vm->sp - 1;
            unsigned val = vm->stack[top];
            vm->stack[top] = vm->stack[top - 1];
            vm->stack[top - 1] = val;
            break;
        }

        case OP_DEFINE: {
            int64_t sym_id = vm->code->code[vm->ip++];
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            val = ensure_boxed(val);
            // Protect val before alloc() which can trigger GC
            gc_protect(&val);
            // Create atom for variable name
            unsigned atom = alloc();
            CELL_TYPE(atom) = BT_ATOM;
            CELL_ID(atom) = sym_id;
            gc_protect(&atom);
            // The compiler has seen to primitive guards (env.h).
            if (defvar_compiled(atom, val, vm->env) == TOK_ERROR) {
                gc_unprotect(2);
                VM_ERROR_BREAK(vm, "define: invalid environment");
            }
            gc_unprotect(2);
            break;
        }

        case OP_DEFINE_ALIAS: {
            int64_t alias_id = vm->code->code[vm->ip++];
            int64_t target_id = vm->code->code[vm->ip++];
            unsigned target_cell = env_find_binding_cell(target_id, vm->env);
            if (!target_cell) {
                VM_ERROR(vm, "unbound variable in alias definition");
                break;
            }
            GC_GUARD;
            gc_protect(&target_cell);
            unsigned alias = alloc();
            gc_protect(&alias);
            CELL_TYPE(alias) = BT_ATOM;
            CELL_ID(alias) = alias_id;
            unsigned target = alloc();
            gc_protect(&target);
            CELL_TYPE(target) = BT_ATOM;
            CELL_ID(target) = target_id;
            if (defvar_alias(alias, target, target_cell, vm->env) == TOK_ERROR)
                VM_ERROR(vm, "define-alias: invalid environment");
            break;
        }

        case OP_DEFINE_ALIAS_REF: {
            // Alias to a binding resolved at macro-expansion time; using the
            // embedded cell (not a runtime name lookup) keeps a macro's
            // reference to a definition-site global from being captured by
            // a use-site local of the same name
            int64_t alias_id = vm->code->code[vm->ip++];
            unsigned const_idx = vm->code->code[vm->ip++];
            if (const_idx >= vm->code->const_len) {
                VM_ERROR(vm, "alias reference constant out of bounds");
                break;
            }
            unsigned binding_ref = vm->code->constants[const_idx];
            if (!IS_BINDING_REF(binding_ref)) {
                VM_ERROR(vm, "invalid alias reference constant");
                break;
            }
            unsigned target_cell = CELL_CAR(binding_ref);
            unsigned target_var = CELL_CDR(binding_ref);
            GC_GUARD;
            gc_protect(&target_cell);
            gc_protect(&target_var);
            unsigned alias = alloc();
            CELL_TYPE(alias) = BT_ATOM;
            CELL_ID(alias) = alias_id;
            gc_protect(&alias);
            if (defvar_alias(alias, target_var, target_cell, vm->env) ==
                TOK_ERROR)
                VM_ERROR(vm, "define-alias: invalid environment");
            break;
        }

        case OP_SET:
        case OP_SET_VOID: {
            int64_t sym_id = vm->code->code[vm->ip];
            unsigned cache_word = vm->ip + 1;
            vm->ip += 3;
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            // Boxing can collect, which retires the cache entry: consult
            // it only afterwards (see ic_set).
            val = ensure_boxed(val);
            unsigned old = ic_set(vm->code, cache_word, sym_id, vm->env, val);
            // setvar's message, as the interpreter reports it: an unbound
            // variable, or a binding in an immutable environment.
            if (old == TOK_ERROR)
                VM_ERROR_BREAK(vm, ctx.last_error[0] ? ctx.last_error
                                                  : "unbound variable in set!");
            // As in MIT, set! returns the previous value.
            if (op == OP_SET)
                vm->stack[vm->sp++] = old == CELL_UNASSIGNED ? CELL_UNSPECIFIC
                                                             : old;
            break;
        }

        case OP_TRMC_INIT: {
            // The accumulator sits just above the parameters, on the operand
            // stack rather than in vm_state: the collectors trace the whole
            // stack, so the slots are rooted for free, and being per-frame
            // each activation of the function gets its own - a vm_state field
            // would be shared between an outer and an inner one.
            // HOLE needs head and tail, FOLD needs only the pending list.
            unsigned slots = vm->code->trmc_mode == TRMC_MODE_HOLE ? 2 : 1;
            if (!vm_reserve_stack(vm, slots))
                break;
            vm->stack[vm->sp++] = 0;
            if (slots == 2)
                vm->stack[vm->sp++] = 0;
            break;
        }

        case OP_RESERVE_LOCALS: {
            // Slots for let-bound stack locals, above the parameters and any
            // TRMC accumulator. Like those, they are ordinary stack words: the
            // collectors trace them and a continuation copies them. A self
            // call (RECURSE) cuts the stack back to the parameters and jumps
            // here, so each iteration starts with cleared slots.
            unsigned n = vm->code->code[vm->ip++];
            if (!vm_reserve_stack(vm, n))
                break;
            memset(vm->stack + vm->sp, 0, n * sizeof(*vm->stack));
            vm->sp += n;
            break;
        }

        case OP_TRMC_PUSH: {
            unsigned symbol_index = vm->code->code[vm->ip++];
            unsigned symbol = 0;
            if (!vm_get_const(vm->code, symbol_index, &symbol) || !IS_ATOM(symbol)) {
                VM_ERROR(vm, "invalid deferred operator");
                break;
            }
            // FOLD mode. Prepending allocates but mutates nothing, so a
            // continuation captured anywhere in the body restores its own
            // accumulator value and rebuilds independently. That is the whole
            // reason this mode needs no restriction on the body.
            unsigned v = vm_pop(vm);
            if (vm->error)
                break;
            unsigned slot;
            if (!vm_local_index(vm, vm->code->trmc_slot, &slot)) {
                vm->sp++; // Leave the operand in place on invalid accumulator state.
                break;
            }
            // alloc_cons can collect; v and the accumulator both have to
            // survive it. The slot is on the traced stack, v is not any more.
            GC_GUARD;
            gc_protect(&v);
            // Keep the lexical environment, not the current operator value:
            // arguments (including recursion) finish before callee lookup.
            unsigned pending = alloc_cons(symbol, vm->env);
            gc_protect(&pending);
            pending = alloc_cons(v, pending);
            vm->stack[slot] = alloc_cons(pending, vm->stack[slot]);
            break;
        }

        case OP_TRMC_APPEND: {
            unsigned v = vm_pop(vm);
            if (vm->error)
                break;
            unsigned base, tail_idx;
            if (!vm_local_index(vm, vm->code->trmc_slot, &base) ||
                !vm_local_index(vm, vm->code->trmc_slot + 1, &tail_idx)) {
                vm->sp++; // Leave the operand in place on invalid accumulator state.
                break;
            }
            // list_append allocates, so it roots head, tail and v itself.
            // The stack slots still hold the pre-collection values while it
            // runs; the collectors forward those in place, and the copies
            // written back afterwards are the forwarded ones.
            unsigned head = vm->stack[base];
            unsigned tail = vm->stack[tail_idx];
            list_append(&head, &tail, v);
            vm->stack[base] = head;
            vm->stack[tail_idx] = tail;
            break;
        }

        case OP_TRMC_SPLICE: {
            // The append case. append copies every argument but the last, so
            // splicing a copy of this one onto the accumulator is the same
            // work the untransformed call would do - just done outermost
            // first, into a chain whose end stays open for the recursion's
            // result. That is also why the left fold is not quadratic here:
            // nothing is recopied on the next iteration.
            unsigned v = vm_pop(vm);
            if (vm->error)
                break;
            unsigned base, tail_idx;
            if (!vm_local_index(vm, vm->code->trmc_slot, &base) ||
                !vm_local_index(vm, vm->code->trmc_slot + 1, &tail_idx)) {
                vm->sp++; // Leave the operand in place on invalid accumulator state.
                break;
            }
            unsigned head = vm->stack[base];
            unsigned tail = vm->stack[tail_idx];
            bool ok = list_append_copy(&head, &tail, v, "append");
            vm->stack[base] = head;
            vm->stack[tail_idx] = tail;
            if (!ok)
                VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error
                                               : "append: improper list");
            break;
        }

        case OP_RETURN_LOCALS: {
            vm->ip++; // skip operand
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            if (vm->code->trmc_mode == TRMC_MODE_HOLE) {
                // Close the chain: the value this return produces fills the
                // hole at the end of the accumulator. An empty accumulator
                // means the function never appended, so the value stands.
                unsigned base, tail_idx;
                if (!vm_local_index(vm, vm->code->trmc_slot, &base) ||
                    !vm_local_index(vm, vm->code->trmc_slot + 1, &tail_idx)) {
                    vm->sp++;
                    break;
                }
                unsigned tail = vm->stack[tail_idx];
                if (tail == ctx.atom_false) {
                    unsigned args[2] = {vm->stack[base], val};
                    val = apply_primitive_argv(PAPPEND, 2, args);
                    if (val == TOK_ERROR) {
                        VM_ERROR(vm, "recursive call prefix copy failed");
                        break;
                    }
                } else if (tail) {
                    cell_set_cdr(tail, val);
                    val = vm->stack[base];
                }
            } else if (vm->code->trmc_mode == TRMC_MODE_FOLD) {
                // Replay the pending operations. The accumulator holds them
                // innermost-first, which is the order the untransformed
                // function would have applied them in as the recursion
                // unwound - so this is the same sequence of calls on the same
                // values, not a reassociation.
                unsigned acc_slot;
                if (!vm_local_index(vm, vm->code->trmc_slot, &acc_slot)) {
                    vm->sp++;
                    break;
                }
                if (vm->stack[acc_slot]) {
                    unsigned cell = vm->stack[acc_slot];
                    unsigned pending = car(cell);
                    unsigned binding = cdr(pending);
                    int64_t symbol = CELL_ID(car(binding));
                    unsigned fn = lookup_silent(symbol, cdr(binding));
                    if (fn == TOK_ERROR || fn == CELL_UNASSIGNED) {
                        vm_show_undefined_variable(symbol, cdr(binding));
                        vm_signal_error(vm, ctx.last_error);
                        break;
                    }
                    // Re-enter this return after one pending application.
                    // Normal VM frames make captured continuations replay the
                    // remaining immutable accumulator independently.
                    if (!vm_reserve_stack(vm, 2)) {
                        vm->sp++; // Keep the return value and pending operation.
                        break;
                    }
                    vm->stack[acc_slot] = cdr(cell);
                    vm->stack[vm->sp++] = car(pending);
                    vm->stack[vm->sp++] = val;
                    vm->ip -= 2;
                    vm_apply(vm, fn, 2, vm->stack[acc_slot] == 0);
                    break;
                }
            }
            if (vm->fp == 0) {
                vm->sp = vm->bp;
                vm_push(vm, val);
                vm->running = false;
            } else {
                unsigned restore_sp = vm->frames[vm->fp - 1].sp;
                pop_frame(vm);
                vm->sp = restore_sp;
                vm_push(vm, val);
            }
            break;
        }

        // Stack locals — direct access without environment lookup
        case OP_LOCAL_GET: {
            unsigned slot = vm->code->code[vm->ip++];
            unsigned idx;
            if (!vm_local_index(vm, slot, &idx))
                break;
            vm_push(vm, vm->stack[idx]);
            break;
        }
        case OP_LOCAL_GET0:
        case OP_LOCAL_GET1:
        case OP_LOCAL_GET2:
        case OP_LOCAL_GET3: {
            unsigned idx;
            if (!vm_local_index(vm, op - OP_LOCAL_GET0, &idx))
                break;
            vm_push(vm, vm->stack[idx]);
            break;
        }
        case OP_LOCAL_SET:
        case OP_LOCAL_SET_VOID: {
            unsigned slot = vm->code->code[vm->ip++];
            unsigned idx;
            if (!vm_local_index(vm, slot, &idx))
                break;
            // The value and its destination must occupy separate slots.
            if (idx == vm->sp - 1)
                VM_ERROR_BREAK(vm, "local slot out of bounds");
            unsigned old = vm->stack[idx];
            vm->stack[idx] = vm->stack[vm->sp - 1];
            if (op == OP_LOCAL_SET_VOID)
                vm->sp--;
            else // set! returns the previous value, as in MIT
                vm->stack[vm->sp - 1] = old == CELL_UNASSIGNED
                                            ? CELL_UNSPECIFIC : old;
            break;
        }

        case OP_CLOSURE: {
            unsigned child_idx = vm->code->code[vm->ip++];
            if (child_idx >= vm->code->children_len)
                VM_ERROR_BREAK(vm, "closure child index out of bounds");
            code_object *child = vm->code->children[child_idx];
            // A child stays registered while its parent is (the parent's
            // marking reaches it), so a verified one needs no registry probe.
            if (!(child && child->verified) && !vm_code_is_well_formed(child))
                VM_ERROR_BREAK(vm, "closure child index out of bounds");

            // Create code pointer cell (stores code_object* in ptr field)
            unsigned code_cell = alloc();
            CELL_TYPE(code_cell) = BT_CLOSURE;
            CELL_PTR(code_cell) = child;

            // Create closure cell: car = code_cell, cdr = env. It is built
            // as a pair and retagged so pair operations do not accept it.
            // Protect code_cell from GC during alloc_cons
            gc_protect(&code_cell);
            unsigned closure = alloc_cons(code_cell, vm->env);
            gc_unprotect(1);
            CELL_TYPE(closure) = BT_VMCLOSURE;

            vm_push(vm, closure);
            break;
        }

        case OP_CALL:
        case OP_TAILCALL: {
            unsigned argc = vm->code->code[vm->ip++];
            if (argc >= vm->sp)
                VM_ERROR_BREAK(vm, "stack underflow");
            unsigned fn = vm->stack[--vm->sp];
            vm_apply(vm, fn, argc, op == OP_TAILCALL);
            break;
        }

        case OP_TAILCALL_TRMC: {
            // A tail call from inside a TRMC body. While the accumulator is
            // empty this function's return would hand the value straight
            // back, so a real tail call is exactly equivalent - and R7RS
            // requires one, which a plain demotion to OP_CALL would break
            // unboundedly for a mutual recursion cycling through here.
            // Once something is pending the value has to come back to be
            // folded in, which is the same reason (cons x (f y)) was never a
            // tail call to begin with.
            unsigned argc = vm->code->code[vm->ip++];
            if (argc >= vm->sp)
                VM_ERROR_BREAK(vm, "stack underflow");
            unsigned fn = vm->stack[--vm->sp];
            vm_apply_tailcall(vm, fn, argc);
            break;
        }

        case OP_GUARD_PRIMITIVE: {
            // While no guarded name has been redefined or assigned, the
            // binding is still the primitive (see env.h).
            if (__builtin_expect(
                    env_primitive_guard_stable(vm->code->code[vm->ip + 1]), 1)) {
                vm->ip += 7;
                break;
            }
            unsigned target = vm->code->code[vm->ip++];
            unsigned symbol = vm->code->code[vm->ip++];
            unsigned expected = vm->code->code[vm->ip++];
            unsigned argc = vm->code->code[vm->ip++];
            bool tail = vm->code->code[vm->ip++];
            unsigned cache_word = vm->ip;
            vm->ip += 2;
            unsigned fn = ic_lookup(vm->code, cache_word, symbol, vm->env);
            if (fn == TOK_ERROR) {
                vm_show_undefined_variable(symbol, vm->env);
                vm_signal_error(vm, ctx.last_error);
            } else if (!IS_BUILTIN(fn) || CELL_ID(fn) != expected) {
                vm->ip = target;
                if (tail)
                    vm_apply_tailcall(vm, fn, argc);
                else
                    vm_apply(vm, fn, argc, false);
            }
            break;
        }

        case OP_RECURSE: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned argc = vm->code->code[vm->ip++];
            unsigned depth = vm->code->code[vm->ip++];
            if (argc >= vm->sp)
                VM_ERROR_BREAK(vm, "stack underflow");
            unsigned fn = vm->stack[--vm->sp];
            unsigned entry_env = vm->env;
            while (depth && IS_PAIR(entry_env)) {
                entry_env = cdr(entry_env);
                depth--;
            }
            if (depth) {
                VM_ERROR(vm, "recursive call environment depth out of bounds");
                break;
            }
            if (vm->code->use_locals && !vm->code->has_rest &&
                argc == vm->code->arity && vm_is_closure_cell(fn) &&
                GET_CLOSURE_CODE(fn) == vm->code &&
                GET_CLOSURE_ENV(fn) == entry_env) {
                unsigned extra = vm->code->trmc_mode == TRMC_MODE_HOLE ? 2 :
                    (vm->code->trmc_mode == TRMC_MODE_FOLD ? 1 : 0);
                if (argc > vm->sp || vm->bp > vm->sp - argc ||
                    argc > vm->sp - argc - vm->bp ||
                    extra > vm->sp - argc - vm->bp - argc) {
                    VM_ERROR(vm, "recursive call stack window out of bounds");
                    break;
                }
                // Keep the TRMC accumulator after the parameter window.
                // Parameter names may be shadowed in the current scope; the
                // callee's original slots are always the first argc locals.
                memmove(&vm->stack[vm->bp], &vm->stack[vm->sp - argc],
                        argc * sizeof(unsigned));
                vm->sp = vm->bp + argc + extra;
                vm->env = entry_env;
                vm->ip = target;
            } else {
                vm_apply_tailcall(vm, fn, argc);
            }
            break;
        }

        case OP_RETURN: {
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            if (vm->fp == 0) {
                // Top-level return
                vm_push(vm, val);
                vm->running = false;
            } else {
                pop_frame(vm); // restores code, ip, bp, env
                vm_push(vm, val);
            }
            break;
        }

        case OP_ERROR_RETURN: {
            // An exception handler dispatched by vm_signal_error returned
            // normally instead of jumping to a continuation. If it was the
            // default handler, its return IS the designed unhandled-error
            // path (it already printed "Unhandled exception: ..."); propagate
            // TOK_ERROR silently to the C boundary, which restores baseline
            // exception state. Any other handler returning from a
            // non-continuable exception is an R7RS error.
            unsigned dflt = lookup_silent(
                intern("*default-exception-handler*"),
                exception_state_env(vm->env));
            if (dflt != TOK_ERROR && vm->signal_handler == dflt) {
                backtrace_print_pending();
                VM_ERROR_BREAK(vm, NULL);
            } else {
                VM_ERROR_BREAK(
                    vm, "handler returned from non-continuable exception");
            }
        }

        case OP_LOAD_STEP: {
            // Stack: [.. remaining-forms last-value]; see vm_handle_load.
            if (vm->sp < 2)
                VM_ERROR_BREAK(vm, "load: corrupt driver state");
            unsigned forms = vm->stack[vm->sp - 2];
            if (forms && !IS_PAIR(forms))
                VM_ERROR_BREAK(vm, "load: corrupt driver state");
            if (!forms) {
                unsigned val = vm->stack[vm->sp - 1];
                vm->sp -= 2;
                if (vm->fp == 0) {
                    vm->stack[vm->sp++] = val;
                    vm->running = false;
                } else {
                    pop_frame(vm); // back to load's caller
                    vm_push(vm, val);
                }
                break;
            }
            // Compile while the form list is still rooted on the stack.
            vm->stack[vm->sp - 1] = 0;
            // Safe point, as in vm_handle_eval: the previous unit has
            // returned and the next is not compiled yet.
            gc_sweep_code_objects_if_due();
            code_object *unit = compile_for_eval(car(forms), vm->env);
            if (!unit)
                VM_ERROR_BREAK(vm, ctx.last_error[0] ? ctx.last_error
                                                     : "load: compilation failed");
            if (!vm_code_is_well_formed(unit))
                VM_ERROR_BREAK(vm, "load: invalid bytecode");
            // The unit's RETURN lands back on this instruction.
            if (!push_frame(vm, vm->code, vm->ip - 1, vm->bp, vm->sp - 1,
                            vm->env))
                break;
            forms = vm->stack[vm->sp - 2];
            vm->stack[vm->sp - 2] = cdr(forms);
            vm->sp--; // previous value
            vm->code = unit;
            vm->ip = 0;
            vm->bp = vm->sp;
            break;
        }

        case OP_CWV_FINISH: {
            // The producer arranged by PCALLWITHVALUES has returned.
            // Stack: [.., consumer, producer-result]. Unpack the result and
            // apply the consumer; its return (or the OP_RETURN following
            // this instruction, for synchronous appliers) pops the frame
            // saved before the producer ran.
            unsigned consumer, result;
            if (!vm_pop2(vm, &consumer, &result))
                break;
            GC_GUARD;
            gc_protect(&result);
            gc_protect(&consumer);
            unsigned consumer_argc = 0;
            if (IS_MULTIVAL(result)) {
                unsigned vals = car(result);
                if (!vm_push_multiple_values(vm, vals, &consumer_argc)) {
                    vm->sp += 2; // Expansion failed before writing arguments.
                    break;
                }
            } else {
                vm->stack[vm->sp++] = result;
                consumer_argc = 1;
            }
            // The consumer's continuation is that of call-with-values itself,
            // so it replaces this finisher activation (R7RS requires a tail
            // call). The OP_RETURN after this instruction is still reached
            // for primitives, which push their result synchronously.
            vm_apply(vm, consumer, consumer_argc, true);
            break;
        }

        case OP_JUMP: {
            unsigned target = vm->code->code[vm->ip++];
            vm->ip = target;
            break;
        }

        case OP_JUMPIF:
        case OP_JUMPIFNOT: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_FALSE(val) == (op == OP_JUMPIFNOT))
                vm->ip = target;
            break;
        }

        case OP_PRIM: {
            int64_t prim_id = vm->code->code[vm->ip++];
            unsigned argc_word = vm->code->code[vm->ip++];
            unsigned argc = argc_word & ~PRIM_TAIL_FLAG;

            // Ensure all args are boxed cell indices for primitives, except
            // for the audited ones that read tagged fixnums directly.
            if (!vm_prepare_stack_args(
                    vm, argc, !primitive_has_flag(prim_id, PRIM_FIXNUM_ARGS)))
                break;

            // Get pointer to arguments on stack (no list building needed)
            unsigned *argv = &vm->stack[vm->sp - argc];

            // Primitives that need the VM (apply, call-with-values, eval,
            // load, raise-now, ...). The compiler flags a call in tail
            // position; a TRMC body may still have to keep its frame.
            bool tail = (argc_word & PRIM_TAIL_FLAG) && vm_prepare_tailcall(vm);
            if (vm->error)
                break;
            if (vm_apply_special_primitive(vm, prim_id, argc, argv, tail))
                break;

            vm_apply_regular_primitive(vm, prim_id, argc, argv);
            break;
        }

        case OP_PUSHCONT: {
            if (!vm_reserve_stack(vm, 1))
                break;
            unsigned cont = capture_continuation(vm);
            vm->stack[vm->sp++] = cont;
            break;
        }

        case OP_CALLCC: {
            // Stack: [proc]
            unsigned proc = vm_pop(vm);
            if (vm->error)
                break;
            gc_protect(
                &proc); // Protect across capture_continuation which allocs
            unsigned cont = capture_continuation(vm);
            gc_unprotect(1);
            vm->stack[vm->sp++] = cont;
            vm_apply(vm, proc, 1, false);
            break;
        }

        case OP_PUSHENV: {
            // Push new empty frame onto environment
            unsigned frame = alloc_cons(0, 0);
            gc_protect(&frame);
            vm->env = alloc_cons(frame, vm->env);
            gc_unprotect(1);
            break;
        }

        case OP_POPENV: {
            // Pop frame from environment
            unsigned old_env = vm->env;
            if (vm->env) {
                vm->env = cdr(vm->env);
            }
            // Normally OP_LETREC_DONE already removed this mark. Keep this
            // defensive cleanup for malformed/unusual bytecode without
            // disturbing an outer initializer while a callee pops its scopes.
            if (vm->letrec_depth > 0 &&
                vm->letrecs[vm->letrec_depth - 1].frame == old_env)
                vm->letrec_depth--;
            break;
        }

        case OP_LETREC_MARK: {
            // Mark the current environment frame as being letrec-initialized
            unsigned count = vm->code->code[vm->ip++];
            (void)vm_push_letrec(vm, vm->env, count);
            break;
        }

        case OP_LETREC_DONE: {
            // End the innermost active letrec initialization.
            if (vm->letrec_depth == 0) {
                VM_ERROR(vm, "letrec initialization stack underflow");
                break;
            }
            vm->letrec_depth--;
            break;
        }

        // OP_CALLWITHVALUES intentionally has no handler: no compiler path
        // emits it (call-with-values goes through OP_PRIM), and a bytecode
        // producer cannot be run to completion from the middle of the
        // dispatch loop. Emitting it is a compiler bug, reported as an
        // unknown opcode below.

        case OP_DEFSYNTAX: {
            int64_t sym_id = vm->code->code[vm->ip++];
            unsigned transformer_form = vm_pop(vm);
            if (vm->error)
                break;

            // A procedural transformer was made when its define-syntax was
            // compiled; only its environment is the run-time one.
            bool procedural =
                macros_is_procedural_transformer(transformer_form);
            bool imported = macros_import_syntax_form(transformer_form);
            if (!imported && !procedural &&
                !syntax_rules_valid(transformer_form,
                                    syntax_default_ellipsis_id(vm->env),
                                    "define-syntax")) {
                VM_ERROR(vm, "define-syntax: invalid syntax-rules");
                break;
            }

            // CRITICAL: Protect transformer_form before any allocations
            gc_protect(&transformer_form);
            unsigned transformer =
                imported ? macros_make_import_syntax_binding(transformer_form,
                                                              vm->env)
                : procedural ? macros_rebind_procedural_transformer(
                                 transformer_form, vm->env)
                           : make_syntax_transformer(transformer_form,
                                                     vm->env);
            if (transformer == TOK_ERROR) {
                VM_ERROR(vm, "define-syntax: transformer creation failed");
                gc_unprotect(1);
                break;
            }
            gc_protect(&transformer);

            // Define in current environment
            unsigned atom = alloc();
            CELL_TYPE(atom) = BT_ATOM;
            CELL_ID(atom) = sym_id;
            gc_protect(&atom);
            if (defvar(atom, transformer, vm->env) == TOK_ERROR) {
                gc_unprotect(3);
                VM_ERROR_BREAK(vm, "define-syntax: invalid environment");
            }
            gc_unprotect(3);
            break;
        }

        case OP_HALT: {
            vm->running = false;
            break;
        }

        // Specialized opcodes for common operations
        case OP_CAR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "car");
            vm->stack[vm->sp++] = car(pair);
            break;
        }

        case OP_CDR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "cdr");
            vm->stack[vm->sp++] = cdr(pair);
            break;
        }

        case OP_CONS: {
            // Fixnum operands go in as they are: a pair may hold either
            // representation, and boxing each one cost a heap cell per
            // integer stored in a list.
            if (vm->sp < 2) {
                VM_ERROR(vm, "stack underflow");
                break;
            }
            unsigned base = vm->sp - 2;
            unsigned result = alloc_cons(vm->stack[base], vm->stack[base + 1]);
            vm->stack[base] = result;
            vm->sp = base + 1;
            break;
        }

        case OP_NULLP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_NIL(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_PAIRP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_PAIR(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_ADD1: {
            unsigned n = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_FIXNUM(n)) {
                int32_t val = FIXNUM_VALUE(n);
                vm_push_integer_result_in_freed_slot(vm, (int64_t)val + 1);
                break;
            }
            unsigned result = vm_add_one(n, 1);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, ctx.last_error[0] ? ctx.last_error
                                                     : "invalid operand");
            vm_push(vm, result);
            break;
        }

        case OP_SUB1: {
            unsigned n = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_FIXNUM(n)) {
                int32_t val = FIXNUM_VALUE(n);
                vm_push_integer_result_in_freed_slot(vm, (int64_t)val - 1);
                break;
            }
            unsigned result = vm_add_one(n, -1);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, ctx.last_error[0] ? ctx.last_error
                                                     : "invalid operand");
            vm_push(vm, result);
            break;
        }

        case OP_ZEROP: {
            unsigned n = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_FIXNUM(n)) {
                vm->stack[vm->sp++] =
                    n == MAKE_FIXNUM(0) ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_numeq_zero(&n);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PEQUAL, n, MAKE_FIXNUM(0)));
            vm_push(vm, result);
            break;
        }

        case OP_NOT: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_FALSE(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_EQ: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            vm->stack[vm->sp++] = vm_eq(a, b) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        // Specialized arithmetic opcodes (use direct binary operations)
        case OP_ADD: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                int64_t sum = (int64_t)FIXNUM_VALUE(a) + (int64_t)FIXNUM_VALUE(b);
                vm_push_integer_result_in_freed_slot(vm, sum);
                break;
            }
            int64_t left, right, sum;
            if (exact_int64_value(a, &left) && exact_int64_value(b, &right) &&
                !__builtin_add_overflow(left, right, &sum)) {
                vm_push_integer_result_in_freed_slot(vm, sum);
                break;
            }
            protect_and_box2(&a, &b);
            unsigned result = binary_add(a, b);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PPLUS, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_SUB: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                int64_t diff = (int64_t)FIXNUM_VALUE(a) - (int64_t)FIXNUM_VALUE(b);
                vm_push_integer_result_in_freed_slot(vm, diff);
                break;
            }
            int64_t left, right, diff;
            if (exact_int64_value(a, &left) && exact_int64_value(b, &right) &&
                !__builtin_sub_overflow(left, right, &diff)) {
                vm_push_integer_result_in_freed_slot(vm, diff);
                break;
            }
            protect_and_box2(&a, &b);
            unsigned result = binary_sub(a, b);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PMINUS, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_MUL: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                int64_t prod = (int64_t)FIXNUM_VALUE(a) * (int64_t)FIXNUM_VALUE(b);
                vm_push_integer_result_in_freed_slot(vm, prod);
                break;
            }
            int64_t left, right, product;
            if (exact_int64_value(a, &left) && exact_int64_value(b, &right) &&
                !__builtin_mul_overflow(left, right, &product)) {
                vm_push_integer_result_in_freed_slot(vm, product);
                break;
            }
            protect_and_box2(&a, &b);
            unsigned result = binary_mul(a, b);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PTIMES, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_DIV: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                int32_t va = FIXNUM_VALUE(a), vb = FIXNUM_VALUE(b);
                if (vb == 0)
                    VM_ERROR_BREAK(vm, "Division by zero signalled by /.");
                if (va % vb == 0) {
                    int64_t q = (int64_t)va / (int64_t)vb;
                    vm_push_integer_result_in_freed_slot(vm, q);
                } else {
                    unsigned result = normalize_rational(va, vb);
                    vm->stack[vm->sp++] = result;
                }
                break;
            }
            int64_t left, right;
            if (exact_int64_value(a, &left) &&
                exact_int64_value(b, &right) && right != 0 &&
                !(left == INT64_MIN && right == -1)) {
                if (left % right == 0) {
                    vm_push_integer_result_in_freed_slot(vm, left / right);
                    break;
                }
                // Sign normalization can overflow only for a negative divisor
                // when either operand is INT64_MIN.
                if (right > 0 || (left != INT64_MIN && right != INT64_MIN)) {
                    unsigned result = normalize_rational(left, right);
                    vm->stack[vm->sp++] = result;
                    break;
                }
            }
            protect_and_box2(&a, &b);
            unsigned result = binary_div(a, b);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PDIV, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_MOD: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                int32_t va = FIXNUM_VALUE(a), vb = FIXNUM_VALUE(b);
                if (vb == 0)
                    VM_ERROR_BREAK(vm, vm_primitive_error(PMOD, a, b));
                int32_t r = va % vb;
                if ((r > 0 && vb < 0) || (r < 0 && vb > 0))
                    r += vb;
                vm->stack[vm->sp++] = MAKE_FIXNUM(r);
                break;
            }
            int64_t left, right;
            if (exact_int64_value(a, &left) &&
                exact_int64_value(b, &right) && right != 0) {
                int64_t remainder = right == -1 ? 0 : left % right;
                if ((remainder > 0 && right < 0) ||
                    (remainder < 0 && right > 0))
                    remainder += right;
                vm_push_integer_result_in_freed_slot(vm, remainder);
                break;
            }
            protect_and_box2(&a, &b);
            unsigned result = binary_mod(a, b);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PMOD, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        // Specialized comparison opcodes (use direct binary operations)
        case OP_LT: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                vm->stack[vm->sp++] =
                    vm_fixnum_order_key(a) < vm_fixnum_order_key(b) ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_compare_numbers(&a, &b, CMP_LT);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PLT, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_GT: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                vm->stack[vm->sp++] =
                    vm_fixnum_order_key(a) > vm_fixnum_order_key(b) ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_compare_numbers(&a, &b, CMP_GT);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PGT, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_LE: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                vm->stack[vm->sp++] =
                    vm_fixnum_order_key(a) <= vm_fixnum_order_key(b) ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_compare_numbers(&a, &b, CMP_LE);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PLEQ, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_GE: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                vm->stack[vm->sp++] =
                    vm_fixnum_order_key(a) >= vm_fixnum_order_key(b) ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_compare_numbers(&a, &b, CMP_GE);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PGEQ, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        case OP_NUMEQ: {
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                vm->stack[vm->sp++] = a == b ? ctx.atom_true : ctx.atom_false;
                break;
            }
            unsigned result = vm_compare_numbers(&a, &b, CMP_EQ);
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, vm_primitive_error(PEQUAL, a, b));
            vm->stack[vm->sp++] = result;
            break;
        }

        // More list operations
        case OP_CADR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "cadr");
            unsigned inner = cdr(pair);
            VM_CHECK_PAIR(vm, inner, pair, "cadr");
            vm->stack[vm->sp++] = car(inner);
            break;
        }

        case OP_CDDR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "cddr");
            unsigned inner = cdr(pair);
            VM_CHECK_PAIR(vm, inner, pair, "cddr");
            vm->stack[vm->sp++] = cdr(inner);
            break;
        }

        case OP_SETCAR:
        case OP_SETCDR: {
            unsigned pair, val;
            if (!vm_pop2(vm, &pair, &val))
                break;
            bool set_car = op == OP_SETCAR;
            VM_CHECK_PAIR(vm, pair, pair, set_car ? "set-car!" : "set-cdr!");
            // Like cons, which puts fixnums in pairs as they are.
            if (set_car)
                cell_set_car(pair, val);
            else
                cell_set_cdr(pair, val);
            vm->stack[vm->sp++] = CELL_UNSPECIFIC;
            break;
        }

        case OP_LIST1:
        case OP_LIST2:
        case OP_LIST3:
        case OP_LISTN: {
            unsigned count = op == OP_LISTN ? vm->code->code[vm->ip++]
                                            : op - OP_LIST1 + 1;
            if (count > vm->sp) {
                VM_ERROR(vm, "stack underflow");
                break;
            }
            vm_build_stack_list(vm, count);
            break;
        }

        // Fused compare-and-jump opcodes
        case OP_JUMPIFNULL:
        case OP_JUMPIFNOTNULL: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned val = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_NIL(val) == (op == OP_JUMPIFNULL))
                vm->ip = target;
            break;
        }

        case OP_JUMPIFZERO:
        case OP_JUMPIFNOTZERO: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned n = vm_pop(vm);
            if (vm->error)
                break;
            bool is_zero;
            if (IS_FIXNUM(n)) {
                is_zero = n == MAKE_FIXNUM(0);
            } else {
                unsigned result = vm_numeq_zero(&n);
                if (result == TOK_ERROR)
                    VM_ERROR_BREAK(vm, vm_primitive_error(PEQUAL, n, MAKE_FIXNUM(0)));
                is_zero = result == ctx.atom_true;
            }
            if (is_zero == (op == OP_JUMPIFZERO))
                vm->ip = target;
            break;
        }

        // Additional list accessors
        case OP_CAAR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "caar");
            unsigned inner = car(pair);
            VM_CHECK_PAIR(vm, inner, pair, "caar");
            vm->stack[vm->sp++] = car(inner);
            break;
        }

        case OP_CDAR: {
            unsigned pair = vm_pop(vm);
            VM_CHECK_PAIR(vm, pair, pair, "cdar");
            unsigned inner = car(pair);
            VM_CHECK_PAIR(vm, inner, pair, "cdar");
            vm->stack[vm->sp++] = cdr(inner);
            break;
        }

        // Type predicates
        case OP_SYMBOLP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_SYMBOL(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_NUMBERP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            if (IS_FIXNUM(val)) {
                vm->stack[vm->sp - 1] = ctx.atom_true;
                break;
            }
            bool is_num = (val != 0) && is_numeric(val);
            vm->stack[vm->sp - 1] = is_num ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_STRINGP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_STRING(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_VECTORP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] = IS_VECTOR(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_BOOLEANP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] =
                (val == ctx.atom_true || val == ctx.atom_false) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_LISTP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            vm->stack[vm->sp - 1] =
                proper_list_silent(val) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_INTEGERP: {
            unsigned val = vm_peek(vm, 0);
            if (vm->error)
                break;
            if (IS_FIXNUM(val)) {
                vm->stack[vm->sp - 1] = ctx.atom_true;
                break;
            }
            bool is_int = false;
            if (val != 0 && is_numeric(val)) {
                if (IS_NUM(val) || IS_BIGNUM(val)) {
                    is_int = true;
                } else if (IS_INEXACT(val)) {
                    double d = to_double(val);
                    is_int = isfinite(d) && floor(d) == d;
                }
            }
            vm->stack[vm->sp - 1] = is_int ? ctx.atom_true : ctx.atom_false;
            break;
        }

        // Keep the arguments rooted on the stack during primitive calls.
        case OP_LENGTH:
        case OP_APPEND:
        case OP_REVERSE: {
            if (op == OP_LENGTH) {
                unsigned value = vm_peek(vm, 0);
                if (vm->error)
                    break;
                if (IS_PAIR(value) || IS_NIL(value)) {
                    unsigned length;
                    vm->sp--;
                    if (!list_argument_length(value, &length, 0, "length"))
                        VM_ERROR_BREAK(vm, ctx.last_error);
                    vm_push_integer_result_in_freed_slot(vm, length);
                    break;
                }
            }
            unsigned argc = op == OP_APPEND ? 2 : 1;
            if (!vm_prepare_stack_args(vm, argc, true))
                break;
            unsigned result = apply_primitive_argv(
                op == OP_LENGTH ? PLENGTH : op == OP_APPEND ? PAPPEND : PREVERSE,
                argc, &vm->stack[vm->sp - argc]);
            vm->sp -= argc;
            if (result == TOK_ERROR)
                VM_ERROR_BREAK(vm, ctx.last_error[0] ? ctx.last_error
                                                     : "invalid list");
            vm->stack[vm->sp++] = result;
            break;
        }

        // Vector operations
        case OP_VECTORREF: {
            unsigned vec, idx;
            if (!vm_pop2(vm, &vec, &idx))
                break;
            vector_data *vd;
            unsigned i;
            if (!vm_expect_vector_index(vm, vec, idx, "vector-ref", &vd, &i))
                goto vm_dispatch_error;
            vm->stack[vm->sp++] = vd->data[i];
            break;
        }

        case OP_VECTORSET: {
            if (vm->sp < 3)
                VM_ERROR_BREAK(vm, "stack underflow");
            vm->sp -= 3;
            unsigned vec = vm->stack[vm->sp];
            unsigned idx = vm->stack[vm->sp + 1];
            unsigned val = vm->stack[vm->sp + 2];
            unsigned i;
            if (!vm_expect_vector_index(vm, vec, idx, "vector-set!", NULL, &i))
                goto vm_dispatch_error;
            gc_protect(&vec);
            val = ensure_boxed(val);
            gc_unprotect(1);
            vector_set_elem(vec, (unsigned)i, val);
            vm->stack[vm->sp++] = CELL_UNSPECIFIC;
            break;
        }

        // Record operations, as prim_record.c's %record-of? and %record-ref
        case OP_RECORDOF: {
            unsigned obj, rtd;
            if (!vm_pop2(vm, &obj, &rtd))
                break;
            vm->stack[vm->sp++] =
                record_of_type(obj, rtd) ? ctx.atom_true : ctx.atom_false;
            break;
        }

        case OP_RECORDREF: {
            if (vm->sp < 4)
                VM_ERROR_BREAK(vm, "stack underflow");
            vm->sp -= 4;
            unsigned rec = vm->stack[vm->sp];
            unsigned rtd = vm->stack[vm->sp + 1];
            unsigned idx = vm->stack[vm->sp + 2];
            unsigned who = vm->stack[vm->sp + 3];
            unsigned *slot = record_field_slot(rec, rtd, idx, who);
            if (!slot) {
                vm_signal_error(vm, ctx.last_error);
                break;
            }
            vm->stack[vm->sp++] = *slot;
            break;
        }

        case OP_VECTORLEN: {
            if (vm->sp < 1)
                VM_ERROR_BREAK(vm, "stack underflow");
            unsigned vec = vm_pop(vm);
            vector_data *vd =
                vm_expect_vector_data(vm, vec, "vector-length");
            if (!vd)
                goto vm_dispatch_error;
            vm_push_integer_result_in_freed_slot(vm, vd->len);
            break;
        }

        // Numeric operations
        case OP_ABS: {
            unsigned n = vm_pop(vm);
            if (vm->error)
                break;
            if (IS_FIXNUM(n)) {
                int32_t val = FIXNUM_VALUE(n);
                if (val >= 0)
                    vm->stack[vm->sp++] = n;
                else
                    vm_push_integer_result_in_freed_slot(vm, -(int64_t)val);
                break;
            }
            if (IS_NUM(n)) {
                int64_t val = CELL_ID(n);
                if (val >= 0) {
                    vm->stack[vm->sp++] = n;
                } else if (val == INT64_MIN) {
                    bignum *bn = bn_from_int(val);
                    if (!bn) {
                        VM_ERROR_BREAK(vm, "abs: out of memory");
                    }
                    bn_neg_ip(bn);
                    unsigned result = store_integer(bn);
                    vm->stack[vm->sp++] = result;
                } else {
                    vm_push_integer_result_in_freed_slot(vm, -val);
                }
            } else if (IS_BIGNUM(n)) {
                bignum *bn = get_bignum(n);
                if (!bn) {
                    VM_ERROR_BREAK(vm, "abs: not a number");
                }
                if (bn->sign) {
                    unsigned result =
                        vm_store_bignum_neg(vm, bn, "abs: out of memory");
                    if (result == TOK_ERROR) {
                        VM_ERROR_BREAK(vm, "abs: out of memory");
                    }
                    vm->stack[vm->sp++] = result;
                } else {
                    vm->stack[vm->sp++] = n;
                }
            } else if (IS_INEXACT(n)) {
                unsigned result = store_inexact(fabs(to_double(n)));
                vm->stack[vm->sp++] = result;
            } else if (IS_RATIONAL(n)) {
                if (is_negative_number(car(n))) {
                    GC_GUARD;
                    gc_protect(&n);
                    unsigned abs_num = negate_number(car(n));
                    if (abs_num == TOK_ERROR) {
                        VM_ERROR_BREAK(vm, "abs: out of memory");
                    }
                    gc_protect(&abs_num);
                    unsigned denom = cdr(n);
                    gc_protect(&denom);
                    unsigned result = alloc();
                    CELL_TYPE(result) = BT_RATIONAL;
                    CELL_CAR(result) = abs_num;
                    CELL_CDR(result) = denom;
                    vm->stack[vm->sp++] = result;
                } else {
                    vm->stack[vm->sp++] = n;
                }
            } else {
                unsigned argv[1] = {n};
                discard_error_diagnostic();
                ctx.last_error[0] = '\0';
                apply_primitive_argv(PABS, 1, argv);
                VM_ERROR(vm, ctx.last_error[0] ? ctx.last_error
                                               : "abs: not a number");
            }
            break;
        }

        // Fused compare-and-branch
        case OP_NUMEQ_JUMPIFNOT: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            bool eq;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                eq = (a == b);
            } else {
                unsigned result = vm_compare_numbers(&a, &b, CMP_EQ);
                if (result == TOK_ERROR)
                    VM_ERROR_BREAK(vm, vm_primitive_error(PEQUAL, a, b));
                eq = (result == ctx.atom_true);
            }
            if (!eq)
                vm->ip = target;
            break;
        }

        // Fused comparison + branch opcodes (LT, GT, LE, GE)
        case OP_LT_JUMPIFNOT:
        case OP_GT_JUMPIFNOT:
        case OP_LE_JUMPIFNOT:
        case OP_GE_JUMPIFNOT: {
            unsigned target = vm->code->code[vm->ip++];
            unsigned a, b;
            if (!vm_pop2(vm, &a, &b))
                break;
            bool cond;
            if (IS_FIXNUM(a) && IS_FIXNUM(b)) {
                unsigned va = vm_fixnum_order_key(a);
                unsigned vb = vm_fixnum_order_key(b);
                switch (op) {
                case OP_LT_JUMPIFNOT: cond = (va < vb); break;
                case OP_GT_JUMPIFNOT: cond = (va > vb); break;
                case OP_LE_JUMPIFNOT: cond = (va <= vb); break;
                case OP_GE_JUMPIFNOT: cond = (va >= vb); break;
                default: cond = false; break;
                }
            } else {
                cmp_op order = op == OP_LT_JUMPIFNOT ? CMP_LT
                               : op == OP_GT_JUMPIFNOT ? CMP_GT
                               : op == OP_LE_JUMPIFNOT ? CMP_LE
                                                       : CMP_GE;
                unsigned result = vm_compare_numbers(&a, &b, order);
                if (result == TOK_ERROR)
                    VM_ERROR_BREAK(vm, vm_primitive_error(
                        op == OP_LT_JUMPIFNOT   ? PLT
                        : op == OP_GT_JUMPIFNOT ? PGT
                        : op == OP_LE_JUMPIFNOT ? PLEQ
                                                      : PGEQ,
                        a, b));
                cond = (result == ctx.atom_true);
            }
            if (!cond)
                vm->ip = target;
            break;
        }

        // Superinstructions: fused LOOKUP + arithmetic
        default:
            VM_ERROR(vm, "unknown opcode");
            break;
        }
vm_dispatch_error:
        // A VM-level error is a Scheme error (R7RS): signal it through the
        // exception system so guard can catch C-level failures such as type
        // errors in quickened opcodes. vm_signal_error dispatches the
        // current handler with the pinned OP_ERROR_RETURN marker as its
        // return address; a handler that jumps to a continuation restores
        // the VM (execution resumes), while one that returns normally falls
        // into the marker and this loop terminates below.
        if (vm->error) {
            if (vm->code == error_return_code) {
                break; // marker: handler returned normally - terminal
            }
            const char *msg = vm->error_msg ? vm->error_msg : "primitive error";
            vm->error = false;
            vm->running = true;
            if (!vm_signal_error(vm, msg)) {
                break; // dispatch failed - terminal
            }
        }
    }

    // Unregister VM from GC system
    active_vm = saved_active_vm;
    vm->parent = NULL;

    if (vm->error) {
        // error_msg is NULL when the default exception handler returned from
        // a raise/error dispatch - that path already printed "Unhandled
        // exception: ..." and propagates TOK_ERROR silently.
        if (vm->error_msg)
            show_error("VM error: %s", vm->error_msg);
        return TOK_ERROR;
    }

    if (vm->sp > 0) {
        unsigned result = vm->stack[vm->sp - 1];
        return IS_FIXNUM(result) ? ensure_boxed(result) : result;
    }
    return 0;
}

unsigned vm_run(vm_state *vm, code_object *code, unsigned env)
{
    LISP_ASSERT_MSG(vm != NULL, "vm_run: null vm");
    if (!vm_code_is_well_formed(code)) {
        vm->error = true;
        vm->error_msg = "invalid bytecode";
        show_error("VM error: %s", vm->error_msg);
        return TOK_ERROR;
    }

    vm->code = code;
    vm->ip = 0;
    vm->env = env;
    // Preserve arguments preloaded by vm_call_closure for stack-local
    // closures; ordinary VM runs always start with an empty operand stack.
    if (!code->use_locals)
        vm->sp = 0;
    vm->fp = 0;
    vm->bp = 0;
    vm->letrec_depth = 0;
    vm->running = true;
    vm->error = false;
    vm->error_msg = NULL;
    return vm_dispatch(vm);
}

// ============================================================================
// GC Integration
// ============================================================================

void gc_update_vm_roots(vm_state *vm)
{
    if (!vm)
        return;

    // Update stack values
    for (unsigned i = 0; i < vm->sp; i++) {
        vm->stack[i] = collect(vm->stack[i]);
    }

    // Update frame environments
    for (unsigned i = 0; i < vm->fp; i++) {
        vm->frames[i].env = collect(vm->frames[i].env);
    }

    // Update current environment
    vm->env = collect(vm->env);
    for (unsigned i = 0; i < vm->letrec_depth; i++)
        vm->letrecs[i].frame = collect(vm->letrecs[i].frame);
    vm->signal_handler = collect(vm->signal_handler);

    // Update code object constants
    gc_collect_code(vm->code);
}

// Update VM roots for minor GC (uses collect_to_old instead of collect)
void gc_update_vm_roots_minor(vm_state *vm, unsigned (*collector)(unsigned))
{
    if (!vm)
        return;

    // Update stack values
    for (unsigned i = 0; i < vm->sp; i++) {
        vm->stack[i] = collector(vm->stack[i]);
    }

    // Update frame environments
    for (unsigned i = 0; i < vm->fp; i++) {
        vm->frames[i].env = collector(vm->frames[i].env);
    }

    // Update current environment
    vm->env = collector(vm->env);
    for (unsigned i = 0; i < vm->letrec_depth; i++)
        vm->letrecs[i].frame = collector(vm->letrecs[i].frame);
    vm->signal_handler = collector(vm->signal_handler);
}
