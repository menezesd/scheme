#ifndef VM_INTERNAL_H
#define VM_INTERNAL_H

/**
 * @file vm_internal.h
 * @brief What the parts of the virtual machine share
 *
 * vm.c defines what every instruction does; vm_translate.c turns code that is
 * run often into a denser form, and vm_fast.c runs that.
 */

#include "bytecode.h"
#include "context.h"
#include "env.h"
#include <limits.h>

// ============================================================================
// Translated code
// ============================================================================
//
// Code that has run a few times is translated (vm_translate.c) for the fast
// loop (vm_fast.c), which runs nothing else. A translation is an array of
// words, code->fast. The first code_len + 1 map each instruction pointer to
// the offset in the array of the instruction to resume at there, or 0 if
// there is none: the loop cannot be entered at that point. The instructions
// follow. Each is an opcode of the enumeration below, the bytecode
// instruction pointer it stands for, and its operands.
//
// Most compute something from one or two values, and come in one form for
// each place those can be: S, on the stack; L, in a local slot; K, in the
// instruction. (LK takes its first operand from a slot, its second from the
// instruction.) The words after the instruction pointer are
//
//   value forms    the slots or constants, in a field of one or two words
//   _BRANCH forms  the same, then how far to move pc if the condition holds,
//                  and how far if it does not

#define FAST_UNARY_FORMS(X, name) X(name##_S) X(name##_L)
#define FAST_BINARY_FORMS(X, name)                                             \
    X(name##_SS) X(name##_SL) X(name##_SK) X(name##_LL) X(name##_LK)

#define FAST_UNARY_OPS(X)                                                      \
    X(CAR) X(CDR) X(CAAR) X(CADR) X(CDAR) X(CDDR) X(ABS) X(LENGTH) X(REVERSE)  \
    X(VECTORLEN)
#define FAST_BINARY_OPS(X)                                                     \
    X(ADD) X(SUB) X(MUL) X(DIV) X(MOD) X(CONS) X(VECTORREF)
// These answer yes or no, and have _BRANCH forms.
#define FAST_TEST_OPS(X)                                                       \
    X(NULLP) X(PAIRP) X(NOT) X(ZEROP) X(SYMBOLP) X(VECTORP) X(STRINGP) X(LISTP)
#define FAST_COMPARE_OPS(X)                                                    \
    X(LT) X(GT) X(LE) X(GE) X(NUMEQ) X(EQ) X(RECORDOF)

// The same for primitives without a bytecode instruction of their own, which
// an OP_PRIM calls: STRREF does what PSTRREF does.
#define FAST_PRIM_UNARY_OPS(X) X(STRLEN) X(CHARCODE)
#define FAST_PRIM_BINARY_OPS(X) X(STRREF) X(QUOTIENT) X(REMAINDER)
#define FAST_PRIM_TEST_OPS(X) X(CHARP)
#define FAST_PRIM_COMPARE_OPS(X) X(CHAREQ) X(CHARLT)

// The rest, with the operands that follow the instruction pointer. A
// variable is three words: its symbol, the index of its inline cache entry,
// and its stamp bucket (see ic_lookup). `next` is the instruction pointer to
// return to.
#define FAST_OTHER_OPS(X)                                                      \
    X(SLOW)             /* leave the loop, for vm_dispatch to do this one */   \
    X(PUSH_L)           /* slot */                                             \
    X(PUSH_K)           /* value */                                            \
    X(PUSH_CONST)       /* constant index */                                   \
    X(POP)                                                                     \
    X(DUP)                                                                     \
    X(PRODUCT_SUM) /* (slot * slot) + (slot * slot) */                         \
    X(PRODUCT_ADD) /* (slot * slot) + slot */                                  \
    X(ADD_PRODUCT) /* stack top + (slot * slot) */                             \
    X(ADD_DIFFERENCE) /* (slot - slot) + slot */                               \
    X(ADD_STORE_PROBE) /* same layout as ADD_STORE_LL */                       \
    X(SUM_LOOP)      /* ADD_LK and its counted loop body */                    \
    X(ADD_STORE_FLOAT) /* same layout as ADD_STORE_LL */                       \
    X(ADD_STORE_LL) /* two operands, destination slot */                       \
    X(ADD_STORE_LK) /* two operands, destination slot */                       \
    X(STORE_S)          /* slot: pop into it */                                \
    X(STORE_L)          /* slot, slot to copy to it */                         \
    X(STORE_K)          /* slot, value */                                      \
    X(LOOKUP)           /* variable, and two words that are not used */        \
    X(LOOKUP_STEADY)    /* variable, its cell, env_steady_epoch when that was  \
                           noted. Becomes LOOKUP if it cannot be noted. */     \
    X(SET)              /* symbol: pop, assign, push the old value */          \
    X(SET_VOID)         /* symbol: pop, assign */                              \
    X(DEFINE)           /* symbol: pop, bind in the innermost frame */         \
    X(CLOSURE_SHARED) /* child index, closure, GC epoch (low, high) */         \
    X(CLOSURE)          /* child index */                                      \
    X(CALL)             /* argc, next: the procedure is on top */              \
    X(TAILCALL)         /* argc, next */                                       \
    X(TAILCALL_TRMC)    /* argc, next */                                       \
    X(CALL_LOCAL) /* argc, next, local slot */                                 \
    X(TAILCALL_LOCAL) /* argc, next, local slot */                             \
    X(CALL_VAR)         /* argc, next, variable; the rest is not used */       \
    X(CALL_VAR_STEADY)  /* argc, next, variable, struct callee. Becomes        \
                           CALL_VAR if that cannot be noted, or else, if the   \
                           procedure does no more than apply */                \
    X(CALL_RECORDOF)    /* %record-of?, */                                     \
    X(CALL_RECORDREF)   /* %record-ref */                                      \
    X(CALL_RECORDSET)   /* or %record-set! to its arguments, one of these. */  \
    X(TAILCALL_VAR)     /* as CALL_VAR */                                      \
    X(TAILCALL_VAR_STEADY) /* as CALL_VAR_STEADY */                            \
    X(GUARD)            /* argc, next, variable, primitive: call what the      \
                           variable holds if it is not that primitive */       \
    X(TAILGUARD)        /* argc, next, variable, primitive */                  \
    X(RECURSE)          /* argc, depth, how far to move pc */                  \
    X(PRIM)             /* argc, next, primitive */                            \
    X(APPLY)            /* argc, next */                                       \
    X(TAILAPPLY)        /* argc, next */                                       \
    X(VALUES)           /* argc */                                             \
    X(CALL_WITH_VALUES) /* next */                                             \
    X(TAILCALL_WITH_VALUES) /* next */                                         \
    X(CWV_FINISH)                                                              \
    X(RETURN)                                                                  \
    X(RETURN_LOCALS_S)                                                         \
    X(RETURN_LOCALS_L)  /* slot */                                             \
    X(RETURN_LOCALS_K)  /* value */                                            \
    X(RETURN_TRMC)                                                             \
    X(JUMP)             /* how far to move pc */                               \
    X(PUSHENV)                                                                 \
    X(BINDENV)          /* constant: names, count */                           \
    X(POPENV)                                                                  \
    X(INIT)             /* symbol */                                           \
    X(LETREC_MARK)      /* number of bindings */                               \
    X(LETREC_DONE)                                                             \
    X(RESERVE_LOCALS)   /* number of slots */                                  \
    X(TRMC_INIT)                                                               \
    X(TRMC_APPEND)                                                             \
    X(LIST)             /* number of elements */                               \
    X(SETCAR)                                                                  \
    X(SETCDR)                                                                  \
    X(TAKE_SECOND)      /* (cdr (cons a b)) */                                 \
    X(VECTORSET_LLL) /* vector slot, index slot, slot; result discarded */     \
    X(VECTORSET_LLK) /* vector slot, index slot, value; result discarded */    \
    X(VECTORSET)                                                               \
    X(RECORDREF)

// What a call of a variable notes of the procedure it calls, if that is a
// closure with a translation, stack-local parameters, and as many of them as
// the call has arguments, and the variable is the same wherever the call is
// made from. While env_steady_epoch is what it was then, there is no need to
// look at the variable.
struct callee {
    code_object *code;
    unsigned env;
    uint32_t epoch;
    // For the CALL_RECORD instructions: the record type, and the place of the
    // field in the payload of its instances.
    unsigned rtd;
    unsigned field;
} __attribute__((packed, aligned(sizeof(unsigned))));
#define CALL_VAR_SIZE (7 + sizeof(struct callee) / sizeof(unsigned))

#define FAST_UNARY_EACH(name) FAST_UNARY_FORMS(FAST_X, name)
#define FAST_BINARY_EACH(name) FAST_BINARY_FORMS(FAST_X, name)
#define FAST_TEST_EACH(name)                                                   \
    FAST_UNARY_FORMS(FAST_X, name) FAST_UNARY_FORMS(FAST_X, name##_BRANCH)
#define FAST_COMPARE_EACH(name)                                                \
    FAST_BINARY_FORMS(FAST_X, name) FAST_BINARY_FORMS(FAST_X, name##_BRANCH)
// FAST_X(name) for every instruction, in order.
#define FAST_EVERY_OP                                                          \
    FAST_OTHER_OPS(FAST_X)                                                     \
    FAST_UNARY_OPS(FAST_UNARY_EACH) FAST_PRIM_UNARY_OPS(FAST_UNARY_EACH)       \
    FAST_BINARY_OPS(FAST_BINARY_EACH) FAST_PRIM_BINARY_OPS(FAST_BINARY_EACH)   \
    FAST_TEST_OPS(FAST_TEST_EACH) FAST_PRIM_TEST_OPS(FAST_TEST_EACH)           \
    FAST_COMPARE_OPS(FAST_COMPARE_EACH)                                        \
    FAST_PRIM_COMPARE_OPS(FAST_COMPARE_EACH)

enum fast_op {
#define FAST_X(name) FAST_##name,
    FAST_EVERY_OP
#undef FAST_X
    FAST_OP_COUNT
};

// Translate verified code. Fails, leaving code->fast NULL, if a stack bound
// or a slot index in it is not right for every path through it.
bool vm_translate(code_object *code);

// A translation leaves out the guards of primitives whose names have not been
// redefined. Has one been since the translations there are were made? Then
// they have to be dropped, before any of them runs on.
bool vm_translations_are_stale(void);
void vm_drop_translations(void);

// A closure of code is being made.
static inline void vm_count_closure(code_object *code)
{
    if (__builtin_expect(code->closures < 2, 0) && ++code->closures == 2 &&
        code->fast)
        env_steady_epoch++; // see vm_is_steady
}

// An ordinary primitive: vm_apply_special_primitive has nothing to say
// about it.
bool vm_is_plain_primitive(unsigned prim_id);

// The most values a call or list of them takes the short way when it has to
// allocate for each.
#define VM_FAST_ARGS 64

// How many times code runs in vm_dispatch, or a loop in it goes round, before
// it is translated: once is too few to pay for it. VESPER_TRANSLATE_AT in the
// environment sets another number, 0 for never.
unsigned vm_translation_threshold(void);

// Count another run of code, about to begin.
static inline void vm_warm(code_object *code)
{
    if (!code->fast && code->heat != UINT_MAX &&
        ++code->heat == vm_translation_threshold()) {
        code->heat = UINT_MAX;
        vm_translate(code);
    }
}

// Run vm, whose code has a translation, for as long as its instructions are
// ones the fast loop handles. Returns with vm at the first that is not, or
// with vm->error set or a handler called if a primitive reported an error.
void vm_run_fast(vm_state *vm);

// Make room for count more values. False, with vm->error set, if there is
// none.
bool vm_reserve_stack(vm_state *vm, unsigned count);

// Signal an error in the running program: call the current handler, or make
// it the VM's result.
bool vm_signal_error(vm_state *vm, const char *msg);

// The pinned code call-with-values producers return into, once it exists.
extern code_object *cwv_finish_code;

static inline unsigned vm_unbox_fixnum_if_possible(unsigned val)
{
    if (IS_NUM(val)) {
        int64_t n = CELL_ID(val);
        if (FITS_FIXNUM(n))
            return MAKE_FIXNUM((int32_t)n);
    }
    return val;
}

// A closure cell's shape: is_bytecode_closure_object without asking the
// code registry whether its code is live, for paths that know it is (see
// vm_apply).
static inline bool vm_is_closure_cell(unsigned c)
{
    return IS_CELL(c) && CELL_TYPE(c) == BT_VMCLOSURE &&
           IS_CELL(CELL_CAR(c)) && CELL_TYPE(CELL_CAR(c)) == BT_CLOSURE;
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

// An inline variable cache entry (see "Inline Cached Lookup" in vm.c).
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

// Is the variable that e, an entry of code, is for the same wherever code runs
// from: is it top level, or does code always run in one environment? (The cell
// it is in, that is, until another binding for the name is added; see
// env_note_steady.)
static inline bool vm_is_steady(const code_object *code,
                                const struct vm_ic_entry *e)
{
    return e->outer || (code->fixed_env && code->closures == 1);
}

// The entry of the instruction whose first cache word is code->code[word],
// made if it has none; NULL if out of memory.
struct vm_ic_entry *ic_entry_for(code_object *code, unsigned word);

// Might looking symbol up in frame find a binding?
bool ic_frame_may_bind(unsigned frame, int64_t symbol);

// Every lookup but the commonest hit: a different environment, a binding
// reached through a reference, or a miss.
unsigned ic_lookup_slow(code_object *code, unsigned word, int64_t symbol,
                        unsigned env);

// The value cell a set! may assign to, or 0 if the cache cannot vouch for
// one. The cell is good until the next allocation.
unsigned ic_set_cell(code_object *code, unsigned word, int64_t symbol,
                     unsigned env);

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

#endif // VM_INTERNAL_H
