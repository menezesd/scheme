#ifndef VM_INTERNAL_H
#define VM_INTERNAL_H

/**
 * @file vm_internal.h
 * @brief What the two halves of the virtual machine share
 *
 * vm.c defines what every instruction does; vm_fast.c runs the frequent case
 * of the frequent ones.
 */

#include "bytecode.h"
#include "context.h"
#include "env.h"

// Run verified code from the state in vm for as long as its instructions are
// ones the fast loop handles. Returns with vm at the first that is not, or
// with vm->error set or a handler called if a primitive reported an error.
void vm_run_fast(vm_state *vm);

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
