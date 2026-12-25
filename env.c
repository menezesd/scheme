/**
 * @file env.c
 * @brief Environment and variable binding management
 *
 * This file implements lexical environments for variable scoping.
 *
 * ## Environment Structure
 * Environments are represented as a list of frames, where each frame is a
 * cons cell of (vars . vals):
 *
 *   env = (frame1 . (frame2 . (frame3 . nil)))
 *
 * Each frame:
 *   frame = (vars . vals)
 *   vars  = list of variable atoms (or single atom for rest parameter)
 *   vals  = list of corresponding values (parallel structure to vars)
 *
 * ## Operations
 * - lookup: Search frames from innermost to outermost
 * - defvar: Add binding to current (innermost) frame
 * - setvar: Modify existing binding (error if not found)
 * - extend_env: Create new frame for function application
 *
 * ## Rest Parameters
 * For (lambda (a b . rest) ...), the vars list is dotted:
 *   vars = (a . (b . rest-atom))
 * The rest atom receives remaining arguments as a list.
 */

#include <limits.h>
#include "env.h"
#include "bytecode.h"
#include "context.h"
#include "primitive_table.h"
#include "macros.h"
#include <string.h>

// Atom IDs are allocated from the nonnegative range.  Keep environment
// metadata in the atom-shaped binding list without colliding with any user or
// hygiene symbol.
#define IMMUTABLE_ENV_MARKER_ID INT64_MIN

// ============================================================================
// Lookup Cache
// ============================================================================
// Bumped whenever a cached binding-list acyclicity verdict could go stale:
// on every defvar (which conses a new frame head) and after every GC (which
// can recycle cell indices). See env_binding_list_acyclic.
// Starts at 1 so that a zero-initialized cache slot never looks valid.
static unsigned acyclic_epoch = 1;

static inline void bump_acyclic_epoch(void)
{
    acyclic_epoch++;
}

// See env.h. Zero-initialized; a cache entry is only ever compared against
// a stamp it was filled with, so no starting value is special.
uint64_t env_bind_stamps[ENV_BIND_BUCKETS];
bool env_bind_dynamic[ENV_BIND_BUCKETS];
uint64_t env_bind_marks[ENV_BIND_BUCKETS];
uint64_t env_gc_epoch;
uint32_t env_steady_epoch;
uint8_t env_steady_notes[ENV_BIND_BUCKETS];

// The cell of var, its value or both may be about to change.
static inline void steady_change(int64_t var, unsigned what)
{
    uint8_t *notes = &env_steady_notes[env_bind_bucket(var)];
    if (__builtin_expect(*notes & what, 0)) {
        *notes = (uint8_t)((*notes & ~what) | what << STEADY_LOST);
        env_steady_epoch++;
    }
}

// Was frame allocated after the cache last recorded a resolution of a name
// in this bucket (env_note_binding_cached)? Then no cache entry for such a
// name has an environment containing it. If no resolution has been recorded
// since the last collection, every entry for the bucket is stale already and
// any frame qualifies. Truncating the collection count can only make an old
// mark look current, which errs towards answering no.
static bool frame_unseen_by_cache(unsigned bucket, unsigned frame)
{
    uint64_t mark = env_bind_marks[bucket];
    return (uint32_t)(mark >> 32) != (uint32_t)env_gc_epoch ||
           frame >= (uint32_t)mark;
}

// A binding for var has just been added to an existing frame. Every cached
// resolution of var may now be shadowed by it, so change var's stamp.
//
// A frame that is not top level (nested: neither the outermost frame of its
// environment nor the user environment's, see env_is_toplevel) can stand
// between a use of var and a binding further out. Once one such frame has
// gained var, other activations of the same code may differ in whether
// theirs has, so from then on (env_binding_dynamic) the cache searches every
// frame it has not seen before for var. A frame no entry has seen - a let
// body's, freshly pushed and being filled in - therefore needs no new stamp:
// no entry can depend on its contents, and any that meets it later searches
// it.
static void note_binding_added(int64_t var, bool nested, unsigned frame)
{
    unsigned bucket = env_bind_bucket(var);
    steady_change(var, STEADY_CELL | STEADY_VALUE);
    if (nested) {
        if (env_bind_dynamic[bucket] && frame_unseen_by_cache(bucket, frame))
            return;
        env_bind_dynamic[bucket] = true;
    }
    env_bind_stamps[bucket]++;
}

// Called after a GC, which can recycle cell indices and so invalidate any
// cached verdict about a binding list's shape.
void env_invalidate_cache(void)
{
    bump_acyclic_epoch();
    env_gc_epoch++;
    env_steady_epoch++;
}

static unsigned deref_binding_value(unsigned val)
{
    if (IS_BINDING_REF(val))
        return car(CELL_CAR(val));
    return val;
}

static bool try_deref_binding_value(unsigned val, unsigned *out)
{
    if (IS_BINDING_REF(val)) {
        unsigned target_val_cell = CELL_CAR(val);
        if (!IS_PAIR(target_val_cell))
            return false;
        *out = car(target_val_cell);
        return true;
    }
    *out = val;
    return true;
}

// ============================================================================
// Primitive Guards (see env.h)
// ============================================================================
unsigned char *env_prim_guard_state;
size_t env_prim_guard_cap;
uint64_t env_prim_guard_epoch;
// Whether any name may be PRIM_GUARD_STABLE, so demoting them all has work.
static bool prim_guard_any_stable;

// The stable names that are aliases, each with the name whose binding it
// refers to. An alias is only as stable as that.
static struct {
    int64_t alias;
    int64_t owner;
} *prim_guard_aliases;
static size_t prim_guard_alias_len;
static size_t prim_guard_alias_cap;

// Is there an entry for var in env_prim_guard_state? Not if var is no atom's
// id, or memory is out (every guard of it then does the full check).
static bool prim_guard_tracked(int64_t var)
{
    return atom_marks_fit(&env_prim_guard_state, &env_prim_guard_cap, var);
}

// Guards of var, which is tracked, have to look from now on, and so do those
// of its aliases.
static void demote_primitive_guard(int64_t var)
{
    unsigned char was = env_prim_guard_state[var];
    env_prim_guard_state[var] = PRIM_GUARD_REBOUND;
    if (was == PRIM_GUARD_NONE || was == PRIM_GUARD_REBOUND)
        return;
    env_prim_guard_epoch++;
    if (was != PRIM_GUARD_STABLE_OWNER)
        return;
    for (size_t i = 0; i < prim_guard_alias_len; i++)
        if (prim_guard_aliases[i].owner == var)
            env_prim_guard_state[prim_guard_aliases[i].alias] =
                PRIM_GUARD_REBOUND;
}

// Note that var is guarded and names, through the reference ref, another
// name's binding, so that redefining that name demotes var too. False if the
// name is not one whose redefinition would be noticed: it no longer leads to
// that binding from env, or has been demoted.
static bool note_primitive_guard_alias(int64_t var, unsigned ref, unsigned env)
{
    unsigned target = CELL_CDR(ref);
    if (!IS_ATOM(target))
        return false;
    int64_t owner = CELL_ID(target);
    unsigned cell = env_find_binding_cell(owner, env);
    if (!prim_guard_tracked(owner) ||
        env_prim_guard_state[owner] == PRIM_GUARD_REBOUND ||
        cell != CELL_CAR(ref) || !IS_PAIR(cell) || !IS_BUILTIN(car(cell)))
        return false;
    if (env_prim_guard_state[var] == PRIM_GUARD_NONE) {
        if (prim_guard_alias_len == prim_guard_alias_cap) {
            size_t cap = prim_guard_alias_cap ? prim_guard_alias_cap * 2 : 64;
            void *grown =
                realloc(prim_guard_aliases, cap * sizeof(*prim_guard_aliases));
            if (!grown)
                return false;
            prim_guard_aliases = grown;
            prim_guard_alias_cap = cap;
        }
        prim_guard_aliases[prim_guard_alias_len].alias = var;
        prim_guard_aliases[prim_guard_alias_len].owner = owner;
        prim_guard_alias_len++;
    }
    env_prim_guard_state[owner] = PRIM_GUARD_STABLE_OWNER;
    return true;
}

void env_note_primitive_guard(int64_t var, unsigned env)
{
    // The state covers every guard compiled for the name, so it has to be
    // right for the binding of each.
    if (!prim_guard_tracked(var) ||
        env_prim_guard_state[var] == PRIM_GUARD_REBOUND)
        return;
    unsigned cell = env_find_binding_cell(var, env);
    if (IS_PAIR(cell) && (!IS_BINDING_REF(car(cell)) ||
                          note_primitive_guard_alias(var, car(cell), env))) {
        if (env_prim_guard_state[var] == PRIM_GUARD_NONE)
            env_prim_guard_state[var] = PRIM_GUARD_STABLE;
        prim_guard_any_stable = true;
    } else {
        demote_primitive_guard(var);
    }
}

void env_note_primitive_define(int64_t var)
{
    if (prim_guard_tracked(var))
        demote_primitive_guard(var);
}

// var's binding, or which binding var names, is changing. A name no guard
// has been compiled for needs nothing: a guard compiled later sees the
// binding as it is then.
static inline void note_primitive_rebinding(int64_t var)
{
    if (env_primitive_guard_stable(var))
        demote_primitive_guard(var);
}

// Which atom ids env_note_user_toplevel_alias has marked, one byte each.
static unsigned char *user_alias_marks;
static size_t user_alias_cap;

void env_note_user_toplevel_alias(int64_t alias_id)
{
    if (atom_marks_fit(&user_alias_marks, &user_alias_cap, alias_id))
        user_alias_marks[alias_id] = 1;
}

static bool is_user_toplevel_alias(unsigned var)
{
    return IS_ATOM(var) && CELL_ID(var) >= 0 &&
           (uint64_t)CELL_ID(var) < user_alias_cap &&
           user_alias_marks[CELL_ID(var)];
}

// The user frame has just gained a binding of vid, whose value cell is
// new_cell. Move the marked aliases of the binding it now shadows onto it
// (env_note_user_toplevel_alias). Only a shadowing define of a name some
// user macro refers to finds any; the walk of the frame is paid only once
// such a macro exists and the name is bound further out. The reference is
// changed in place: no allocation, and every reader derefs it afresh (the
// VM's inline cache holds the alias's own cell, not the target).
static void retarget_user_toplevel_aliases(unsigned frame, int64_t vid,
                                           unsigned new_cell)
{
    if (!user_alias_marks || !IS_PAIR(ctx.user_environment))
        return;
    unsigned shadowed = env_find_binding_cell(vid, cdr(ctx.user_environment));
    if (!shadowed)
        return;
    unsigned vars = car(frame);
    unsigned vals = cdr(frame);
    for (; IS_PAIR(vars) && IS_PAIR(vals); vars = cdr(vars), vals = cdr(vals)) {
        unsigned ref = car(vals);
        if (!is_user_toplevel_alias(car(vars)) || !IS_BINDING_REF(ref) ||
            CELL_CAR(ref) != shadowed || !IS_ATOM(CELL_CDR(ref)) ||
            CELL_ID(CELL_CDR(ref)) != vid)
            continue;
        CELL_CAR(ref) = new_cell;
        write_barrier(ref, new_cell);
    }
}

// A cell holding a primitive is being assigned through an alias. Which name
// owns the cell is not known here, and an alias's target name need not be
// it (imports flatten chains of references), so demote every name. Rare:
// it takes set! of a renamed import or of a macro's renamed reference to a
// variable that holds a primitive.
static void note_primitive_alias_assignment(void)
{
    if (!prim_guard_any_stable)
        return;
    for (size_t i = 0; i < env_prim_guard_cap; i++)
        if (env_primitive_guard_stable((int64_t)i))
            demote_primitive_guard((int64_t)i);
    prim_guard_any_stable = false;
}

static unsigned set_binding_value(unsigned val_cell, unsigned aval)
{
    if (!IS_PAIR(val_cell))
        return TOK_ERROR;
    unsigned old = car(val_cell);
    if (IS_BINDING_REF(old)) {
        unsigned target_val_cell = CELL_CAR(old);
        if (!IS_PAIR(target_val_cell))
            return TOK_ERROR;
        unsigned target_old = car(target_val_cell);
        if (IS_BUILTIN(target_old))
            note_primitive_alias_assignment();
        // The reference may name another reference to the cell (an import
        // follows them to the end) rather than the variable whose cell it is,
        // so go by the value: only compiled closures are remembered.
        if (IS_CELL(target_old) && CELL_TYPE(target_old) == BT_VMCLOSURE)
            env_steady_epoch++;
        cell_set_car(target_val_cell, aval);
        return deref_binding_value(target_old);
    }
    cell_set_car(val_cell, aval);
    return old;
}

unsigned make_binding_ref_cell(unsigned target_var, unsigned target_val_cell)
{
    GC_GUARD;
    gc_protect(&target_var);
    gc_protect(&target_val_cell);
    unsigned ref = alloc();
    CELL_TYPE(ref) = BT_BINDING_REF;
    CELL_CAR(ref) = target_val_cell;
    CELL_CDR(ref) = target_var;
    return ref;
}

static bool env_frame(unsigned env, unsigned *frame_out, unsigned *next_out)
{
    if (!IS_PAIR(env))
        return false;
    unsigned frame = car(env);
    if (!IS_PAIR(frame))
        return false;
    *frame_out = frame;
    *next_out = cdr(env);
    return true;
}

bool environment_is_immutable(unsigned env)
{
    unsigned frame = 0;
    unsigned next = 0;
    if (!env_frame(env, &frame, &next))
        return false;
    return env_frame_is_immutable(frame);
}

bool env_frame_is_immutable(unsigned frame)
{
    if (!IS_PAIR(frame))
        return false;
    unsigned vars = car(frame);
    // The marker, when present, is always the FIRST entry:
    // mark_immutable_environment conses it onto the front of the binding
    // list, and defvar inserts private macro bindings after that marker.
    // Nothing can ever be prepended in front of it. Searching
    // the whole list (plus a cycle pre-walk) cost O(frame) on every define
    // and on every successful set!, against a global frame of ~950 bindings.
    // Reading position 0 is equivalent, and needs no cycle check because it
    // dereferences a single cons.
    if (IS_PAIR(vars))
        vars = car(vars);
    return IS_ATOM(vars) && CELL_ID(vars) == IMMUTABLE_ENV_MARKER_ID;
}

void mark_immutable_environment(unsigned env)
{
    GC_GUARD;
    unsigned frame = 0;
    unsigned next = 0;
    unsigned vars = 0;
    unsigned vals = 0;
    unsigned marker = 0;
    unsigned marker_value = ctx.atom_false;
    unsigned new_vars = 0;
    unsigned new_vals = 0;
    if (environment_is_immutable(env) || !env_frame(env, &frame, &next))
        return;
    gc_protect(&env);
    gc_protect(&frame);
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&marker);
    gc_protect(&marker_value);
    gc_protect(&new_vars);
    gc_protect(&new_vals);
    vars = car(frame);
    vals = cdr(frame);
    marker = alloc();
    CELL_TYPE(marker) = BT_ATOM;
    CELL_ID(marker) = IMMUTABLE_ENV_MARKER_ID;
    new_vars = alloc_cons(marker, vars);
    new_vals = alloc_cons(marker_value, vals);
    cell_set_car(frame, new_vars);
    cell_set_cdr(frame, new_vals);
    // The VM's set! caches (vm.c, ic_set) check immutability only when they
    // resolve a binding, so retire every entry: one resolved before the mark
    // would otherwise keep assigning the frame's bindings. Like a collection,
    // this changes every binding stamp.
    env_gc_epoch++;
}

unsigned exception_state_env(unsigned fallback)
{
    return ctx.global_environment ? ctx.global_environment : fallback;
}

unsigned interaction_environment(unsigned fallback)
{
    return ctx.user_environment ? ctx.user_environment
                                : exception_state_env(fallback);
}

unsigned env_toplevel(unsigned env)
{
    unsigned e = env;
    for (unsigned hops = 0; IS_PAIR(e) && hops < 1000000; hops++) {
        if (env_is_toplevel(e))
            return e;
        e = cdr(e);
    }
    return env;
}

bool env_chain_acyclic(unsigned env)
{
    // Every lookup asks. A chain that comes to an end has no cycle, and
    // nearly all of them do soon.
    unsigned rest = env;
    for (unsigned hops = 0; IS_PAIR(rest) && hops < 4096; hops++)
        rest = CELL_CDR(rest);
    if (!IS_PAIR(rest))
        return true;

    unsigned slow = env;
    unsigned fast = env;
    while (fast) {
        unsigned frame = 0;
        unsigned next = 0;
        if (!env_frame(fast, &frame, &next))
            return true;
        fast = next;
        if (!fast)
            return true;
        if (!env_frame(fast, &frame, &next))
            return true;
        fast = next;
        if (!env_frame(slow, &frame, &next))
            return true;
        slow = next;
        if (fast == slow)
            return false;
    }
    return true;
}

// This runs on EVERY variable lookup, on every frame walked, before a single
// symbol is compared - and the global frame holds ~950 bindings after the
// stdlib loads. Uncached, the Floyd walk dominated the whole interpreter:
// stubbing it out entirely made a fib(25) + 1M-iteration-loop benchmark go
// from 4.77s to 0.30s (~16x).
//
// The verdict is memoized per binding-list head cell. Correctness rests on
// three properties:
//   - Within one epoch a cell index identifies exactly one cell. An index can
//     only be recycled by a GC, and every GC calls env_invalidate_cache(),
//     which bumps the epoch below.
//   - defvar conses a fresh head rather than mutating, and also bumps the
//     epoch, so a frame gaining a binding never reuses a stale verdict.
//   - The only in-place spine mutation is bind_params appending freshly
//     allocated cells (env.c:571,590). Appending fresh cells cannot introduce
//     a cycle, so a cached "acyclic" stays true; and nothing ever removes one,
//     so a cached "cyclic" stays false.
// A frame corrupted into a cycle by direct cell_set_cdr is therefore still
// rejected, provided it was not already probed in the same epoch - which is
// what the environment_frame_binding_cycle_is_rejected robustness test does.
#define ACYCLIC_CACHE_SIZE 64

typedef struct {
    unsigned head;
    unsigned epoch;
    bool acyclic;
} acyclic_cache_entry;

static acyclic_cache_entry acyclic_cache[ACYCLIC_CACHE_SIZE];

bool env_binding_list_acyclic(unsigned vars)
{
    // A non-pair (empty frame, or a rest-parameter atom) is trivially acyclic
    // and is the cheapest case, so it never reaches the cache.
    if (!IS_PAIR(vars))
        return true;

    acyclic_cache_entry *slot = &acyclic_cache[vars % ACYCLIC_CACHE_SIZE];
    if (slot->epoch == acyclic_epoch && slot->head == vars)
        return slot->acyclic;

    bool result = !pair_chain_is_circular(vars);
    slot->head = vars;
    slot->epoch = acyclic_epoch;
    slot->acyclic = result;
    return result;
}

// ============================================================================
// Frame index
// ============================================================================
//
// Finding a name in a frame walks two parallel lists. That is fine for a call
// frame holding three bindings and not fine for the frame a program
// accumulates its definitions in, which after the stdlib holds around 950 -
// and defvar prepends, so the earlier something was defined the deeper it
// sits. Measured before this existed: a 2M-iteration loop calling a global
// took 17.0s when that global was defined early in stdlib.scm and 3.1s when
// defined late, against 0.17s for the same loop touching only primitives.
//
// So a large frame gets a side index from atom id to value cell, built on
// demand the first time a lookup has to scan one. Atom ids are stable but not
// dense - they run to about 960000 while a loaded stdlib interns only ~1400
// symbols - so this is a small open-addressed table sized from the frame,
// not an array indexed by id directly.
//
// Several frames are indexed at once because at least two large ones are live
// during a load and alternate; with a single slot they evict each other on
// every lookup, which measured 4x slower than no index at all.
//
// The tables hold cell indices, so the collectors forward them
// (env_index_gc_update). A frame that becomes garbage while still indexed
// keeps its bindings alive until its slot is reused - bounded by a few
// frames, and normally these are the live environments anyway.

#define ENV_INDEX_MIN_BINDINGS 64

static bool env_frame_is_large(unsigned vars);
static bool env_frame_is_user(unsigned frame);
static bool env_find_in_frame(int64_t var, unsigned vars, unsigned vals,
                              unsigned *val_cell_out, unsigned *value_out);
// The system, user and integrated-primitives frames, which are pinned
// (env_index_pinned), plus three in rotation for an (environment ...) copy
// or a large frame of the program's own. Every frame lookup scans the slots,
// so more of them costs the interpreter: 8 made it 1-2% slower.
#define ENV_INDEX_FRAMES 6

typedef struct {
    unsigned frame; // frame this table describes; 0 when unused
    unsigned mask;  // capacity - 1; capacity is a power of two
    unsigned used;
    int64_t *keys;    // atom id, or ENV_INDEX_EMPTY
    unsigned *cells;  // value cell for that binding
} env_frame_index;

#define ENV_INDEX_EMPTY ((int64_t)-1)

static env_frame_index env_indexes[ENV_INDEX_FRAMES];
static unsigned env_index_next; // round-robin eviction
// One bit per indexed frame, hashed: most lookups are in small frames that
// are never indexed, and this answers them without scanning the slots.
static uint64_t env_index_filter;

static inline uint64_t env_index_filter_bit(unsigned frame)
{
    return 1ull << (((uint64_t)frame * 0x9E3779B97F4A7C15ull) >> 58);
}

static void env_index_refilter(void)
{
    uint64_t filter = 0;
    for (unsigned i = 0; i < ENV_INDEX_FRAMES; i++)
        if (env_indexes[i].frame)
            filter |= env_index_filter_bit(env_indexes[i].frame);
    env_index_filter = filter;
}

static unsigned env_index_hash(int64_t id, unsigned mask)
{
    // Atom ids are scattered rather than sequential, so mix before masking.
    uint64_t h = (uint64_t)id * 0x9E3779B97F4A7C15ull;
    return (unsigned)(h >> 32) & mask;
}

static void env_index_release(env_frame_index *ix)
{
    free(ix->keys);
    free(ix->cells);
    ix->keys = NULL;
    ix->cells = NULL;
    ix->frame = 0;
    ix->mask = 0;
    ix->used = 0;
    env_index_refilter();
}

// Insert, keeping the first binding seen for a name: that is the one
// env_find_in_frame's scan would have stopped at.
static void env_index_insert(env_frame_index *ix, int64_t id, unsigned cell,
                             bool overwrite)
{
    unsigned i = env_index_hash(id, ix->mask);
    for (;;) {
        if (ix->keys[i] == ENV_INDEX_EMPTY) {
            ix->keys[i] = id;
            ix->cells[i] = cell;
            ix->used++;
            return;
        }
        if (ix->keys[i] == id) {
            if (overwrite)
                ix->cells[i] = cell;
            return;
        }
        i = (i + 1) & ix->mask;
    }
}

static unsigned env_index_probe(const env_frame_index *ix, int64_t id)
{
    unsigned i = env_index_hash(id, ix->mask);
    for (;;) {
        if (ix->keys[i] == ENV_INDEX_EMPTY)
            return 0;
        if (ix->keys[i] == id)
            return ix->cells[i];
        i = (i + 1) & ix->mask;
    }
}

static env_frame_index *env_index_for(unsigned frame)
{
    if (!frame || !(env_index_filter & env_index_filter_bit(frame)))
        return NULL;
    for (unsigned i = 0; i < ENV_INDEX_FRAMES; i++) {
        if (env_indexes[i].frame == frame)
            return &env_indexes[i];
    }
    return NULL;
}

// The top-level frames every program goes through - the system frame, the
// user frame and the integrated primitives' (env.h) - keep their tables:
// rotating them out with a program's own large frames made every call that
// crossed both rebuild a table of some 1500 bindings.
static bool env_index_pinned(unsigned frame)
{
    if (!frame)
        return false;
    unsigned roots[] = {ctx.global_environment, ctx.user_environment,
                        ctx.integrated_environment};
    for (unsigned i = 0; i < sizeof(roots) / sizeof(*roots); i++)
        if (IS_PAIR(roots[i]) && car(roots[i]) == frame)
            return true;
    return false;
}

// Build a table for `frame`, taking over the next unpinned slot in rotation.
static env_frame_index *env_index_build(unsigned frame)
{
    if (!IS_PAIR(frame))
        return NULL;
    unsigned vars = car(frame);
    unsigned vals = cdr(frame);
    if (!env_binding_list_acyclic(vars))
        return NULL;

    unsigned count = 0;
    for (unsigned v = vars; IS_PAIR(v); v = cdr(v))
        count++;
    unsigned cap = 16;
    while (cap < count * 2) {
        if (cap > (1u << 24))
            return NULL;
        cap *= 2;
    }

    env_frame_index *ix = NULL;
    for (unsigned tries = 0; tries < ENV_INDEX_FRAMES && !ix; tries++) {
        env_frame_index *slot = &env_indexes[env_index_next];
        env_index_next = (env_index_next + 1) % ENV_INDEX_FRAMES;
        if (!env_index_pinned(slot->frame))
            ix = slot;
    }
    if (!ix)
        return NULL;
    env_index_release(ix);

    ix->keys = malloc(cap * sizeof(int64_t));
    ix->cells = malloc(cap * sizeof(unsigned));
    if (!ix->keys || !ix->cells) {
        env_index_release(ix);
        return NULL;
    }
    for (unsigned i = 0; i < cap; i++)
        ix->keys[i] = ENV_INDEX_EMPTY;
    ix->mask = cap - 1;
    ix->used = 0;

    while (IS_PAIR(vars) && IS_PAIR(vals)) {
        unsigned atom = car(vars);
        if (!IS_ATOM(atom)) {
            env_index_release(ix);
            return NULL;
        }
        env_index_insert(ix, CELL_ID(atom), vals, false);
        vars = cdr(vars);
        vals = cdr(vals);
    }
    if (IS_ATOM(vars) && IS_PAIR(vals)) // dotted rest binding
        env_index_insert(ix, CELL_ID(vars), vals, false);

    ix->frame = frame;
    env_index_filter |= env_index_filter_bit(frame);
    return ix;
}

// Keep the index in step when a new binding is added to an indexed frame.
static void env_index_note_define(unsigned frame, int64_t id, unsigned cell)
{
    env_frame_index *ix = env_index_for(frame);
    if (!ix)
        return;
    // Built at about half load, so there is room to grow before probing
    // degrades; past three quarters, drop the table and let the next lookup
    // rebuild it at the right size.
    if (ix->used + 1 > ((ix->mask + 1) / 4) * 3) {
        env_index_release(ix);
        return;
    }
    env_index_insert(ix, id, cell, true);
}

// For the VM's inline cache, which walks frames itself. True if `frame` is
// indexed - in which case *cell_out is the binding cell, or 0 for a name the
// frame does not bind, and the caller must not scan to double-check. False if
// the frame is not worth indexing and the caller should scan as usual.
bool env_frame_index_lookup(unsigned frame, int64_t var, unsigned *cell_out)
{
    env_frame_index *ix = env_index_for(frame);
    if (!ix) {
        if (!frame || !IS_PAIR(frame) ||
            !(env_frame_is_large(car(frame)) || env_frame_is_user(frame)))
            return false;
        ix = env_index_build(frame);
        if (!ix)
            return false;
    }
    *cell_out = env_index_probe(ix, var);
    return true;
}

void env_index_gc_update(unsigned (*collector)(unsigned))
{
    for (unsigned i = 0; i < ENV_INDEX_FRAMES; i++) {
        env_frame_index *ix = &env_indexes[i];
        if (!ix->frame)
            continue;
        ix->frame = collector(ix->frame);
        for (unsigned j = 0; j <= ix->mask; j++) {
            if (ix->keys[j] != ENV_INDEX_EMPTY)
                ix->cells[j] = collector(ix->cells[j]);
        }
    }
    env_index_refilter();
}

// The scan behind env_find_in_frame, which gives up once it has passed
// `limit` bindings without finding var: 1 found, 0 not found, -1 gave up.
static int env_scan_frame(int64_t var, unsigned vars, unsigned vals,
                          unsigned *val_cell_out, unsigned *value_out,
                          unsigned limit)
{
    if (!env_binding_list_acyclic(vars))
        return 0;
    for (unsigned n = 0; vars; n++) {
        if (IS_ATOM(vars)) {
            if (!IS_PAIR(vals))
                return 0;
            if (CELL_ID(vars) == var) {
                if (val_cell_out)
                    *val_cell_out = vals;
                if (value_out &&
                    !try_deref_binding_value(car(vals), value_out))
                    return 0;
                return 1;
            }
            break;
        }

        if (n == limit)
            return -1;
        if (!IS_PAIR(vars) || !IS_PAIR(vals))
            return 0;

        unsigned atom = car(vars);
        if (!IS_ATOM(atom))
            return 0;
        if (CELL_ID(atom) == var) {
            if (val_cell_out)
                *val_cell_out = vals;
            if (value_out && !try_deref_binding_value(car(vals), value_out))
                return 0;
            return 1;
        }

        vars = cdr(vars);
        vals = cdr(vals);
    }

    return 0;
}

static bool env_find_in_frame(int64_t var, unsigned vars, unsigned vals,
                              unsigned *val_cell_out, unsigned *value_out)
{
    return env_scan_frame(var, vars, vals, val_cell_out, value_out,
                          UINT_MAX) == 1;
}

// Is this frame big enough to be worth indexing? Capped so the question costs
// the same whether the answer is no or very much yes.
static bool env_frame_is_large(unsigned vars)
{
    unsigned n = 0;
    for (unsigned v = vars; IS_PAIR(v) && n < ENV_INDEX_MIN_BINDINGS;
         v = cdr(v))
        n++;
    return n >= ENV_INDEX_MIN_BINDINGS;
}

// The user environment's frame is indexed whatever its size: every lookup of
// a stdlib name from user code crosses it on the way to the system frame, and
// the interpreter, which has no lookup cache, would otherwise walk it each
// time.
static bool env_frame_is_user(unsigned frame)
{
    return frame && ctx.user_environment &&
           frame == car(ctx.user_environment);
}

// Frame lookup that consults the index, building one the first time a frame
// turns out to be large - at the point where the linear scan would have been
// paid for anyway. The scan itself finds out: one that gets past
// ENV_INDEX_MIN_BINDINGS bindings without finding the name hands over to the
// index, so a small frame - every compile-time and call frame - is walked
// once rather than counted and then walked.
static bool env_find_in_frame_indexed(unsigned frame, int64_t var,
                                      unsigned vars, unsigned vals,
                                      unsigned *val_cell_out,
                                      unsigned *value_out)
{
    env_frame_index *ix = env_index_for(frame);
    if (!ix && env_frame_is_user(frame))
        ix = env_index_build(frame);
    if (!ix) {
        if (!frame)
            return env_find_in_frame(var, vars, vals, val_cell_out,
                                     value_out);
        int found = env_scan_frame(var, vars, vals, val_cell_out, value_out,
                                   ENV_INDEX_MIN_BINDINGS);
        if (found >= 0)
            return found == 1;
        ix = env_index_build(frame);
        if (!ix)
            return env_find_in_frame(var, vars, vals, val_cell_out,
                                     value_out);
    }

    // The table describes the whole frame, so a miss here is a real miss
    // and there is nothing to gain from walking the list to confirm it.
    unsigned cell = env_index_probe(ix, var);
    if (!cell || !IS_PAIR(cell))
        return false;
    if (val_cell_out)
        *val_cell_out = cell;
    if (value_out && !try_deref_binding_value(car(cell), value_out))
        return false;
    return true;
}

unsigned empty_environment(void)
{
    GC_GUARD;
    unsigned frame = alloc_cons(0, 0);
    gc_protect(&frame);
    unsigned env = alloc_cons(frame, 0);
    return env;
}

// Re-exporting a binding under its own existing name can resolve back to
// the very cell being defined. Installing that reference would make the
// cell refer to itself instead of preserving the original value.
static void update_definition_cell(unsigned cell, unsigned value)
{
    if (!IS_BINDING_REF(value) || CELL_CAR(value) != cell)
        cell_set_car(cell, value);
}

// defvar. guards_noted means the caller knows the definition cannot change
// what a primitive guard sees, or has already seen to it (env.h): an
// environment still being built, with no code compiled against it, or
// defvar_compiled.
static unsigned define_variable(unsigned var, unsigned aval, unsigned env,
                                bool guards_noted)
{
    // What the standard library has yet to compile is to mean what it did
    // when it was loaded.
    if (!compile_postponing && ctx.global_environment && IS_PAIR(env) &&
        car(env) == car(ctx.global_environment) && !atom_is_uninterned(var)) {
        GC_GUARD;
        gc_protect(&var);
        gc_protect(&aval);
        gc_protect(&env);
        compile_all_postponed();
    }
    if (!IS_ATOM(var)) {
        show_error("define: invalid variable");
        return TOK_ERROR;
    }
    unsigned frame = 0;
    unsigned next = 0;
    if (!env_frame(env, &frame, &next)) {
        (void)next;
        show_error("define: invalid environment");
        return TOK_ERROR;
    }
    bool immutable = environment_is_immutable(env);
    if (immutable && !atom_is_uninterned(var)) {
        show_error("define: environment is immutable");
        return TOK_ERROR;
    }
    if (!guards_noted)
        note_primitive_rebinding(CELL_ID(var));
    steady_change(CELL_ID(var), STEADY_VALUE);
    // The user environment's frame holds top-level definitions, like the
    // outermost frame, although it is not outermost (see env_is_toplevel).
    bool nested = !env_is_toplevel(env);

    // Invalidate lookup cache - new binding may shadow outer variables
    bump_acyclic_epoch();
    if (nested)
        note_binder(var);
    else
        note_toplevel_binder(var);

    int64_t vid = CELL_ID(var);
    unsigned vals = cdr(frame);
    unsigned vars = car(frame);

    // A frame with an index already describes every binding in it, so an
    // existing name is found directly and a new one needs no walk of the
    // list to prove it absent. Otherwise defining each of the ~1000 globals
    // in turn walked the whole frame twice (cycle check, then the scan).
    env_frame_index *ix = env_index_for(frame);
    if (ix) {
        unsigned cell = env_index_probe(ix, vid);
        if (cell && IS_PAIR(cell)) {
            update_definition_cell(cell, aval);
            return var;
        }
        vars = 0;
    } else if (!env_binding_list_acyclic(vars)) {
        show_error("define: invalid environment frame");
        return TOK_ERROR;
    }

    for (; vars;) {
        if (IS_ATOM(vars)) {
            if (!IS_PAIR(vals)) {
                show_error("define: invalid environment frame");
                return TOK_ERROR;
            }
            if (CELL_ID(vars) == vid) {
                update_definition_cell(vals, aval);
                return var; // same cell, so the index still points at it
            } else {
                break;
            }
        }

        if (!IS_PAIR(vars) || !IS_PAIR(vals) || !IS_ATOM(car(vars))) {
            show_error("define: invalid environment frame");
            return TOK_ERROR;
        }
        if (CELL_ID(car(vars)) == vid) {
            update_definition_cell(vals, aval);
            return var; // same cell, so the index still points at it
        }
        vars = cdr(vars);
        vals = cdr(vals);
    }

    vars = car(frame);
    vals = cdr(frame);
    // Expanding a macro may install fresh private identifiers even in an
    // immutable import environment. Its public bindings remain immutable,
    // and the marker must stay first for environment_is_immutable.
    if (immutable) {
        vars = cdr(vars);
        vals = cdr(vals);
    }
    // Protect all variables used across allocations
    unsigned new_vars, new_vals;
    {
        GC_GUARD;
        gc_protect(&frame);
        gc_protect(&var);
        gc_protect(&vars);
        gc_protect(&aval);
        gc_protect(&vals);
        new_vars = alloc_cons(var, vars);
        gc_protect(&new_vars);
        new_vals = alloc_cons(aval, vals);
    }
    if (immutable) {
        cell_set_cdr(car(frame), new_vars);
        cell_set_cdr(cdr(frame), new_vals);
    } else {
        cell_set_car(frame, new_vars);
        cell_set_cdr(frame, new_vals);
    }
    // A new binding in the indexed frame has to reach the index, or the next
    // lookup would report it missing - the index is treated as complete for
    // the frame it describes.
    env_index_note_define(frame, vid, new_vals);
    note_binding_added(vid, nested, frame);
    if (user_alias_marks && env_frame_is_user(frame))
        retarget_user_toplevel_aliases(frame, vid, new_vals);
    return var;
}

unsigned defvar(unsigned var, unsigned aval, unsigned env)
{
    return define_variable(var, aval, env, false);
}

// The search is over a few bindings, and cannot meet a cycle that way.
#define ENV_DEFINE_LOCAL_SCAN 8

bool env_define_local(int64_t var, unsigned aval, unsigned env)
{
    if (!IS_PAIR(env) || !IS_PAIR(car(env)) || env_is_toplevel(env))
        return false;
    unsigned frame = car(env);
    unsigned vars = CELL_CAR(frame);
    unsigned vals = CELL_CDR(frame);
    unsigned scanned = 0;
    for (unsigned v = vars, w = vals; v; v = CELL_CDR(v), w = CELL_CDR(w)) {
        if (scanned++ == ENV_DEFINE_LOCAL_SCAN || !IS_PAIR(v) || !IS_PAIR(w) ||
            !IS_ATOM(CELL_CAR(v)) || CELL_ID(CELL_CAR(v)) == var ||
            CELL_ID(CELL_CAR(v)) == IMMUTABLE_ENV_MARKER_ID)
            return false;
    }
    if (env_index_for(frame))
        return false;

    // The epoch of env_binding_list_acyclic can stay as it is: it has no
    // verdict yet about a cell just allocated.
    unsigned atom = ctx.nursery_ptr++;
    CELL_TYPE(atom) = BT_ATOM;
    CELL_ID(atom) = var;
    note_binder(atom);
    cell_set_car(frame, alloc_cons(atom, vars));
    cell_set_cdr(frame, alloc_cons(aval, vals));
    note_binding_added(var, true, frame);
    return true;
}

bool env_initialize(int64_t var, unsigned aval, unsigned env)
{
    if (!IS_PAIR(env) || !IS_PAIR(car(env)))
        return false;
    unsigned vars = CELL_CAR(car(env));
    unsigned vals = CELL_CDR(car(env));
    for (; IS_PAIR(vars) && IS_PAIR(vals);
         vars = CELL_CDR(vars), vals = CELL_CDR(vals)) {
        if (!IS_ATOM(CELL_CAR(vars)) || CELL_ID(CELL_CAR(vars)) != var)
            continue;
        // Nothing can have been noted yet about a value there was none of.
        if (CELL_CAR(vals) != CELL_UNASSIGNED)
            return false;
        cell_set_car(vals, aval);
        return true;
    }
    return false;
}

unsigned defvar_compiled(unsigned var, unsigned aval, unsigned env)
{
    return define_variable(var, aval, env, true);
}

unsigned defvar_alias(unsigned var, unsigned target_var, unsigned target_val_cell,
                      unsigned env)
{
    GC_GUARD;
    gc_protect(&var);
    gc_protect(&target_var);
    gc_protect(&target_val_cell);
    gc_protect(&env);
    // A macro imported from a library may itself reference a private
    // alias. Lookups follow one reference, so reuse the resolved alias.
    if (IS_PAIR(target_val_cell) && IS_BINDING_REF(car(target_val_cell)))
        return defvar(var, car(target_val_cell), env);
    unsigned ref = make_binding_ref_cell(target_var, target_val_cell);
    return defvar(var, ref, env);
}

// Set *env to the first of its frames that may bind var, false if it is
// circular. Most of the names a program looks up from inside procedures are
// of keywords and global procedures, and have never been bound in any frame
// but the outer ones.
static bool find_first_frame(int64_t var, unsigned *env)
{
    unsigned e = *env;
    if (!(atom_flags_of(var) & ATOM_LOCAL_FLAG))
        for (unsigned hops = 0; hops < 4096 && IS_PAIR(e) &&
                                IS_PAIR(CELL_CAR(e)) && !env_is_toplevel(e);
             hops++)
            e = CELL_CDR(e);
    *env = e;
    return env_chain_acyclic(e);
}

// Immutability belongs to the frame owning the binding. A binding reference
// may forward into a mutable frame, so it is deliberately not proven stable.
bool env_binding_is_immutable(int64_t var, unsigned env)
{
    if (!find_first_frame(var, &env))
        return false;
    while (env) {
        unsigned frame = 0, next = 0, cell = 0;
        if (!env_frame(env, &frame, &next))
            return false;
        if (env_find_in_frame_indexed(frame, var, car(frame), cdr(frame), &cell, NULL))
            return environment_is_immutable(env) && !IS_BINDING_REF(car(cell));
        env = next;
    }
    return false;
}

unsigned env_find_binding_cell(int64_t var, unsigned env)
{
    if (!find_first_frame(var, &env))
        return 0;
    while (env) {
        unsigned frame = 0;
        unsigned next = 0;
        if (!env_frame(env, &frame, &next))
            return 0;
        unsigned vars = car(frame);
        unsigned vals = cdr(frame);
        unsigned val_cell = 0;
        if (env_find_in_frame_indexed(frame, var, vars, vals, &val_cell, NULL))
            return val_cell;
        env = next;
    }

    return 0;
}

static void show_variable_error(const char *what, int64_t var)
{
    // A macro's renamed reference is an alias gensym: name the identifier
    // it stands for, not ##gensym##N.
    var = macros_identifier_origin(var);
    const char *name = atom_name(var);
    if (name)
        show_error("%s: %s", what, name);
    else
        show_error("%s: <invalid id %ld>", what, (long)var);
}

unsigned env_assign_binding_cell(int64_t var, unsigned val_cell,
                                 unsigned aval)
{
    // Only a cell holding a primitive can be one a stable guard depends on:
    // whatever replaced the primitive before demoted the name already. So
    // assigning a let or letrec variable, or a named let's loop, leaves
    // guards alone.
    if (IS_PAIR(val_cell) && IS_BUILTIN(car(val_cell)))
        note_primitive_rebinding(var);
    steady_change(var, STEADY_VALUE);
    return set_binding_value(val_cell, aval);
}

static void show_variable_error(const char *what, int64_t var);

unsigned setvar(int64_t var, unsigned aval, unsigned env)
{
    if (!find_first_frame(var, &env))
        return TOK_ERROR;
    while (env) {
        unsigned frame = 0;
        unsigned next = 0;
        if (!env_frame(env, &frame, &next))
            break;
        unsigned vars = car(frame);
        unsigned vals = cdr(frame);
        unsigned val_cell = 0;
        if (env_find_in_frame_indexed(frame, var, vars, vals, &val_cell,
                                      NULL)) {
            if (environment_is_immutable(env)) {
                show_error("set!: environment is immutable");
                return TOK_ERROR;
            }
            return env_assign_binding_cell(var, val_cell, aval);
        }
        env = next;
    }

    // MIT's wording, as for a reference: "Unbound variable: x".
    show_variable_error("Unbound variable", var);
    return TOK_ERROR;
}

// ============================================================================
// Integrated Primitives (see env.h)
// ============================================================================
// One byte per atom id, set for an integrated name; NULL before
// env_integrate_primitives (and in the C test harnesses).
static unsigned char *integrated_marks;
static size_t integrated_cap;

static inline bool name_integrated(int64_t var)
{
    return integrated_marks && (uint64_t)var < integrated_cap &&
           integrated_marks[var];
}

static unsigned integrated_value(int64_t var)
{
    unsigned frame = car(ctx.integrated_environment);
    unsigned value = TOK_ERROR;
    if (!env_find_in_frame_indexed(frame, var, car(frame), cdr(frame), NULL,
                                   &value))
        return TOK_ERROR;
    return value;
}

// The integrated primitive a system binding cell denotes, if cell holds an
// alias of an integrated name's own system binding, or TOK_ERROR. The
// compiler expands a stdlib macro's free identifiers into such aliases,
// bound in the system frame where the macro is defined (compile.c
// emit_syntax_gensym_aliases): unless's not, case's memv. Stdlib code that
// uses the macro denotes the primitive through the alias as it would by
// name. Allocates nothing.
static unsigned integrated_alias_value(unsigned cell)
{
    unsigned ref = car(cell);
    if (!IS_BINDING_REF(ref) || !IS_ATOM(CELL_CDR(ref)))
        return TOK_ERROR;
    int64_t target = CELL_ID(CELL_CDR(ref));
    unsigned frame = 0, next = 0, target_cell = 0;
    if (!name_integrated(target) ||
        !env_frame(ctx.global_environment, &frame, &next) ||
        !env_find_in_frame_indexed(frame, target, car(frame), cdr(frame),
                                   &target_cell, NULL) ||
        target_cell != CELL_CAR(ref))
        return TOK_ERROR;
    return integrated_value(target);
}

bool env_reference_integrated(int64_t var, unsigned env)
{
    if (!integrated_marks)
        return false;
    // Only an integrated name, or a macro alias of one, can be integrated:
    // anything else need not walk the chain.
    bool named = name_integrated(var);
    if (!named && !name_integrated(macros_identifier_origin(var)))
        return false;
    if (!find_first_frame(var, &env))
        return false;
    while (env) {
        unsigned frame = 0, next = 0, cell = 0;
        if (!env_frame(env, &frame, &next))
            return false;
        if (env == ctx.global_environment)
            return named ||
                   (env_find_in_frame_indexed(frame, var, car(frame),
                                              cdr(frame), &cell, NULL) &&
                    integrated_alias_value(cell) != TOK_ERROR);
        if (env_find_in_frame_indexed(frame, var, car(frame), cdr(frame), NULL,
                                      NULL))
            return false;
        env = next;
    }
    return false;
}

// A conservative scan of source text for the names it may define or assign.
// It knows just enough of the lexical syntax to skip comments, strings and
// character literals; a name it marks needlessly costs only an integration.
typedef struct {
    const char *s;
    size_t n;
    unsigned char *marks;
    size_t cap;
} name_scan;

static const bool scan_delimiters[256] = {
    [' '] = true, ['\t'] = true, ['\n'] = true, ['\r'] = true, ['\f'] = true,
    ['('] = true, [')'] = true,  ['['] = true,  [']'] = true,  ['"'] = true,
    [';'] = true, ['\''] = true, ['`'] = true,  [','] = true,
};

// The characters scan_defined_names stops at.
static const bool scan_starts[256] = {
    [';'] = true, ['#'] = true, ['"'] = true, ['('] = true, ['['] = true,
};

static inline bool scan_delimiter(char c)
{
    return scan_delimiters[(unsigned char)c];
}

static bool scan_space(char c)
{
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f';
}

// Past a string literal whose opening quote is at i.
static size_t scan_skip_string(const name_scan *sc, size_t i)
{
    for (i++; i < sc->n && sc->s[i] != '"'; i++)
        if (sc->s[i] == '\\')
            i++;
    return i + 1;
}

// Past a #| ... |# comment (which nests) opening at i.
static size_t scan_skip_block_comment(const name_scan *sc, size_t i)
{
    int depth = 0;
    while (i + 1 < sc->n) {
        if (sc->s[i] == '#' && sc->s[i + 1] == '|') {
            depth++;
            i += 2;
        } else if (sc->s[i] == '|' && sc->s[i + 1] == '#') {
            i += 2;
            if (--depth == 0)
                return i;
        } else {
            i++;
        }
    }
    return sc->n;
}

// Past whitespace and comments from i.
static size_t scan_skip_atmosphere(const name_scan *sc, size_t i)
{
    while (i < sc->n) {
        if (scan_space(sc->s[i])) {
            i++;
        } else if (sc->s[i] == ';') {
            const char *eol = memchr(sc->s + i, '\n', sc->n - i);
            i = eol ? (size_t)(eol - sc->s) : sc->n;
        } else if (sc->s[i] == '#' && i + 1 < sc->n && sc->s[i + 1] == '|') {
            i = scan_skip_block_comment(sc, i);
        } else {
            break;
        }
    }
    return i;
}

// Past the token at i: a symbol, number, #-syntax or character literal.
static size_t scan_skip_token(const name_scan *sc, size_t i)
{
    if (i + 2 < sc->n && sc->s[i] == '#' && sc->s[i + 1] == '\\')
        i += 3; // #\( and #\; are characters
    while (i < sc->n && !scan_delimiter(sc->s[i]))
        i++;
    return i;
}

static void scan_mark(const name_scan *sc, size_t start, size_t end)
{
    char name[256];
    size_t len = end - start;
    if (len == 0 || len >= sizeof(name) || sc->s[start] == '#')
        return;
    memcpy(name, sc->s + start, len);
    name[len] = '\0';
    int id = intern(name);
    if (id >= 0 && (size_t)id < sc->cap)
        sc->marks[id] = 1;
}

// Past the datum at i (atmosphere already skipped), marking every symbol in
// it if mark is set.
static size_t scan_datum(const name_scan *sc, size_t i, bool mark)
{
    if (i >= sc->n)
        return i;
    char c = sc->s[i];
    if (c == '(' || c == '[') {
        for (i = scan_skip_atmosphere(sc, i + 1); i < sc->n;
             i = scan_skip_atmosphere(sc, i)) {
            if (sc->s[i] == ')' || sc->s[i] == ']')
                return i + 1;
            i = scan_datum(sc, i, mark);
        }
        return i;
    }
    if (c == ')' || c == ']')
        return i; // the caller's list ends here
    if (c == '"')
        return scan_skip_string(sc, i);
    if (c == '\'' || c == '`' || c == ',') {
        i++;
        if (c == ',' && i < sc->n && sc->s[i] == '@')
            i++;
        return scan_datum(sc, scan_skip_atmosphere(sc, i), mark);
    }
    size_t end = scan_skip_token(sc, i);
    if (mark)
        scan_mark(sc, i, end);
    // #( and #u8( open a vector; scan it like a list.
    if (end < sc->n && sc->s[end] == '(' && sc->s[i] == '#')
        return scan_datum(sc, end, mark);
    return end;
}

// At a list's opening parenthesis: mark its first element if that is a
// symbol, and return past the list.
static size_t scan_list_marking_head(const name_scan *sc, size_t i)
{
    if (i >= sc->n || (sc->s[i] != '(' && sc->s[i] != '['))
        return scan_datum(sc, i, true);
    i = scan_skip_atmosphere(sc, i + 1);
    if (i < sc->n && !scan_delimiter(sc->s[i])) {
        size_t end = scan_skip_token(sc, i);
        scan_mark(sc, i, end);
        i = end;
    }
    for (i = scan_skip_atmosphere(sc, i); i < sc->n;
         i = scan_skip_atmosphere(sc, i)) {
        if (sc->s[i] == ')' || sc->s[i] == ']')
            return i + 1;
        i = scan_datum(sc, i, false);
    }
    return i;
}

static bool scan_word_is(const name_scan *sc, size_t start, size_t end,
                         const char *word)
{
    size_t len = strlen(word);
    return end - start == len && memcmp(sc->s + start, word, len) == 0;
}

// The form whose head symbol runs from head to end: mark what it binds.
static void scan_defining_form(const name_scan *sc, size_t head, size_t end)
{
    size_t i = scan_skip_atmosphere(sc, end);
    if (scan_word_is(sc, head, end, "define") ||
        scan_word_is(sc, head, end, "set!") ||
        scan_word_is(sc, head, end, "define-integrable") ||
        scan_word_is(sc, head, end, "define-syntax") ||
        scan_word_is(sc, head, end, "define-macro")) {
        // (define ((curried a) b) ...) defines curried.
        while (i < sc->n && (sc->s[i] == '(' || sc->s[i] == '['))
            i = scan_skip_atmosphere(sc, i + 1);
        if (i < sc->n && !scan_delimiter(sc->s[i]))
            scan_mark(sc, i, scan_skip_token(sc, i));
    } else if (scan_word_is(sc, head, end, "define-values")) {
        scan_datum(sc, i, true);
    } else if (scan_word_is(sc, head, end, "fluid-let")) {
        if (i >= sc->n || sc->s[i] != '(')
            return;
        for (i = scan_skip_atmosphere(sc, i + 1);
             i < sc->n && sc->s[i] != ')'; i = scan_skip_atmosphere(sc, i))
            i = scan_list_marking_head(sc, i);
    } else if (scan_word_is(sc, head, end, "define-record-type")) {
        // (define-record-type type (constructor field ...) predicate
        //   (field accessor [modifier]) ...)
        i = scan_skip_atmosphere(sc, scan_datum(sc, i, true));
        i = scan_skip_atmosphere(sc, scan_list_marking_head(sc, i));
        i = scan_skip_atmosphere(sc, scan_datum(sc, i, true));
        while (i < sc->n && (sc->s[i] == '(' || sc->s[i] == '[')) {
            i = scan_skip_atmosphere(sc, i + 1);
            i = scan_skip_atmosphere(sc, scan_datum(sc, i, false));
            while (i < sc->n && sc->s[i] != ')' && sc->s[i] != ']')
                i = scan_skip_atmosphere(sc, scan_datum(sc, i, true));
            i = scan_skip_atmosphere(sc, i + 1);
        }
    }
}

// Mark every name the source text may define or assign: the name after
// (define, (define-integrable, (define-syntax, (define-macro and (set!
// (past any open parentheses, for a curried define), the formals of
// define-values, the variables of fluid-let, and the type, constructor,
// predicate, accessor and modifier names of define-record-type. Each
// parenthesis outside comments, strings and character literals is tried as
// the start of such a form, whatever encloses it, so a macro template or a
// local definition marks its name too. A miss is caught by
// env_integrations_changed when the load ends.
static void scan_defined_names(name_scan *sc)
{
    for (size_t i = 0; i < sc->n;) {
        char c = sc->s[i];
        if (c == ';' || (c == '#' && i + 1 < sc->n && sc->s[i + 1] == '|')) {
            i = scan_skip_atmosphere(sc, i);
        } else if (c == '"') {
            i = scan_skip_string(sc, i);
        } else if (c == '#' && i + 1 < sc->n && sc->s[i + 1] == '\\') {
            i = scan_skip_token(sc, i);
        } else if (c == '(' || c == '[') {
            size_t head = scan_skip_atmosphere(sc, i + 1);
            size_t end = scan_skip_token(sc, head);
            // Every defining word starts with d, s or f: most heads are
            // turned away here.
            char h = head < sc->n ? sc->s[head] : 0;
            if (end - head >= 4 && (h == 'd' || h == 's' || h == 'f'))
                scan_defining_form(sc, head, end);
            i++;
        } else {
            // Nothing else matters: run to the next character that may.
            for (i++; i < sc->n && !scan_starts[(unsigned char)sc->s[i]]; i++)
                ;
        }
    }
}

void env_integrate_primitives(unsigned sys_env, const char *stdlib_source,
                              size_t length)
{
    if (!sys_env) {
        free(integrated_marks);
        integrated_marks = NULL;
        integrated_cap = 0;
        ctx.integrated_environment = 0;
        return;
    }
    size_t cap = ctx.atom_count;
    unsigned char *excluded = calloc(cap, 1);
    unsigned char *marks = calloc(cap, 1);
    if (!excluded || !marks || !IS_PAIR(sys_env) || !IS_PAIR(car(sys_env))) {
        free(excluded);
        free(marks);
        return;
    }
    name_scan scan = {stdlib_source, length, excluded, cap};
    scan_defined_names(&scan);

    GC_GUARD;
    gc_protect(&sys_env);
    ctx.integrated_environment = empty_environment();
    unsigned vars = car(car(sys_env));
    unsigned vals = cdr(car(sys_env));
    gc_protect(&vars);
    gc_protect(&vals);
    // Frames list their newest binding first: a name bound twice keeps the
    // value its first entry holds, the one lookups find.
    for (; IS_PAIR(vars) && IS_PAIR(vals); vars = cdr(vars), vals = cdr(vals)) {
        unsigned var = car(vars);
        unsigned value = car(vals);
        if (!IS_ATOM(var) || !IS_BUILTIN(value))
            continue;
        int64_t id = CELL_ID(var);
        if (id < 0 || (uint64_t)id >= cap || excluded[id] || marks[id])
            continue;
        marks[id] = 1;
        defvar(var, value, ctx.integrated_environment);
    }
    free(excluded);
    free(integrated_marks);
    integrated_marks = marks;
    integrated_cap = cap;
}

const char *env_integrations_changed(void)
{
    if (!integrated_marks || !IS_PAIR(ctx.integrated_environment))
        return NULL;
    unsigned frame = car(ctx.integrated_environment);
    unsigned vars = car(frame), vals = cdr(frame);
    for (; IS_PAIR(vars) && IS_PAIR(vals); vars = cdr(vars), vals = cdr(vals)) {
        unsigned cell = env_find_binding_cell(CELL_ID(car(vars)),
                                              ctx.global_environment);
        if (!IS_PAIR(cell) || car(cell) != car(vals))
            return ctx.atom_table[CELL_ID(car(vars))];
    }
    return NULL;
}

// Internal lookup - returns TOK_ERROR if not found (no error message)
static unsigned lookup_internal(int64_t var, unsigned env)
{
    if (!find_first_frame(var, &env))
        return TOK_ERROR;
    while (env) {
        // The stdlib's own link to the system frame (env.h).
        if (env == ctx.global_environment && name_integrated(var))
            return integrated_value(var);
        unsigned frame = 0;
        unsigned next = 0;
        if (!env_frame(env, &frame, &next))
            return TOK_ERROR;
        unsigned value = 0;
        unsigned val_cell = 0;
        if (env_find_in_frame_indexed(frame, var, car(frame), cdr(frame),
                                      &val_cell, &value)) {
            // A stdlib macro's alias of an integrated name (see
            // integrated_alias_value), reached the stdlib's way.
            if (__builtin_expect(env == ctx.global_environment &&
                                     IS_BINDING_REF(car(val_cell)),
                                 0)) {
                unsigned integrated = integrated_alias_value(val_cell);
                if (integrated != TOK_ERROR)
                    return integrated;
            }
            return value;
        }
        env = next;
    }

    return TOK_ERROR;
}

// var is bound in env, to CELL_UNASSIGNED. Report the variable by its own
// name: a macro's renamed reference reaches it through an alias (a binding
// reference, whose cdr is the variable it stands for), and the alias's name
// is a gensym.
static void show_unassigned_variable(int64_t var, unsigned env)
{
    // A hidden core keyword in an import environment has no binding
    // from the program's perspective.
    if (atom_core_form(var) && env_binding_is_immutable(var, env)) {
        show_variable_error("Unbound variable", var);
        return;
    }
    unsigned cell = env_find_binding_cell(var, env);
    if (IS_PAIR(cell) && IS_BINDING_REF(car(cell)) &&
        IS_ATOM(CELL_CDR(car(cell))))
        var = CELL_ID(CELL_CDR(car(cell)));
    show_variable_error("Unassigned variable", var);
}

void show_variable_read_error(int64_t var, unsigned env)
{
    if (lookup_internal(var, env) == CELL_UNASSIGNED)
        show_unassigned_variable(var, env);
    else
        show_variable_error("Unbound variable", var);
}

unsigned lookup(int64_t var, unsigned env)
{
    unsigned result = lookup_internal(var, env);
    if (__builtin_expect(result == TOK_ERROR || result == CELL_UNASSIGNED,
                         0)) {
        if (result == TOK_ERROR)
            show_variable_error("Unbound variable", var);
        else
            show_unassigned_variable(var, env);
        return TOK_ERROR;
    }
    return result;
}

// Silent lookup - returns TOK_ERROR if not found (no error message)
// Used by the compiler to check for macros
unsigned lookup_silent(int64_t var, unsigned env)
{
    return lookup_internal(var, env);
}

unsigned bind_params(unsigned params, unsigned args)
{
    GC_GUARD;
    if (identifier_valid(params)) {
        // A rest-only formal binds the existing list as a single value.
        note_binder(params);
        gc_protect(&args);
        unsigned vars = alloc_cons(params, 0);
        gc_protect(&vars);
        unsigned vals = alloc_cons(args, 0);
        return alloc_cons(vars, vals);
    }

    unsigned vars = 0, vals = 0;
    unsigned vars_tail = 0, vals_tail = 0;
    unsigned vc = 0;

    // Protect the frame and traversal state across pair allocations.
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&vars_tail);
    gc_protect(&vals_tail);
    gc_protect(&params);
    gc_protect(&args);
    gc_protect(&vc);

    if (!lambda_params_valid(params)) {
        show_error("procedure: invalid formals");
        return TOK_ERROR;
    }

    while (IS_PAIR(params)) {
        if (!IS_PAIR(args)) {
            show_error("procedure: too few arguments");
            return TOK_ERROR;
        }
        unsigned var = car(params);
        note_binder(var);

        vc = alloc_cons(var, 0);
        unsigned ac = alloc_cons(car(args), 0);

        if (!vars) {
            vars = vc;
            vals = ac;
        } else {
            cell_set_cdr(vars_tail, vc);
            cell_set_cdr(vals_tail, ac);
        }
        vars_tail = vc;
        vals_tail = ac;

        params = cdr(params);
        args = cdr(args);
    }

    // A dotted rest formal follows at least one positional formal.
    if (IS_ATOM(params)) {
        note_binder(params);
        vc = alloc_cons(params, 0);
        unsigned ac = alloc_cons(args, 0);
        cell_set_cdr(vars_tail, vc);
        cell_set_cdr(vals_tail, ac);
    } else if (args) {
        show_error("procedure: too many arguments");
        return TOK_ERROR;
    }

    return alloc_cons(vars, vals);
}

unsigned mk_primop(int64_t id)
{
    unsigned p = alloc();
    CELL_TYPE(p) = BT_BUILTIN;
    CELL_ID(p) = id;
    return p;
}

static unsigned clone_binding_chain(unsigned list)
{
    GC_GUARD;
    unsigned source = list;
    unsigned result = 0;
    unsigned tail = 0;
    gc_protect(&source);
    gc_protect(&result);
    gc_protect(&tail);

    while (IS_PAIR(source)) {
        unsigned value = car(source);
        gc_protect(&value);
        unsigned cell = alloc_cons(value, 0);
        gc_protect(&cell);
        if (tail)
            cell_set_cdr(tail, cell);
        else
            result = cell;
        tail = cell;
        source = cdr(source);
        gc_unprotect(2);
    }
    if (tail)
        cell_set_cdr(tail, source);
    return result;
}

unsigned clone_environment(unsigned env)
{
    GC_GUARD;
    if (!env_chain_acyclic(env)) {
        show_error("environment: invalid environment chain");
        return TOK_ERROR;
    }

    unsigned source = env;
    unsigned result = 0;
    unsigned vars = 0;
    unsigned vals = 0;
    unsigned frame = 0;
    unsigned copied_vars = 0;
    unsigned copied_vals = 0;
    unsigned copied_frame = 0;
    unsigned result_tail = 0;
    unsigned copied_env_cell = 0;
    gc_protect(&source);
    gc_protect(&result);
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&frame);
    gc_protect(&copied_vars);
    gc_protect(&copied_vals);
    gc_protect(&copied_frame);
    gc_protect(&result_tail);
    gc_protect(&copied_env_cell);

    while (IS_PAIR(source)) {
        frame = car(source);
        if (!IS_PAIR(frame) || !env_binding_list_acyclic(car(frame))) {
            show_error("environment: invalid environment frame");
            return TOK_ERROR;
        }
        vars = car(frame);
        vals = cdr(frame);
        if (!env_binding_list_acyclic(vals)) {
            show_error("environment: invalid environment values");
            return TOK_ERROR;
        }

        copied_vars = clone_binding_chain(vars);
        copied_vals = clone_binding_chain(vals);
        copied_frame = alloc_cons(copied_vars, copied_vals);
        copied_env_cell = alloc_cons(copied_frame, 0);
        if (result_tail)
            cell_set_cdr(result_tail, copied_env_cell);
        else
            result = copied_env_cell;
        result_tail = copied_env_cell;
        source = cdr(source);
    }
    if (source) {
        show_error("environment: invalid environment chain");
        return TOK_ERROR;
    }
    return result;
}

/* Project the implementation environment onto R7RS standard-library
 * exports.  This keeps environment specifiers from accidentally exposing
 * the whole interaction environment. */
static const char *const r7rs_base_exports[] = {
    "*", "+", "-", "...", "/", "<", "<=", "=", "=>", ">", ">=", "_",
    "abs", "and", "append", "apply", "assoc", "assq", "assv", "begin",
    "binary-port?", "boolean=?", "boolean?", "bytevector", "bytevector-append",
    "bytevector-copy", "bytevector-copy!", "bytevector-length", "bytevector-u8-ref",
    "bytevector-u8-set!", "bytevector?", "caar", "cadr", "call-with-current-continuation",
    "call-with-port", "call-with-values", "call/cc", "car", "case", "cdar", "cddr",
    "cdr", "ceiling", "char->integer", "char-ready?", "char<=?", "char<?", "char=?",
    "char>=?", "char>?", "char?", "close-input-port", "close-output-port", "close-port",
    "complex?", "cond", "cond-expand", "cons", "current-error-port", "current-input-port",
    "current-output-port", "define", "define-record-type", "define-syntax", "define-values",
    "denominator", "do", "dynamic-wind", "else", "eof-object", "eof-object?", "eq?",
    "equal?", "eqv?", "error", "error-object-irritants", "error-object-message",
    "error-object?", "even?", "exact", "exact-integer-sqrt", "exact-integer?", "exact?",
    "expt", "features", "file-error?", "floor", "floor-quotient", "floor-remainder",
    "floor/", "flush-output-port", "for-each", "gcd", "get-output-bytevector",
    "get-output-string", "guard", "if", "include", "include-ci", "inexact", "inexact?",
    "input-port-open?", "input-port?", "integer->char", "integer?", "lambda", "lcm",
    "length", "let", "let*", "let*-values", "let-syntax", "let-values", "letrec",
    "letrec*", "letrec-syntax", "list", "list->string", "list->vector", "list-copy",
    "list-ref", "list-set!", "list-tail", "list?", "make-bytevector", "make-list",
    "make-parameter", "make-string", "make-vector", "map", "max", "member", "memq",
    "memv", "min", "modulo", "negative?", "newline", "not", "null?", "number->string",
    "number?", "numerator", "odd?", "open-input-bytevector", "open-input-string",
    "open-output-bytevector", "open-output-string", "or", "output-port-open?", "output-port?",
    "pair?", "parameterize", "peek-char", "peek-u8", "port?", "positive?", "procedure?",
    "quasiquote", "quote", "quotient", "raise", "raise-continuable", "rational?",
    "rationalize", "read-bytevector", "read-bytevector!", "read-char", "read-error?",
    "read-line", "read-string", "read-u8", "real?", "remainder", "reverse", "round",
    "set!", "set-car!", "set-cdr!", "square", "string", "string->list", "string->number", "string->symbol",
    "string->utf8", "string->vector", "string-append", "string-copy", "string-copy!",
    "string-fill!", "string-for-each", "string-length", "string-map", "string-ref",
    "string-set!", "string<=?", "string<?", "string=?", "string>=?", "string>?", "string?",
    "substring", "symbol->string", "symbol=?", "symbol?", "syntax-error", "syntax-rules",
    "textual-port?", "truncate", "truncate-quotient", "truncate-remainder", "truncate/",
    "u8-ready?", "unless", "unquote", "unquote-splicing", "utf8->string", "values", "vector",
    "vector->list", "vector->string", "vector-append", "vector-copy", "vector-copy!",
    "vector-fill!", "vector-for-each", "vector-length", "vector-map", "vector-ref", "vector-set!",
    "vector?", "when", "with-exception-handler", "write-bytevector", "write-char", "write-string",
    "write-u8", "zero?", NULL};

static const char *valid_atom_name(unsigned atom)
{
    return IS_ATOM(atom) ? atom_name(CELL_ID(atom)) : NULL;
}

static bool r7rs_in_exports(const char *name, const char *const *exports)
{
    for (size_t i = 0; exports[i]; i++)
        if (strcmp(name, exports[i]) == 0)
            return true;
    return false;
}

static bool r7rs_library_exports(const char *name, unsigned spec)
{
    if (!IS_PAIR(spec) || !valid_atom_name(car(spec)) ||
        strcmp(valid_atom_name(car(spec)), "scheme") != 0)
        return false;
    spec = cdr(spec);
    if (!IS_PAIR(spec) || !valid_atom_name(car(spec)) || cdr(spec) != 0)
        return false;
    const char *library = valid_atom_name(car(spec));
    if (strcmp(library, "base") == 0)
        return r7rs_in_exports(name, r7rs_base_exports);
    if (strcmp(library, "case-lambda") == 0)
        return strcmp(name, "case-lambda") == 0;
    if (strcmp(library, "char") == 0) {
        static const char *const exports[] = {
            "char-alphabetic?", "char-ci<=?", "char-ci<?", "char-ci=?", "char-ci>=?",
            "char-ci>?", "char-downcase", "char-foldcase", "char-lower-case?", "char-numeric?",
            "char-upcase", "char-upper-case?", "char-whitespace?", "digit-value", "string-ci<=?",
            "string-ci<?", "string-ci=?", "string-ci>=?", "string-ci>?", "string-downcase",
            "string-foldcase", "string-upcase", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "complex") == 0) {
        static const char *const exports[] = {
            "angle", "imag-part", "magnitude", "make-polar", "make-rectangular",
            "real-part", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "cxr") == 0) {
        static const char *const exports[] = {
            "caaaar", "caaadr", "caaar", "caadar", "caaddr", "caadr",
            "cadaar", "cadadr", "cadar", "caddar", "cadddr", "caddr",
            "cdaaar", "cdaadr", "cdaar", "cdadar", "cdaddr", "cdadr",
            "cddaar", "cddadr", "cddar", "cdddar", "cddddr", "cdddr", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "eval") == 0)
        return strcmp(name, "environment") == 0 || strcmp(name, "eval") == 0;
    if (strcmp(library, "file") == 0) {
        static const char *const exports[] = {"call-with-input-file", "call-with-output-file",
            "delete-file", "file-exists?", "open-binary-input-file", "open-binary-output-file",
            "open-input-file", "open-output-file", "with-input-from-file", "with-output-to-file", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "inexact") == 0) {
        static const char *const exports[] = {"acos", "asin", "atan", "cos", "exp", "finite?",
            "infinite?", "log", "nan?", "sin", "sqrt", "tan", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "lazy") == 0) {
        static const char *const exports[] = {"delay", "delay-force", "force", "make-promise", "promise?", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "load") == 0) return strcmp(name, "load") == 0;
    if (strcmp(library, "process-context") == 0) {
        static const char *const exports[] = {"command-line", "emergency-exit", "exit",
            "get-environment-variable", "get-environment-variables", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "read") == 0) return strcmp(name, "read") == 0;
    if (strcmp(library, "repl") == 0) return strcmp(name, "interaction-environment") == 0;
    if (strcmp(library, "sort") == 0) {
        static const char *const exports[] = {"list-sort", "vector-sort", "vector-sort!", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "time") == 0) {
        static const char *const exports[] = {"current-jiffy", "current-second", "jiffies-per-second", NULL};
        return r7rs_in_exports(name, exports);
    }
    if (strcmp(library, "write") == 0) {
        static const char *const exports[] = {"display", "write", "write-shared", "write-simple", NULL};
        return r7rs_in_exports(name, exports);
    }
    return false;
}

static bool proper_finite_list(unsigned list)
{
    if (!env_binding_list_acyclic(list))
        return false;
    while (IS_PAIR(list))
        list = cdr(list);
    return list == 0;
}

static bool valid_identifier_list(unsigned list)
{
    if (!proper_finite_list(list))
        return false;
    while (IS_PAIR(list)) {
        if (!valid_atom_name(car(list)))
            return false;
        list = cdr(list);
    }
    return true;
}

static bool r7rs_known_library_name(const char *name)
{
    static const char *const libraries[] = {
        "base", "case-lambda", "char", "complex", "cxr", "eval", "file",
        "inexact", "lazy", "load", "process-context", "read", "repl",
        "sort", "time", "write", NULL};
    for (size_t i = 0; libraries[i]; i++)
        if (strcmp(name, libraries[i]) == 0)
            return true;
    return false;
}

static bool r7rs_simple_library_spec_valid(unsigned spec)
{
    return IS_PAIR(spec) && valid_atom_name(car(spec)) &&
           strcmp(valid_atom_name(car(spec)), "scheme") == 0 &&
           IS_PAIR(cdr(spec)) && valid_atom_name(cadr(spec)) &&
           cddr(spec) == 0 &&
           r7rs_known_library_name(valid_atom_name(cadr(spec)));
}

// Export names for a simple built-in library, used by the import transformer.
// Walk the same source bindings and export table used by environment; include
// core syntax and syntax-rules markers, which have no ordinary value cell.
unsigned r7rs_library_binding_names(unsigned source, unsigned spec)
{
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&spec);
    if (!r7rs_simple_library_spec_valid(spec)) {
        show_error("import: invalid built-in library");
        return TOK_ERROR;
    }
    unsigned result = 0, env = 0, vars = 0, vals = 0, var = 0;
    gc_protect(&result);
    gc_protect(&env);
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&var);
    for (env = source; IS_PAIR(env); env = cdr(env)) {
        unsigned frame = car(env);
        if (!IS_PAIR(frame)) {
            show_error("import: invalid source environment");
            return TOK_ERROR;
        }
        vars = car(frame);
        vals = cdr(frame);
        while (IS_PAIR(vars) && IS_PAIR(vals)) {
            var = car(vars);
            const char *name = valid_atom_name(var);
            if (name && !atom_is_uninterned(var) &&
                env_find_binding_cell(CELL_ID(var), source) == vals &&
                r7rs_library_exports(name, spec))
                result = alloc_cons(var, result);
            vars = cdr(vars);
            vals = cdr(vals);
        }
        if (vars != 0 || vals != 0) {
            show_error("import: invalid source bindings");
            return TOK_ERROR;
        }
    }
    for (size_t i = 0; r7rs_base_exports[i]; i++) {
        const char *name = r7rs_base_exports[i];
        if (!r7rs_library_exports(name, spec))
            continue;
        var = atom_from_string(name);
        if ((atom_core_form(CELL_ID(var)) || strcmp(name, "...") == 0 ||
             strcmp(name, "_") == 0) &&
            !env_find_binding_cell(CELL_ID(var), source))
            result = alloc_cons(var, result);
    }
    return result;
}

static bool r7rs_import_set_valid(unsigned spec)
{
    if (r7rs_simple_library_spec_valid(spec))
        return true;
    if (!IS_PAIR(spec) || !valid_atom_name(car(spec)))
        return false;
    const char *form = valid_atom_name(car(spec));
    unsigned args = cdr(spec);
    if (strcmp(form, "only") == 0 || strcmp(form, "except") == 0)
        return IS_PAIR(args) && r7rs_import_set_valid(car(args)) &&
               valid_identifier_list(cdr(args));
    if (strcmp(form, "prefix") == 0)
        return IS_PAIR(args) && IS_PAIR(cdr(args)) && cddr(args) == 0 &&
               valid_atom_name(cadr(args)) &&
               r7rs_import_set_valid(car(args));
    if (strcmp(form, "rename") == 0) {
        if (!IS_PAIR(args) || !r7rs_import_set_valid(car(args)) ||
            !proper_finite_list(cdr(args)))
            return false;
        for (unsigned renames = cdr(args); IS_PAIR(renames);
             renames = cdr(renames)) {
            unsigned pair = car(renames);
            if (!IS_PAIR(pair) || !valid_atom_name(car(pair)) ||
                !IS_PAIR(cdr(pair)) || cddr(pair) != 0 ||
                !valid_atom_name(cadr(pair)))
                return false;
        }
        return true;
    }
    return false;
}

/* Resolve one R7RS import set for a source binding.  target_out receives the
 * local name under which the binding should be installed. */
static bool r7rs_import_name(unsigned source_atom, unsigned spec,
                             unsigned *target_out)
{
    GC_GUARD;
    unsigned target = 0;
    unsigned inner_target = 0;
    unsigned args = 0;
    bool selected = false;
    gc_protect(&source_atom);
    gc_protect(&spec);
    gc_protect(&target);
    gc_protect(&inner_target);
    gc_protect(&args);

    const char *source_name = valid_atom_name(source_atom);
    if (!source_name)
        goto done;
    if (r7rs_library_exports(source_name, spec)) {
        target = source_atom;
        selected = true;
        goto done;
    }
    if (!IS_PAIR(spec) || !valid_atom_name(car(spec)))
        goto done;

    const char *form = valid_atom_name(car(spec));
    args = cdr(spec);
    if (strcmp(form, "only") == 0) {
        if (!IS_PAIR(args) || !valid_identifier_list(cdr(args)))
            goto done;
        if (!r7rs_import_name(source_atom, car(args), &inner_target))
            goto done;
        for (unsigned ids = cdr(args); IS_PAIR(ids); ids = cdr(ids)) {
            if (CELL_ID(car(ids)) == CELL_ID(inner_target)) {
                target = inner_target;
                selected = true;
                break;
            }
        }
        goto done;
    }
    if (strcmp(form, "except") == 0) {
        if (!IS_PAIR(args) || !valid_identifier_list(cdr(args)))
            goto done;
        if (!r7rs_import_name(source_atom, car(args), &inner_target))
            goto done;
        selected = true;
        for (unsigned ids = cdr(args); IS_PAIR(ids); ids = cdr(ids)) {
            if (CELL_ID(car(ids)) == CELL_ID(inner_target)) {
                selected = false;
                break;
            }
        }
        if (selected)
            target = inner_target;
        goto done;
    }
    if (strcmp(form, "prefix") == 0) {
        if (!IS_PAIR(args) || !IS_PAIR(cdr(args)) || cddr(args) != 0 ||
            !valid_atom_name(cadr(args)))
            goto done;
        if (!r7rs_import_name(source_atom, car(args), &inner_target))
            goto done;
        const char *prefix = valid_atom_name(cadr(args));
        const char *inner_name = valid_atom_name(inner_target);
        if (!prefix || !inner_name)
            goto done;
        size_t prefix_len = strlen(prefix);
        size_t inner_len = strlen(inner_name);
        if (prefix_len > SIZE_MAX - inner_len - 1)
            goto done;
        char *combined = checked_malloc_size(prefix_len + inner_len + 1);
        if (!combined)
            goto done;
        memcpy(combined, prefix, prefix_len);
        memcpy(combined + prefix_len, inner_name, inner_len + 1);
        target = atom_from_string(combined);
        free(combined);
        selected = valid_atom_name(target) != NULL;
        goto done;
    }
    if (strcmp(form, "rename") == 0) {
        if (!IS_PAIR(args) || !proper_finite_list(cdr(args)))
            goto done;
        if (!r7rs_import_name(source_atom, car(args), &inner_target))
            goto done;
        target = inner_target;
        selected = true;
        for (unsigned renames = cdr(args); IS_PAIR(renames);
             renames = cdr(renames)) {
            unsigned pair = car(renames);
            if (!IS_PAIR(pair) || !IS_ATOM(car(pair)) ||
                !IS_PAIR(cdr(pair)) || cddr(pair) != 0 ||
                !valid_atom_name(cadr(pair))) {
                selected = false;
                break;
            }
            if (CELL_ID(car(pair)) == CELL_ID(inner_target))
                target = cadr(pair);
        }
    }

done:
    if (selected && target_out)
        *target_out = target;
    return selected;
}

// Core syntax normally has no value cell. Project it through the same
// modifiers as ordinary bindings, including when validating an outer set.
static bool r7rs_import_set_has_name(unsigned source, unsigned spec,
                                     unsigned wanted)
{
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&spec);
    gc_protect(&wanted);
    unsigned env = 0, vars = 0, var = 0;
    gc_protect(&env);
    gc_protect(&vars);
    gc_protect(&var);
    for (int form = CF_NONE + 1; form < CF_COUNT; form++) {
        var = atom_from_string(atom_name(core_form_keywords[form]));
        unsigned target = 0;
        if (r7rs_import_name(var, spec, &target) &&
            CELL_ID(target) == CELL_ID(wanted))
            return true;
    }
    var = atom_from_string("...");
    unsigned marker = 0;
    if (r7rs_import_name(var, spec, &marker) &&
        CELL_ID(marker) == CELL_ID(wanted))
        return true;
    if (CELL_ID(wanted) == ctx.kw_underscore &&
        r7rs_import_name(wanted, spec, &marker) &&
        CELL_ID(marker) == CELL_ID(wanted))
        return true;
    for (env = source; IS_PAIR(env); env = cdr(env)) {
        unsigned frame = car(env);
        if (!IS_PAIR(frame))
            return false;
        vars = car(frame);
        while (IS_PAIR(vars)) {
            unsigned target = 0;
            if (r7rs_import_name(car(vars), spec, &target) &&
                CELL_ID(target) == CELL_ID(wanted))
                return true;
            vars = cdr(vars);
        }
    }
    return false;
}

static bool r7rs_import_references_valid(unsigned source, unsigned spec)
{
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&spec);
    unsigned args = 0, inner = 0, items = 0;
    gc_protect(&args);
    gc_protect(&inner);
    gc_protect(&items);
    if (r7rs_simple_library_spec_valid(spec))
        return true;
    if (!IS_PAIR(spec) || !valid_atom_name(car(spec)))
        return false;

    const char *form = valid_atom_name(car(spec));
    args = cdr(spec);
    if (!IS_PAIR(args))
        return false;
    inner = car(args);
    if (!r7rs_import_references_valid(source, inner))
        return false;

    if (strcmp(form, "only") == 0 || strcmp(form, "except") == 0) {
        for (items = cdr(args); IS_PAIR(items); items = cdr(items))
            if (!r7rs_import_set_has_name(source, inner, car(items)))
                return false;
        return true;
    }
    if (strcmp(form, "prefix") == 0)
        return IS_PAIR(cdr(args)) && cddr(args) == 0;
    if (strcmp(form, "rename") == 0) {
        unsigned pair = 0, other = 0, target = 0;
        gc_protect(&pair);
        gc_protect(&other);
        gc_protect(&target);
        for (items = cdr(args); IS_PAIR(items); items = cdr(items)) {
            pair = car(items);
            if (CELL_ID(car(pair)) == ctx.kw_underscore ||
                !r7rs_import_set_has_name(source, inner, car(pair)))
                return false;
            target = cadr(pair);
            bool target_is_renamed = false;
            for (other = cdr(args); IS_PAIR(other); other = cdr(other)) {
                unsigned other_pair = car(other);
                if (other != items &&
                    (CELL_ID(car(other_pair)) == CELL_ID(car(pair)) ||
                     CELL_ID(cadr(other_pair)) == CELL_ID(target)))
                    return false;
                if (CELL_ID(car(other_pair)) == CELL_ID(target))
                    target_is_renamed = true;
            }
            // A name already present in the inner set is available only if
            // that binding is renamed away by this same modifier.
            if (!target_is_renamed &&
                r7rs_import_set_has_name(source, inner, target))
                return false;
        }
        return true;
    }
    return false;
}

// Ordinary bindings (including let and let*) have already been copied.
// Leave the implicit keyword visible only if imported under its own name.
// An unassigned binding shadows fallback dispatch without supplying a value.
// A renamed binding can replace a mask, and is never masked itself.
static bool import_core_syntax(unsigned source, unsigned specs, unsigned result)
{
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&specs);
    gc_protect(&result);
    unsigned var = 0, sets = 0, target = 0;
    gc_protect(&var);
    gc_protect(&sets);
    gc_protect(&target);
    for (int form = CF_NONE + 1; form < CF_COUNT; form++) {
        int64_t id = core_form_keywords[form];
        var = atom_from_string(atom_name(id));
        bool plain = false;
        for (sets = specs; IS_PAIR(sets); sets = cdr(sets)) {
            if (!r7rs_import_name(var, car(sets), &target))
                continue;
            if (CELL_ID(target) == id) {
                plain = true;
            } else if (!env_find_binding_cell(id, source)) {
                unsigned binding = macros_core_import(var, source);
                if (binding == TOK_ERROR ||
                    define_variable(target, binding, result, true) == TOK_ERROR)
                    return false;
            }
        }
        if (!plain && !env_find_binding_cell(id, result) &&
            define_variable(var, CELL_UNASSIGNED, result, true) == TOK_ERROR)
            return false;
    }

    // syntax-rules uses one default ellipsis identifier. When renamed,
    // point the mask at its new name so a lexical binding of that name
    // can still disable repetition.
    var = atom_from_string("...");
    unsigned renamed = 0;
    gc_protect(&renamed);
    for (sets = specs; IS_PAIR(sets); sets = cdr(sets)) {
        if (!r7rs_import_name(var, car(sets), &target))
            continue;
        if (CELL_ID(target) == ctx.kw_ellipsis)
            return true;
        renamed = target;
    }
    if (env_find_binding_cell(ctx.kw_ellipsis, result))
        return true;
    unsigned mask = CELL_UNASSIGNED;
    if (renamed && !env_find_binding_cell(CELL_ID(renamed), result)) {
        if (define_variable(renamed, CELL_UNASSIGNED, result, true) == TOK_ERROR)
            return false;
        unsigned cell = env_find_binding_cell(CELL_ID(renamed), result);
        mask = make_binding_ref_cell(renamed, cell);
    }
    return define_variable(var, mask, result, true) != TOK_ERROR;
}

int64_t syntax_default_ellipsis_id(unsigned env)
{
    unsigned cell = env_find_binding_cell(ctx.kw_ellipsis, env);
    if (!cell)
        return ctx.kw_ellipsis;
    unsigned ref = car(cell);
    if (IS_BINDING_REF(ref) && IS_ATOM(CELL_CDR(ref)) &&
        IS_PAIR(CELL_CAR(ref)) && car(CELL_CAR(ref)) == CELL_UNASSIGNED) {
        int64_t id = CELL_ID(CELL_CDR(ref));
        if (env_find_binding_cell(id, env) == CELL_CAR(ref))
            return id;
    }
    return 0;
}

unsigned environment_with_imports(unsigned source, unsigned specs)
{
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&specs);
    if (!proper_finite_list(specs)) {
        show_error("environment: expected a proper list of import sets");
        gc_unprotect(2);
        return TOK_ERROR;
    }
    if (!env_chain_acyclic(source)) {
        show_error("environment: invalid source environment");
        gc_unprotect(2);
        return TOK_ERROR;
    }
    unsigned source_tail = source;
    for (; IS_PAIR(source_tail); source_tail = cdr(source_tail)) {
        unsigned env = source_tail;
        unsigned frame = car(env);
        if (!IS_PAIR(frame) || !env_binding_list_acyclic(car(frame)) ||
            !env_binding_list_acyclic(cdr(frame)) ||
            !proper_finite_list(car(frame)) ||
            !proper_finite_list(cdr(frame))) {
            show_error("environment: invalid source environment");
            gc_unprotect(2);
            return TOK_ERROR;
        }
    }
    if (source_tail != 0) {
        show_error("environment: invalid source environment");
        gc_unprotect(2);
        return TOK_ERROR;
    }
    {
        GC_GUARD;
        unsigned sets = specs;
        gc_protect(&sets);
        // Name validation can allocate while resolving nested prefixes.
        // Keep the traversal cursor current if that triggers a collection.
        for (; IS_PAIR(sets); sets = cdr(sets)) {
            if (!r7rs_import_set_valid(car(sets))) {
                show_error("environment: invalid import set");
                return TOK_ERROR;
            }
            if (!r7rs_import_references_valid(source, car(sets))) {
                show_error("environment: import set references an unknown identifier");
                return TOK_ERROR;
            }
        }
    }
    unsigned result = empty_environment();
    unsigned target = 0;
    gc_protect(&result);
    gc_protect(&target);
    // The walk below calls defvar, which allocates. Under a minor collection
    // that was harmless by accident: source is the pristine stdlib
    // environment, whose cells live in the old generation and do not move.
    // A major collection moves everything, so every cursor into source has
    // to be rooted or the vars/vals walk desynchronises after the first
    // defvar and the length check at the bottom reports mismatched bindings.
    unsigned env = 0, frame = 0, vars = 0, vals = 0, var = 0;
    gc_protect(&env);
    gc_protect(&frame);
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&var);
    for (env = source; IS_PAIR(env); env = cdr(env)) {
        frame = car(env);
        if (!IS_PAIR(frame) || !env_binding_list_acyclic(car(frame))) {
            show_error("environment: invalid source environment");
            gc_unprotect(4);
            return TOK_ERROR;
        }
        vars = car(frame);
        vals = cdr(frame);
        if (!proper_finite_list(vars) || !proper_finite_list(vals)) {
            show_error("environment: invalid source bindings");
            gc_unprotect(4);
            return TOK_ERROR;
        }
        while (IS_PAIR(vars) && IS_PAIR(vals)) {
            var = car(vars);
            if (IS_ATOM(var)) {
                const char *name = valid_atom_name(var);
                if (!name) {
                    show_error("environment: invalid source binding");
                    gc_unprotect(4);
                    return TOK_ERROR;
                }
                /* The source may contain shadowing frames.  Since the scan
                 * proceeds from inner to outer, do not let a later outer
                 * binding overwrite the binding visible from source. */
                unsigned visible_cell =
                    env_find_binding_cell(CELL_ID(var), source);
                if (visible_cell != vals) {
                    vars = cdr(vars);
                    vals = cdr(vals);
                    continue;
                }
                // Macro templates retain definition-time uninterned aliases
                // for their helpers. Preserve these private bindings even
                // when the public helper name is not exported. Copy the
                // reference itself so later changes at the definition site
                // remain visible. Printed names cannot access these symbols.
                if (atom_is_uninterned(var)) {
                    unsigned value = car(vals);
                    gc_protect(&value);
                    if (define_variable(var, value, result, true) == TOK_ERROR)
                        return TOK_ERROR;
                    gc_unprotect(1);
                    vars = cdr(vars);
                    vals = cdr(vals);
                    continue;
                }
                // One source binding can be imported under several names
                // (e.g. both renamed and plain), so bind it for every import
                // set that selects it rather than only the first.
                unsigned sets = specs;
                gc_protect(&sets);
                for (; IS_PAIR(sets); sets = cdr(sets)) {
                    if (!r7rs_import_name(var, car(sets), &target))
                        continue;
                    unsigned value = lookup_silent(CELL_ID(var), source);
                    gc_protect(&value);
                    if (define_variable(target, value, result, true) == TOK_ERROR)
                        return TOK_ERROR;
                    gc_unprotect(1);
                }
                gc_unprotect(1);
            }
            vars = cdr(vars);
            vals = cdr(vals);
        }
        if (vars != 0 || vals != 0) {
            show_error("environment: mismatched source bindings");
            gc_unprotect(4);
            return TOK_ERROR;
        }
    }
    if (!import_core_syntax(source, specs, result))
        return TOK_ERROR;
    mark_immutable_environment(result);
    gc_unprotect(4);
    return result;
}

// R5RS null-environment: only the syntactic keywords visible in source.
// Macro templates keep definition-time uninterned aliases for their helper
// procedures, so copy those private bindings too or derived forms such as
// case and do could not expand.
unsigned syntax_environment(unsigned source)
{
    GC_GUARD;
    gc_protect(&source);
    if (!env_chain_acyclic(source)) {
        show_error("null-environment: invalid source environment");
        return TOK_ERROR;
    }
    unsigned result = empty_environment();
    gc_protect(&result);
    unsigned env = 0, vars = 0, vals = 0;
    gc_protect(&env);
    gc_protect(&vars);
    gc_protect(&vals);
    for (env = source; IS_PAIR(env); env = cdr(env)) {
        unsigned frame = car(env);
        if (!IS_PAIR(frame) || !proper_finite_list(car(frame)) ||
            !proper_finite_list(cdr(frame))) {
            show_error("null-environment: invalid source environment");
            return TOK_ERROR;
        }
        for (vars = car(frame), vals = cdr(frame);
             IS_PAIR(vars) && IS_PAIR(vals);
             vars = cdr(vars), vals = cdr(vals)) {
            unsigned var = car(vars);
            if (!IS_SYMBOL(var) ||
                env_find_binding_cell(CELL_ID(var), source) != vals)
                continue; // shadowed by an inner frame
            unsigned value = car(vals);
            bool syntax = IS_CELL(value) && (CELL_TYPE(value) == BT_SYNTAX ||
                                             CELL_TYPE(value) == BT_MACRO);
            if (!syntax && !atom_is_uninterned(var))
                continue;
            unsigned value_copy = value;
            gc_protect(&var);
            gc_protect(&value_copy);
            if (define_variable(var, value_copy, result, true) == TOK_ERROR)
                return TOK_ERROR;
            gc_unprotect(2);
        }
    }
    mark_immutable_environment(result);
    return result;
}

void define_primitive(const char *name, unsigned prim_id, unsigned env)
{
    GC_GUARD;
    gc_protect(&env);
    unsigned sym = atom_from_string(name);
    gc_protect(&sym);
    unsigned prim = mk_primop(prim_id);
    gc_protect(&prim);
    defvar(sym, prim, env);
}

unsigned default_environment(void)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);

    // Register all builtins from the table, then their extra names
    for (unsigned id = 0; id < PRIM_COUNT; id++) {
        const primitive_info *info = &primitive_table[id];
        if (!info->name)
            lisp_panic("a primitive_id has no primitive_table.c entry");
        if (!(info->flags & PRIM_BOOTSTRAP))
            define_primitive(info->name, id, env);
    }
    for (const primitive_alias *a = primitive_aliases; a->name; a++)
        define_primitive(a->name, a->prim, env);

    // MIT-style variables bound to the booleans. The booleans themselves are
    // not symbols, so bind the ordinary symbols true, false and t.
    static const struct {
        const char *name;
        bool value;
    } boolean_names[] = {{"true", true}, {"false", false}, {"t", true}};
    for (size_t i = 0; i < sizeof(boolean_names) / sizeof(boolean_names[0]);
         i++) {
        unsigned name = atom_from_string(boolean_names[i].name);
        gc_protect(&name);
        defvar(name, boolean_names[i].value ? ctx.atom_true : ctx.atom_false,
               env);
        gc_unprotect(1);
    }

    return env;
}
