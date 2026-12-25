#ifndef ENV_H
#define ENV_H

#include "context.h"
#include "types.h"

// ============================================================================
// Frame Construction Helpers
// ============================================================================

// Create a frame from vars and vals lists
static inline unsigned make_frame(unsigned vars, unsigned vals)
{
    return alloc_cons(vars, vals);
}

// Extend environment with a new frame
static inline unsigned extend_env(unsigned vars, unsigned vals, unsigned env)
{
    for (unsigned v = vars; IS_PAIR(v); v = cdr(v))
        note_binder(car(v));
    gc_protect(&vars);
    gc_protect(&vals);
    gc_protect(&env);
    unsigned frame = 0;
    gc_protect(&frame);
    frame = make_frame(vars, vals);
    unsigned result = alloc_cons(frame, env);
    gc_unprotect(4);
    return result;
}

// Extend environment with an empty frame
static inline unsigned extend_env_empty(unsigned env)
{
    gc_protect(&env);
    unsigned frame = 0;
    gc_protect(&frame);
    frame = alloc_cons(0, 0);
    unsigned result = alloc_cons(frame, env);
    gc_unprotect(2);
    return result;
}

// ============================================================================
// Environment Operations
// ============================================================================

// Create an empty environment
unsigned empty_environment(void);

// Define a variable in the current frame
unsigned defvar(unsigned var, unsigned aval, unsigned env);

// Define a variable as an alias to an existing environment value cell
unsigned defvar_alias(unsigned var, unsigned target_var, unsigned target_val_cell,
                      unsigned env);

// Build a standalone BT_BINDING_REF cell (CAR = target_val_cell,
// CDR = target_var) without installing it in an environment. Used to embed
// a resolved binding as a code constant, e.g. for hygienic references to a
// macro's free identifiers that must survive expansion-time-only lookup.
unsigned make_binding_ref_cell(unsigned target_var, unsigned target_val_cell);

// Find the value cell for a variable in an environment, or 0 if absent
unsigned env_find_binding_cell(int64_t var, unsigned env);

// alias_id is a macro's private name, about to be bound in the user frame,
// for a free identifier of a macro defined in the user environment that
// reaches its binding in the system frame. To the macro, as in MIT, the
// identifier names the user environment's variable, not the stdlib's: when
// a later top-level define gives the user frame a binding of that name, the
// alias is moved to it (define_variable), as the single global cell of a
// one-frame environment would have been updated in place.
void env_note_user_toplevel_alias(int64_t alias_id);

// Reject cyclic environment parent chains before traversing them.
bool env_chain_acyclic(unsigned env);

// Reject cyclic variable lists in an environment frame before traversing them.
bool env_binding_list_acyclic(unsigned vars);

// Set an existing variable (error if not found)
unsigned setvar(int64_t var, unsigned aval, unsigned env);

// What setvar does once it has found var's value cell, in a frame that is
// not immutable: assign aval through it (or through the binding it refers
// to, for an alias) and return the previous value, or TOK_ERROR if the cell
// is malformed. For the VM's set! cache, which finds the cell itself.
unsigned env_assign_binding_cell(int64_t var, unsigned val_cell,
                                 unsigned aval);

// Look up a variable (prints error if not found). TOK_ERROR, with an
// "Unassigned variable" error, if it is bound to CELL_UNASSIGNED.
unsigned lookup(int64_t var, unsigned env);

// Look up a variable silently (no error if not found). Returns the binding
// as it is, CELL_UNASSIGNED included: callers that take the result as a
// variable's value must reject that themselves.
unsigned lookup_silent(int64_t var, unsigned env);

// Report reading var, not found or found unassigned in env: show_error with
// "Unassigned variable: NAME" if env binds it to CELL_UNASSIGNED, else with
// "undefined variable: NAME". For read paths that do their own lookup.
void show_variable_read_error(int64_t var, unsigned env);

// Invalidate lookup cache (call after GC or major environment changes)
void env_invalidate_cache(void);

// Binding stamps, for the VM's inline variable caches (see env.c).
//
// env_binding_stamp(var) changes whenever a binding for var - or for another
// name hashing to the same bucket - is added to a frame some cache entry may
// have seen (see env_note_binding_cached for the frames that are exempt),
// and after every collection. A cache entry recorded under the current stamp
// therefore knows that none of the frames it was validated against has
// gained a binding for var since, and that every cell index it holds still
// names the same cell. Both counters are 64-bit and only ever increase, so
// their sum changes whenever either does and never returns to an old value.
//
// env_binding_dynamic(var) is set, for good, once a binding for var has been
// added to a frame that is not the outermost of its environment (an internal
// or let-body define, rather than a top-level one). Until then every frame
// that could stand between a use of var and its binding holds only the names
// it was created with, so the cache need not look for var in them. Setting
// it always changes the stamp as well.
#define ENV_BIND_BUCKETS 8192
extern uint64_t env_bind_stamps[ENV_BIND_BUCKETS];
extern bool env_bind_dynamic[ENV_BIND_BUCKETS];
extern uint64_t env_gc_epoch;

static inline unsigned env_bind_bucket(int64_t var)
{
    // Ids count up from 0, so few programs have two names in one bucket.
    return (unsigned)var % ENV_BIND_BUCKETS;
}

static inline uint64_t env_binding_stamp(int64_t var)
{
    return env_bind_stamps[env_bind_bucket(var)] + env_gc_epoch;
}

static inline bool env_binding_dynamic(int64_t var)
{
    return env_bind_dynamic[env_bind_bucket(var)];
}

// The cache has just recorded a resolution of var against some environment.
// Remember how far allocation had got: a frame allocated after this point is
// in no environment any cache entry for var has seen, so a binding added to
// it cannot make one stale. That lets a let body define its variables into
// its fresh frame on every iteration without changing their stamps. The
// collection count is kept (truncated) beside the allocation pointer because
// the pointer restarts at every collection; see note_binding_added.
extern uint64_t env_bind_marks[ENV_BIND_BUCKETS];

static inline void env_note_binding_cached(int64_t var)
{
    env_bind_marks[env_bind_bucket(var)] =
        ((uint64_t)(uint32_t)env_gc_epoch << 32) | ctx.nursery_ptr;
}

// An instruction whose variable is the same wherever it runs from can
// remember the cell the variable is in, or even what the cell holds, for as
// long as env_steady_epoch stays the same (see vm_fast.c). That changes with
// every collection, when a name some instruction remembers the cell of gets
// another binding, and when one remembered with its value is assigned. Each
// name (or, again, bucket) does that only once, so that one that keeps
// changing does not keep every other from being remembered: it is not
// remembered a second time.
extern uint32_t env_steady_epoch;

// For each bucket, whether the cell or the value of a name in it is
// remembered; and, STEADY_LOST places up, whether one was in vain.
enum { STEADY_CELL = 1, STEADY_VALUE = 2, STEADY_LOST = 2 };
extern uint8_t env_steady_notes[ENV_BIND_BUCKETS];

// May the cell, or the value, of var be remembered from now on?
static inline bool env_note_steady(int64_t var, unsigned what)
{
    uint8_t *notes = &env_steady_notes[env_bind_bucket(var)];
    if (*notes & (what << STEADY_LOST))
        return false;
    *notes |= (uint8_t)what;
    return true;
}

// Is assigning var, whose value cell holds old, only a matter of writing to
// the cell? Otherwise it takes env_assign_binding_cell.
static inline bool env_assignment_is_plain(int64_t var, unsigned old)
{
    return !IS_BINDING_REF(old) && !IS_BUILTIN(old) &&
           !(env_steady_notes[env_bind_bucket(var)] & STEADY_VALUE);
}

// Primitive guards (OP_GUARD_PRIMITIVE), per name (atom id).
//
// The compiler inlines (f args ...) when f is bound to a primitive, behind a
// guard that falls back to an ordinary call if f no longer is. A guard
// compiled while f's binding cell held the primitive can only see something
// else after one of:
//   - the cell is assigned or redefined: setvar or defvar of f, or an
//     assignment through a binding reference (an alias) to the cell;
//   - f gains a binding in a frame between the guard and that cell: defvar.
// So the compiler registers each guarded name (env_note_primitive_guard),
// making it PRIM_GUARD_STABLE, and defvar, and setvar of a cell that holds
// a primitive, demote a stable name to PRIM_GUARD_REBOUND for good. (The
// first change to such a cell replaces the primitive, so later ones need
// not demote again.) While a name is stable the VM skips the
// guard's lookup altogether; once rebound it does the full check, as it does
// for a name it has no entry for (forged bytecode, say). A name whose
// binding is itself an alias depends on the name that owns the cell as well,
// whose demotion takes it along. An assignment through an alias that
// replaces a primitive demotes every name, since the aliased cell's own name
// is not at hand.
//
// Not tracked, as in the lookup caches: changing an environment's list
// structure with set-car!/set-cdr! instead of define and set!.
enum {
    PRIM_GUARD_NONE,
    PRIM_GUARD_REBOUND,
    PRIM_GUARD_STABLE,
    PRIM_GUARD_STABLE_OWNER, // and other names that are stable alias it
};
extern unsigned char *env_prim_guard_state; // indexed by atom id
extern size_t env_prim_guard_cap;
// Counts the times a stable name has stopped being one.
extern uint64_t env_prim_guard_epoch;

static inline bool env_primitive_guard_stable(int64_t var)
{
    return (uint64_t)var < env_prim_guard_cap &&
           env_prim_guard_state[var] >= PRIM_GUARD_STABLE;
}

// Called by the compiler for each guard it emits for var, resolved in env.
void env_note_primitive_guard(int64_t var, unsigned env);

// Called by the compiler for a (define var ...) form, as it compiles it:
// var becomes PRIM_GUARD_REBOUND for good, whatever its state, so guards
// compiled before the definition runs are covered too. Every other OP_DEFINE
// the compiler emits binds a name in a frame of a binding form (let, letrec,
// named let, an inlined lambda's parameters, a macro's renamed identifiers),
// which code inside the form sees as a lexical variable - it is never
// guarded there - and which no code outside the form can see. So OP_DEFINE
// uses defvar_compiled, which leaves guards alone, and a let binding a
// variable called list or length costs the guards for list and length
// nothing.
void env_note_primitive_define(int64_t var);
unsigned defvar_compiled(unsigned var, unsigned aval, unsigned env);

// defvar_compiled for the common case, a new variable in a small frame that
// is not top level. Returns false, having done nothing, in any other. It
// does not collect: the caller sees to nursery_has_room for
// ENV_DEFINE_LOCAL_CELLS.
#define ENV_DEFINE_LOCAL_CELLS 3
bool env_define_local(int64_t var, unsigned aval, unsigned env);
// Give var, which the innermost frame of env binds, the value aval. False,
// with nothing done, if it is not bound there or has a value already.
bool env_initialize(int64_t var, unsigned aval, unsigned env);

// Bind parameters to arguments, supporting variadic (a b . rest) syntax
unsigned bind_params(unsigned params, unsigned args);

// Create a primitive operation builtin
unsigned mk_primop(int64_t id);

// Bind name to primitive prim_id in env
void define_primitive(const char *name, unsigned prim_id, unsigned env);

// Create and initialize the default environment with primitives
unsigned default_environment(void);

// Clone an environment's frame structure for an isolated R7RS eval target.
unsigned clone_environment(unsigned env);

// Build an isolated environment containing only the exports selected by the
// R7RS import-set list. The source environment is not mutated.
unsigned environment_with_imports(unsigned source, unsigned specs);
unsigned r7rs_library_binding_names(unsigned source, unsigned spec);
// Default syntax-rules repetition marker, or zero when shadowed or omitted.
int64_t syntax_default_ellipsis_id(unsigned env);

// Copy only the syntactic keyword bindings of source (R5RS null-environment).
unsigned syntax_environment(unsigned source);

// Mark an environment root as immutable and query that marker.
void mark_immutable_environment(unsigned env);
bool environment_is_immutable(unsigned env);
// The same test for an environment's frame (the car of its first link).
bool env_frame_is_immutable(unsigned frame);
bool env_binding_is_immutable(int64_t var, unsigned env);

// The environment to consult for the exception machinery's state:
// *current-exception-handler* and *default-exception-handler*. That state is
// dynamic, but it is stored in ordinary
// variables of the environment the stdlib was loaded into, and
// with-exception-handler is a stdlib closure that set!s them there. So
// reading them from wherever the error happened is wrong whenever that is a
// different environment: a scheme-report-environment clone carries its own
// stale copies, an (environment ...) import set carries none - and so is
// the user environment, where a user define of *current-exception-handler*
// would otherwise take over error reporting (MIT ignores one too). Returns
// the system global environment when there is one, else FALLBACK (the C test
// harnesses run without main.c and bind what they need themselves).
unsigned exception_state_env(unsigned fallback);

// The two top-level environments, as in MIT. The standard library is loaded
// into the system global environment (ctx.global_environment,
// system-global-environment). User code - the REPL, script files, what they
// load, interaction-environment, user-initial-environment - runs in the user
// environment (ctx.user_environment), a child of it holding nothing but user
// definitions. A user define of a stdlib name (filter, car,
// *wind-stack*, ...) therefore shadows it for user code only: stdlib
// procedures were closed over the system frame and keep their helpers.
//
// interaction_environment returns the user environment, or, before main.c
// has made one (while the stdlib loads, and in the C test harnesses), what
// exception_state_env(fallback) does.
unsigned interaction_environment(unsigned fallback);

// Is env a top-level environment - one whose first frame holds top-level
// definitions rather than a procedure's or binding form's variables? True
// for the outermost frame of any environment (the system global
// environment, an (environment ...) or scheme-report-environment copy) and
// for the user environment, which is not outermost. Every check for "top
// level" goes through here, not through cdr(env) == 0.
static inline bool env_is_toplevel(unsigned env)
{
    return (IS_PAIR(env) && !IS_PAIR(cdr(env))) ||
           (env && env == ctx.user_environment);
}

// The top-level environment env is nested in: the first link of env's chain
// for which env_is_toplevel holds. env itself if it is not a pair.
unsigned env_toplevel(unsigned env);

// GC support: the frame index holds cell indices, which move.
void env_index_gc_update(unsigned (*collector)(unsigned));

// Integrated primitives, MIT's "usual integrations". MIT compiles its
// runtime with primitive calls open-coded, so a user define or set! of car,
// null?, not, + ... never reaches map, for-each, length and the rest. Here
// the stdlib is source code run in the system global environment, so the
// same separation is made by the environment: a reference to an integrated
// name that resolves to the system frame through ctx.global_environment -
// the link to that frame the stdlib was loaded through, which every stdlib
// closure's environment ends in - denotes the primitive the name held when
// the stdlib began to load, whatever the binding holds now. User code, and
// system-global-environment as user code names it, reach the same frame
// through a link of their own (main.c), so they see a user's assignments, as
// in MIT, where code evaluated in system-global-environment is interpreted.
//
// Both engines apply the rule at the same point, a lookup: lookup and
// lookup_silent answer with the integrated primitive (the CPS interpreter's
// variable references, the compiler's view of a callee), and the compiler
// asks env_reference_integrated to compile such a call without
// OP_GUARD_PRIMITIVE, or such a reference as a constant. The binding cell is
// left alone, so env_find_binding_cell, set! and define see the binding.
//
// The integrated names are the ones the system frame binds to primitives
// when env_integrate_primitives runs, less every name stdlib_source defines
// or assigns (a conservative scan of its text): those must keep denoting
// what the stdlib makes of them. env_integrations_changed checks, once the
// stdlib has loaded, that it changed none of the others after all. A zero
// sys_env forgets every integration (the C tests clean up with it).
void env_integrate_primitives(unsigned sys_env, const char *stdlib_source,
                              size_t length);
// The first integrated name whose system binding no longer holds its
// primitive, or NULL.
const char *env_integrations_changed(void);
bool env_reference_integrated(int64_t var, unsigned env);

// Frame index lookup for the VM's inline cache; see env.c.
bool env_frame_index_lookup(unsigned frame, int64_t var, unsigned *cell_out);

#endif // ENV_H
