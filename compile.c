/**
 * @file compile.c
 * @brief Scheme to bytecode compiler
 *
 * Compiles Scheme S-expressions into bytecode for the VM.
 *
 * ## Compilation Strategy
 * - Each expression compiles to code that leaves one value on the stack
 * - Tail position tracking enables tail call optimization
 * - Closures compile to nested code objects
 * - Special forms have dedicated compilation routines
 */

#include "bytecode.h"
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
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_COMPILE_MACRO_EXPANSION_DEPTH 1000

// Set once the C stack ran out of headroom while compiling the current unit:
// every compile_expr_internal and recursive walk still to run returns at
// once, and compile_unit throws the unit away and reports the error. A
// nesting deep enough for this is reachable from eval with no reader limit
// in between.
static bool compile_stack_exhausted;

// At the top of each recursive walk over the code being compiled: stop with
// any answer once the stack is exhausted, since the unit will be discarded.
#define COMPILE_STACK_GUARD(fallback)                                          \
    do {                                                                       \
        if (compile_stack_exhausted || c_stack_exhausted()) {                  \
            compile_stack_exhausted = true;                                    \
            return fallback;                                                   \
        }                                                                      \
    } while (0)

// Forward declaration for helper
static void emit_gensym_definitions(compile_ctx *cctx, unsigned bindings,
                                    unsigned definition_env);
static void emit(compile_ctx *cctx, unsigned op);
static void emit2(compile_ctx *cctx, unsigned op, unsigned arg);
static void emit3(compile_ctx *cctx, unsigned op, unsigned arg1,
                  unsigned arg2);

// True if a compile-time environment frame (vars . vals) binds var_id.
static bool compile_frame_binds(unsigned frame, int64_t var_id)
{
    if (!IS_PAIR(frame))
        return false;
    unsigned vars = car(frame);
    for (unsigned guard = 0; vars && guard < 1000000; guard++) {
        if (IS_ATOM(vars))
            return CELL_ID(vars) == var_id; // rest parameter
        if (!IS_PAIR(vars))
            return false;
        unsigned var = car(vars);
        if (IS_ATOM(var) && CELL_ID(var) == var_id)
            return true;
        vars = cdr(vars);
    }
    return false;
}

// A let binding held in a stack slot (see compile_lambda_application).
// frame_pos identifies the compile-env frame that binds it by its position,
// the frame count of the environment with that frame on top: while the scope
// is open the chain under it is fixed, so the position names exactly one
// frame, and nothing needs rooting.
struct let_slot_binding {
    unsigned frame_pos;
    int64_t var_id;
    unsigned slot;
    bool assigned; // a set! reached it (the source scan predicted none)
};

// Is the expression being compiled in tail position of the procedure, not
// just of the innermost loops compiled in place (see tail_levels)?
static bool in_tail_position(const compile_ctx *cctx)
{
    return cctx->tail_levels > cctx->open_loop_count;
}

// Resolve var_id to the stack slot holding it in this body, or -1 if it
// lives in an environment. *binding_out (if given) receives the index of the
// let-slot binding, or -1 for a parameter.
static int resolve_stack_local(compile_ctx *cctx, int64_t var_id,
                               int *binding_out)
{
    if (binding_out)
        *binding_out = -1;
    if (cctx->num_locals < 0)
        return -1; // not a stack-local body

    // Every scope opened inside the body (letrec, internal defines, an
    // inlined lambda, ...) pushes a compile-env frame above the parameter
    // frame. The innermost one binding the name decides: a let scope's frame
    // may hold it in a slot, any other holds it in that runtime frame.
    unsigned len = 0;
    for (unsigned e = cctx->env; IS_PAIR(e); e = cdr(e))
        len++;
    unsigned e = cctx->env;
    for (unsigned pos = len; pos > cctx->locals_env_len && IS_PAIR(e);
         pos--, e = cdr(e)) {
        if (!compile_frame_binds(car(e), var_id))
            continue;
        for (unsigned i = cctx->let_binding_count; i-- > 0;) {
            struct let_slot_binding *b = &cctx->let_bindings[i];
            if (b->frame_pos < pos)
                break; // bindings are kept in nesting order
            if (b->frame_pos == pos && b->var_id == var_id) {
                if (binding_out)
                    *binding_out = (int)i;
                return (int)b->slot;
            }
        }
        return -1;
    }

    for (int i = 0; i < cctx->num_locals; i++)
        if (cctx->local_ids[i] == var_id)
            return i;
    return -1;
}

static int find_stack_local_slot(compile_ctx *cctx, int64_t var_id)
{
    return resolve_stack_local(cctx, var_id, NULL);
}

// Most let slots one body may use. A binding past it goes to an
// environment frame, as all of them did before let slots.
#define LET_SLOT_LIMIT 64

// A let scope or loop compiled into a stack-local body is known by its path:
// the scope around it and its number among those directly inside that one.
// Compiling the body again, with some scope made a closure this time, leaves
// the others what they were. (Two paths that hash alike share a ban, which
// costs a slot.)
struct let_scope {
    uint64_t outer;
    unsigned outer_children;
};

static uint64_t let_scope_enter(compile_ctx *cctx, struct let_scope *saved)
{
    saved->outer = cctx->let_scope;
    saved->outer_children = ++cctx->let_scope_children;
    cctx->let_scope = (cctx->let_scope ^ cctx->let_scope_children) *
                          UINT64_C(0x9e3779b97f4a7c15) +
                      1;
    cctx->let_scope_children = 0;
    return cctx->let_scope;
}

static void let_scope_leave(compile_ctx *cctx, const struct let_scope *saved)
{
    cctx->let_scope = saved->outer;
    cctx->let_scope_children = saved->outer_children;
}

static bool let_scope_banned(const compile_ctx *cctx, uint64_t scope)
{
    for (unsigned i = 0; i < cctx->let_scope_ban_count; i++)
        if (cctx->let_scope_bans[i] == scope)
            return true;
    return false;
}

// What was emitted for a scope shows its bindings cannot all stay in slots,
// or its loop not be compiled in place, after all. Have compile_lambda
// compile the body again, with this scope in an environment frame or a
// closure, as before there were slots.
static void let_scope_ban(compile_ctx *cctx, uint64_t scope)
{
    cctx->let_slot_retry = true;
    if (let_scope_banned(cctx, scope))
        return;
    if (cctx->let_scope_ban_count == cctx->let_scope_ban_cap) {
        unsigned cap = cctx->let_scope_ban_cap ? cctx->let_scope_ban_cap * 2
                                               : 8;
        uint64_t *bans =
            checked_realloc_array(cctx->let_scope_bans, cap, sizeof *bans);
        if (!bans) {
            // Cannot record it: no let slots at all on the next attempt.
            cctx->let_slots = false;
            return;
        }
        cctx->let_scope_bans = bans;
        cctx->let_scope_ban_cap = cap;
    }
    cctx->let_scope_bans[cctx->let_scope_ban_count++] = scope;
}

static bool let_binding_push(compile_ctx *cctx, unsigned frame_pos,
                             int64_t var_id, unsigned slot)
{
    if (cctx->let_binding_count == cctx->let_binding_cap) {
        unsigned cap = cctx->let_binding_cap ? cctx->let_binding_cap * 2 : 8;
        struct let_slot_binding *bindings = checked_realloc_array(
            cctx->let_bindings, cap, sizeof *bindings);
        if (!bindings)
            return false; // the binding stays in an environment frame
        cctx->let_bindings = bindings;
        cctx->let_binding_cap = cap;
    }
    cctx->let_bindings[cctx->let_binding_count++] =
        (struct let_slot_binding){frame_pos, var_id, slot, false};
    return true;
}

static void emit_local_get_slot(compile_ctx *cctx, int slot)
{
    if (slot < 4)
        emit(cctx, OP_LOCAL_GET0 + slot);
    else
        emit2(cctx, OP_LOCAL_GET, (unsigned)slot);
}

static bool builtin_keyword_unbound(int64_t kw, unsigned env)
{
    return lookup_silent(kw, env) == TOK_ERROR;
}

// True if expr is a kw form: its head spells kw, or is kw's core alias, and
// that identifier has no binding in env that would shadow the core form.
static bool form_is_core(unsigned expr, int64_t kw, unsigned env)
{
    return IS_PAIR(expr) && IS_KEYWORD(car(expr), kw) &&
           builtin_keyword_unbound(CELL_ID(car(expr)), env);
}

// True if target_cell is reachable through the persistent top-level
// environment env is nested in (env_toplevel: the user environment or an
// outermost frame, and whatever lies beyond it). Only bindings satisfying
// this are safe to embed as a compile-time cell reference (OP_DEFINE_ALIAS_REF):
// a top-level frame is a single object that lives for the whole program, so a
// cell found there now is the same cell OP_DEFINE will mutate later. Any
// other frame - an internal-define placeholder from scan_internal_defines,
// or a let/lambda body's frame - is a compile-time-only bookkeeping object;
// OP_PUSHENV allocates an unrelated fresh frame at runtime (once per
// invocation), so a cell resolved against the compile-time frame is never
// the one that execution actually updates.
static bool binding_cell_in_global_frame(unsigned env, int64_t var_id,
                                         unsigned target_cell)
{
    if (!IS_PAIR(env) || !target_cell)
        return false;
    return env_find_binding_cell(var_id, env_toplevel(env)) == target_cell;
}

// The user, standard-library and r7rs template environments are
// program-lifetime objects too. A macro defined there (case-lambda, say) and
// used inside an (environment ...) that lacks its helpers must still reach
// the helpers it was defined against, not look them up by name in the
// use-site environment.
static bool binding_cell_is_stable_global(compile_ctx *cctx, int64_t var_id,
                                          unsigned target_cell)
{
    return binding_cell_in_global_frame(cctx->env, var_id, target_cell) ||
           binding_cell_in_global_frame(ctx.global_environment, var_id,
                                        target_cell) ||
           binding_cell_in_global_frame(ctx.r7rs_environment, var_id,
                                        target_cell) ||
           binding_cell_in_global_frame(ctx.user_environment, var_id,
                                        target_cell);
}

// A definition in the user environment (or nested in it) that reaches
// target_cell in the system frame refers to the user environment's
// variable, which a later top-level define can create in front of the
// stdlib's (env.h). Such a cell is not the binding for good, however long
// it lives, so it is neither embedded nor treated as stable.
static bool binding_cell_shadowable_by_user(unsigned env, int64_t var_id,
                                            unsigned target_cell)
{
    unsigned user = ctx.user_environment;
    return target_cell && IS_PAIR(user) && env_toplevel(env) == user &&
           env_find_binding_cell(var_id, cdr(user)) == target_cell;
}

// ============================================================================
// Compile Result - tracks constant propagation
// ============================================================================

typedef struct {
    bool is_const;  // true if result is a compile-time constant
    unsigned value; // the constant value (only valid if is_const)
} compile_result;

// Convenience constructors
static inline compile_result const_result(unsigned val)
{
    return (compile_result){true, val};
}

static inline compile_result dynamic_result(void)
{
    return (compile_result){false, 0};
}

// The error is raised, and reported or caught, where the code runs, so the
// diagnostic the syntax check just held is dropped.
static unsigned syntax_errors; // compiled so far

static compile_result emit_syntax_error(compile_ctx *cctx, const char *message)
{
    syntax_errors++;
    discard_error_diagnostic();
    unsigned msg = make_string_copy(message);
    gc_protect(&msg);
    emit2(cctx, OP_CONST, code_add_const(cctx->code, msg));
    emit3(cctx, OP_PRIM, PERROR, 1);
    gc_unprotect(1);
    return dynamic_result();
}

// Number of frames currently on the compile-time environment. Recorded
// with each known-lambda entry so a use inside any scope that pushed
// frames since registration (nested lambda, let, begin with defines)
// can be rejected - those scopes may shadow the bound name.
static unsigned compile_env_length(unsigned env)
{
    unsigned n = 0;
    FORLIST(frame, env) n++;
    return n;
}

// Look up a variable in the known_lambdas alist.
// Returns the lambda expression if found (with the compile-env length at
// registration in *depth_out), 0 otherwise.
static unsigned lookup_known_lambda(int64_t var_id, unsigned known_lambdas,
                                    unsigned *depth_out)
{
    FORLIST(entry, known_lambdas) {
        unsigned pair = car(entry);
        if (IS_PAIR(pair) && IS_ATOM(car(pair)) &&
            CELL_ID(car(pair)) == var_id) {
            unsigned vd = cdr(pair);
            if (IS_PAIR(vd) && IS_NUM(cdr(vd))) {
                *depth_out = (unsigned)CELL_ID(cdr(vd));
                return car(vd); // The lambda expression
            }
        }
    }
    return 0;
}

// Stamp var -> lambda into known_lambdas for escape-analysis inlining,
// recording the current compile-env frame count so uses in scopes pushed
// since registration are rejected (they may shadow the name).
static void register_known_lambda(compile_ctx *cctx, unsigned var,
                                  unsigned val_expr)
{
    GC_GUARD;
    gc_protect(&var);
    gc_protect(&val_expr);
    unsigned depth_cell = store(compile_env_length(cctx->env));
    gc_protect(&depth_cell);
    unsigned vd = alloc_cons(val_expr, depth_cell);
    gc_protect(&vd);
    unsigned pair = alloc_cons(var, vd);
    gc_protect(&pair);
    cctx->known_lambdas = alloc_cons(pair, cctx->known_lambdas);
    gc_unprotect(3);
}

// Forward declaration
static bool contains_reference(unsigned expr, int64_t var_id);
static bool body_has_define_syntax(unsigned exprs, unsigned env);
static unsigned is_internal_define(unsigned expr, unsigned env);
static bool is_keyword_shadowed(int64_t kw, unsigned env);

// ============================================================================
// Capture and assignment prediction for stack locals
// ============================================================================
//
// A binding can live in a VM stack slot only if no closure refers to it (a
// closure reaches variables through its environment, and a slot is not in
// one) and nothing assigns it (a continuation copies the stack, so a value
// written after a capture would be lost when the capture is re-entered,
// where an environment binding keeps it). Both are decided before the body
// is compiled, from the unexpanded source, so the walks below are
// predictions. What makes them safe is the check of what was actually
// emitted: locals_body_needs_environment and compile_set for parameters, and
// the per-scope checks in compile_lambda_application for let slots. A
// prediction that misses a capture or an assignment costs a recompile, never
// a wrong answer; one that sees a capture where there is none costs the slot.
//
// So the walks aim to be exact for the forms loops are made of - lambda,
// define, the let family including named let, do, and immediately applied
// lambdas, which compile_call inlines instead of closing over - whether
// those are built in or the standard library's macros, and for any other
// syntax-rules macro consult its templates instead of assuming the worst.
// None of them allocates.

typedef uint64_t var_mask;
static var_mask body_captures(unsigned body, const int64_t *ids,
                              var_mask mask, unsigned env);
static bool formals_bind(unsigned formals, int64_t sym);
static bool named_let_stays_in_place(unsigned expr, unsigned env);
static bool do_stays_in_place(unsigned expr, unsigned env);

// The standard library's do: not a core form, so it has no cached keyword.
static int64_t do_keyword_id(void)
{
    static int64_t id = 0;
    if (!id)
        id = intern("do"); // the atom table only; no cell is allocated
    return id;
}

// case, when and unless are macros too, whose last form is a tail position.
static bool is_stdlib_conditional(int64_t id)
{
    static int64_t ids[3];
    if (!ids[0]) {
        ids[1] = intern("when");
        ids[2] = intern("unless");
        ids[0] = intern("case");
    }
    return id == ids[0] || id == ids[1] || id == ids[2];
}

// ((lambda formals body ...) arg ...) in a shape compile_call inlines: the
// lambda never becomes a closure. Keep the arity test in step with the
// inliner's can_inline; a disagreement is caught by the post-compile checks.
static bool inlined_lambda_application(unsigned expr, unsigned env,
                                       unsigned *formals_out,
                                       unsigned *body_out)
{
    if (!IS_PAIR(expr) || !form_is_core(car(expr), ctx.kw_lambda, env))
        return false;
    unsigned fn = car(expr);
    if (!IS_PAIR(cdr(fn)) || !IS_PAIR(cddr(fn)))
        return false;
    unsigned formals = cadr(fn);
    unsigned param_count = 0;
    bool has_rest = false;
    for (unsigned p = formals; p; p = cdr(p)) {
        if (!IS_PAIR(p)) {
            if (!IS_ATOM(p))
                return false;
            has_rest = true;
            break;
        }
        if (!IS_ATOM(car(p)))
            return false;
        param_count++;
    }
    unsigned arg_count = 0;
    unsigned a = cdr(expr);
    for (; IS_PAIR(a); a = cdr(a))
        arg_count++;
    if (a)
        return false; // improper argument list
    if (has_rest ? arg_count < param_count : arg_count != param_count)
        return false;
    *formals_out = formals;
    *body_out = cddr(fn);
    return true;
}

// Whether a syntax-rules template could expand to a closure (it uses lambda
// or define, a named let, do, or another syntax-rules macro whose templates
// could) or to an assignment (set!, directly or through another macro). A
// macro already being scanned - a recursive one - adds nothing new and is
// skipped; nesting deeper than the bound is assumed to. let, let* and letrec
// are judged by their shape rather than by their own templates, which use
// lambda for what compile_call inlines.
#define TEMPLATE_SCAN_DEPTH 4

enum template_scan_mode { SCAN_CLOSURE, SCAN_ASSIGN };

static bool syntax_template_scan(unsigned transformer,
                                 enum template_scan_mode mode,
                                 const unsigned *visiting, int depth);

static bool template_scan(unsigned tmpl, unsigned env,
                          enum template_scan_mode mode,
                          const unsigned *visiting, int depth)
{
    COMPILE_STACK_GUARD(true);
    for (;;) {
        if (IS_ATOM(tmpl)) {
            int64_t id = CELL_ID(tmpl);
            int64_t kw = kw_canon(id);
            if (mode == SCAN_CLOSURE &&
                (kw == ctx.kw_lambda || kw == ctx.kw_define ||
                 id == do_keyword_id()))
                return true;
            if (mode == SCAN_ASSIGN && kw == ctx.kw_set)
                return true;
            if (kw == ctx.kw_let || kw == ctx.kw_letstar ||
                kw == ctx.kw_letrec || kw == ctx.kw_quote)
                return false;
            unsigned binding = lookup_silent(id, env);
            return binding != TOK_ERROR && IS_SYNTAX(binding) &&
                   syntax_template_scan(binding, mode, visiting, depth);
        }
        if (!IS_PAIR(tmpl))
            return false;
        unsigned head = car(tmpl);
        if (IS_ATOM(head)) {
            int64_t kw = kw_canon(CELL_ID(head));
            if (kw == ctx.kw_quote)
                return false; // a datum, not code
            if (mode == SCAN_CLOSURE && kw == ctx.kw_let &&
                IS_PAIR(cdr(tmpl)) && IS_ATOM(cadr(tmpl)))
                return true; // named let
        }
        if (template_scan(head, env, mode, visiting, depth))
            return true;
        tmpl = cdr(tmpl);
    }
}

static bool syntax_template_scan(unsigned transformer,
                                 enum template_scan_mode mode,
                                 const unsigned *visiting, int depth)
{
    for (int i = 0; i < depth; i++)
        if (visiting[i] == transformer)
            return false;
    if (depth >= TEMPLATE_SCAN_DEPTH)
        return true;
    unsigned syn_data = car(transformer);
    if (!IS_PAIR(syn_data) || !IS_PAIR(cdr(syn_data)))
        return true;
    unsigned stack[TEMPLATE_SCAN_DEPTH];
    for (int i = 0; i < depth; i++)
        stack[i] = visiting[i];
    stack[depth] = transformer;
    unsigned env = cdr(transformer);
    for (unsigned r = cddr(syn_data); IS_PAIR(r); r = cdr(r)) {
        unsigned rule = car(r);
        if (!IS_PAIR(rule) ||
            template_scan(cdr(rule), env, mode, stack, depth + 1))
            return true;
    }
    return false;
}

// The walks answer for several variables at once - every parameter of a
// lambda, every binding of a let - so the body is walked, and its heads
// looked up, once rather than once per variable and question. A set of
// variables is an array of ids and a mask of the ones still in question; a
// walk returns the subset for which the answer is yes. Callers with more
// than VAR_MASK_BITS variables ask in batches.
#define VAR_MASK_BITS 64

static var_mask var_mask_all(unsigned n)
{
    return n >= VAR_MASK_BITS ? ~(var_mask)0 : ((var_mask)1 << n) - 1;
}

// The members of mask whose id is id.
static var_mask id_bits(int64_t id, const int64_t *ids, var_mask mask)
{
    var_mask hit = 0;
    for (var_mask m = mask; m; m &= m - 1) {
        unsigned k = (unsigned)__builtin_ctzll(m);
        if (ids[k] == id)
            hit |= (var_mask)1 << k;
    }
    return hit;
}

// The members of mask that formals binds; formals_bind for each of them.
static var_mask formals_bind_bits(unsigned formals, const int64_t *ids,
                                  var_mask mask)
{
    var_mask hit = 0;
    for (unsigned guard = 0; formals && guard < 1000000; guard++) {
        if (IS_ATOM(formals))
            return hit | id_bits(CELL_ID(formals), ids, mask);
        if (!IS_PAIR(formals))
            break;
        if (IS_ATOM(car(formals)))
            hit |= id_bits(CELL_ID(car(formals)), ids, mask);
        formals = cdr(formals);
    }
    return hit;
}

// What the walks remember about the forms of the unit being compiled goes by
// the forms' cells, so it holds until the next unit or collection. Both are
// counted, and so their sum tells whether something is still current.
static uint64_t compile_unit_count;

static uint64_t known_forms_stamp(void)
{
    return compile_unit_count + env_gc_epoch;
}

// The names in a form are remembered as a set of 64 bits, one for each name's
// hash: enough to tell that a form does not mention a variable, so that it
// need not be walked for it. Every enclosing form asks this again.
#define FORM_NAMES 4096
#define FORM_NAMES_DEPTH 1000
#define FORM_NAMES_CELLS (1u << 20)
#define ANY_NAMES UINT64_MAX
static struct {
    uint64_t stamp;
    uint64_t names;
    unsigned form;
} known_form_names[FORM_NAMES];

static uint64_t name_bit(int64_t id)
{
    return UINT64_C(1) << ((uint64_t)id * UINT64_C(0x9e3779b97f4a7c15) >> 58);
}

// A form nested too deeply, or larger than budget, as quoted data that is
// circular always is, counts as mentioning everything.
static uint64_t form_names(unsigned form, unsigned *budget, unsigned depth)
{
    unsigned slot = form % FORM_NAMES;
    uint64_t stamp = known_forms_stamp();
    if (known_form_names[slot].form == form &&
        known_form_names[slot].stamp == stamp)
        return known_form_names[slot].names;
    if (depth == FORM_NAMES_DEPTH)
        return ANY_NAMES;
    uint64_t names = 0;
    unsigned e = form;
    for (; IS_PAIR(e) && *budget; e = cdr(e), --*budget) {
        if (IS_ATOM(car(e)))
            names |= name_bit(CELL_ID(car(e)));
        else if (IS_PAIR(car(e)))
            names |= form_names(car(e), budget, depth + 1);
    }
    if (!*budget)
        names = ANY_NAMES;
    else if (IS_ATOM(e))
        names |= name_bit(CELL_ID(e));
    known_form_names[slot].stamp = stamp;
    known_form_names[slot].names = names;
    known_form_names[slot].form = form;
    return names;
}

// The members of mask that expr may mention: a superset of those that occur
// in it as any atom at all, and so of what contains_reference finds and of
// what any of the walks below can answer yes for.
static var_mask mentions_bits(unsigned expr, const int64_t *ids,
                              var_mask mask)
{
    if (IS_ATOM(expr))
        return id_bits(CELL_ID(expr), ids, mask);
    if (!IS_PAIR(expr))
        return 0;
    unsigned budget = FORM_NAMES_CELLS;
    uint64_t names = form_names(expr, &budget, 0);
    var_mask hit = 0;
    for (var_mask m = mask; m; m &= m - 1) {
        unsigned k = (unsigned)__builtin_ctzll(m);
        if (names & name_bit(ids[k]))
            hit |= (var_mask)1 << k;
    }
    return hit;
}

// The members of mask that expr refers to: that occur in it, quoted or not,
// except in a lambda that has a parameter of that name.
static var_mask contains_reference_bits(unsigned expr, const int64_t *ids,
                                        var_mask mask)
{
    COMPILE_STACK_GUARD(mask);
    var_mask hit = 0;
    for (;;) {
        mask &= ~hit;
        if (!expr || !mask)
            return hit;
        if (IS_ATOM(expr))
            return hit | id_bits(CELL_ID(expr), ids, mask);
        if (!IS_PAIR(expr))
            return hit;
        if (IS_KEYWORD(car(expr), ctx.kw_lambda)) {
            unsigned params = cadr(expr);
            if (IS_ATOM(params))
                mask &= ~id_bits(CELL_ID(params), ids, mask);
            else if (IS_PAIR(params))
                mask &= ~formals_bind_bits(params, ids, mask);
            expr = cddr(expr);
            continue;
        }
        var_mask open = mentions_bits(car(expr), ids, mask);
        if (open)
            hit |= contains_reference_bits(car(expr), ids, open);
        expr = cdr(expr);
    }
}

static bool contains_reference(unsigned expr, int64_t var_id)
{
    return contains_reference_bits(expr, &var_id, 1) != 0;
}

// The members of mask named by a let-style binding list ((var init ...) ...).
static var_mask binding_names_bits(unsigned bindings, const int64_t *ids,
                                   var_mask mask)
{
    var_mask hit = 0;
    for (unsigned b = bindings; IS_PAIR(b); b = cdr(b)) {
        unsigned binding = car(b);
        if (IS_PAIR(binding) && IS_ATOM(car(binding)))
            hit |= id_bits(CELL_ID(car(binding)), ids, mask);
    }
    return hit;
}

static var_mask binding_inits_capture(unsigned bindings, const int64_t *ids,
                                      var_mask mask, unsigned env);

// What the steps, test, results and commands of a well-formed do capture.
static var_mask do_loop_captures(unsigned expr, const int64_t *ids,
                                 var_mask mask, unsigned env)
{
    var_mask hit = 0;
    for (unsigned b = cadr(expr); IS_PAIR(b); b = cdr(b))
        hit |= body_captures(cddr(car(b)), ids, mask & ~hit, env);
    return hit | body_captures(cddr(expr), ids, mask & ~hit, env);
}

// What the head of a form means to the walks below, TOK_ERROR for a core form.
// They take a core form's name to mean it, although it can be rebound: the
// answer is a prediction, and the question comes up for every form.
static unsigned walked_head_binding(int64_t id, unsigned env)
{
    return atom_core_form(id) ? TOK_ERROR : lookup_silent(id, env);
}

// The members of mask that evaluating the form expr might capture in a
// closure it creates. A reference by itself is not a capture.
static var_mask form_captures(unsigned expr, const int64_t *ids,
                              var_mask mask, unsigned env)
{
    COMPILE_STACK_GUARD(mask); // the unit is discarded; any answer will do
    if (!mask || !IS_PAIR(expr))
        return 0;
    mask = mentions_bits(expr, ids, mask);
    if (!mask)
        return 0;
    unsigned head = car(expr);
    if (!IS_ATOM(head)) {
        unsigned formals = 0, fn_body = 0;
        if (inlined_lambda_application(expr, env, &formals, &fn_body)) {
            var_mask hit = body_captures(cdr(expr), ids, mask, env);
            var_mask rest =
                mask & ~hit & ~formals_bind_bits(formals, ids, mask);
            return hit | body_captures(fn_body, ids, rest, env);
        }
        var_mask hit = form_captures(head, ids, mask, env);
        return hit | body_captures(cdr(expr), ids, mask & ~hit, env);
    }

    int64_t head_id = CELL_ID(head);
    int64_t kw = kw_canon(head_id);
    unsigned binding = walked_head_binding(head_id, env);
    bool unbound = binding == TOK_ERROR;
    bool syntax = !unbound && IS_SYNTAX(binding);
    if (kw == ctx.kw_quote)
        return 0;
    // A nested lambda captures a variable if its body refers to the outer
    // binding. Check the full lambda form so shadowing parameters are
    // handled by contains_reference.
    if (kw == ctx.kw_lambda)
        return contains_reference_bits(expr, ids, mask);
    // (define (name . formals) body ...) builds a closure without a
    // literal lambda; treat it as (lambda formals body ...).
    if (kw == ctx.kw_define && IS_PAIR(cdr(expr)) && IS_PAIR(cadr(expr)))
        return contains_reference_bits(
            cddr(expr), ids,
            mask & ~formals_bind_bits(cdr(cadr(expr)), ids, mask));

    // The let family, built in or the standard library's macros. A plain
    // let or let* is an inlined lambda application, letrec builds no
    // closure of its own, and a named let closes over its body only.
    if (IS_PAIR(cdr(expr)) &&
        (kw == ctx.kw_let || kw == ctx.kw_letstar || kw == ctx.kw_letrec)) {
        unsigned second = cadr(expr);
        if (kw == ctx.kw_let && IS_ATOM(second)) {
            if (!IS_PAIR(cddr(expr)))
                return 0;
            unsigned bindings = caddr(expr);
            var_mask hit = binding_inits_capture(bindings, ids, mask, env);
            // The loop rebinds its name and its variables.
            var_mask rest = mask & ~hit &
                            ~id_bits(CELL_ID(second), ids, mask) &
                            ~binding_names_bits(bindings, ids, mask);
            if (named_let_stays_in_place(expr, env))
                return hit | body_captures(cdddr(expr), ids, rest, env);
            return hit | contains_reference_bits(cdddr(expr), ids, rest);
        }
        var_mask hit = binding_inits_capture(second, ids, mask, env);
        return hit | body_captures(cddr(expr), ids, mask & ~hit, env);
    }
    // (do ((var init step ...) ...) (test expr ...) command ...): the inits
    // run outside the loop's closure, if it is one, everything else inside.
    if ((unbound || syntax) && head_id == do_keyword_id() &&
        IS_PAIR(cdr(expr))) {
        unsigned bindings = cadr(expr);
        var_mask hit = binding_inits_capture(bindings, ids, mask, env);
        var_mask rest =
            mask & ~hit & ~binding_names_bits(bindings, ids, mask);
        if (do_stays_in_place(expr, env))
            return hit | do_loop_captures(expr, ids, rest, env);
        for (unsigned b = bindings; IS_PAIR(b); b = cdr(b))
            if (IS_PAIR(car(b)) && IS_PAIR(cdr(car(b))))
                hit |= contains_reference_bits(cddr(car(b)), ids,
                                               rest & ~hit);
        return hit | contains_reference_bits(cddr(expr), ids, rest & ~hit);
    }
    // Any other syntax-rules macro: a use that does not mention a variable
    // cannot capture it, and one whose templates make no closure is walked
    // like a call.
    if (syntax && syntax_template_scan(binding, SCAN_CLOSURE, NULL, 0))
        return contains_reference_bits(cdr(expr), ids, mask);
    return body_captures(cdr(expr), ids, mask, env);
}

// The initializers of a let-style binding list ((var init ...) ...).
static var_mask binding_inits_capture(unsigned bindings, const int64_t *ids,
                                      var_mask mask, unsigned env)
{
    var_mask hit = 0;
    for (unsigned b = bindings; IS_PAIR(b) && hit != mask; b = cdr(b)) {
        unsigned binding = car(b);
        if (IS_PAIR(binding) && IS_PAIR(cdr(binding)))
            hit |= form_captures(cadr(binding), ids, mask & ~hit, env);
    }
    return hit;
}

// The same over a list of forms - a body, or an application's operands. The
// spine is walked with a loop rather than by recursing on the cdr, which
// cost one C frame per element: a lambda with a long flat body, or a macro
// that expands to one, overflowed the C stack. Only the forms recurse, so
// depth follows nesting rather than length.
static var_mask body_captures(unsigned body, const int64_t *ids,
                              var_mask mask, unsigned env)
{
    var_mask hit = 0;
    for (unsigned e = body; IS_PAIR(e) && hit != mask; e = cdr(e))
        hit |= form_captures(car(e), ids, mask & ~hit, env);
    return hit;
}

// The members of mask that body (a list of forms) might assign: a
// (set! var ...) anywhere in it, shadowed or not, or a use of a syntax-rules
// macro that mentions the variable and whose templates contain set!.
static var_mask assigned_in_body(unsigned body, const int64_t *ids,
                                 var_mask mask, unsigned env)
{
    COMPILE_STACK_GUARD(mask);
    var_mask hit = 0;
    for (unsigned e = body; IS_PAIR(e) && hit != mask; e = cdr(e)) {
        unsigned expr = car(e);
        if (!IS_PAIR(expr))
            continue;
        var_mask open = mentions_bits(expr, ids, mask & ~hit);
        if (!open)
            continue;
        unsigned head = car(expr);
        if (IS_ATOM(head)) {
            int form = atom_core_form(CELL_ID(head));
            unsigned binding = walked_head_binding(CELL_ID(head), env);
            if (form == CF_QUOTE)
                continue;
            if (form == CF_SET && IS_PAIR(cdr(expr)) && IS_ATOM(cadr(expr)))
                hit |= id_bits(CELL_ID(cadr(expr)), ids, open);
            else if (binding != TOK_ERROR && IS_SYNTAX(binding) &&
                     syntax_template_scan(binding, SCAN_ASSIGN, NULL, 0))
                hit |= contains_reference_bits(cdr(expr), ids, open);
            open &= ~hit;
        }
        hit |= assigned_in_body(expr, ids, open, env);
    }
    return hit;
}

// The members of ids[0..n) that a closure made in body (a list of forms)
// might capture, or - when assignments is set - that body might also
// assign: the ones that cannot live in a stack slot. See above for why this
// is a prediction.
static var_mask stack_unsafe_bits(unsigned body, const int64_t *ids,
                                  unsigned n, bool assignments, unsigned env)
{
    var_mask mask = var_mask_all(n);
    var_mask hit = body_captures(body, ids, mask, env);
    if (assignments && hit != mask)
        hit |= assigned_in_body(body, ids, mask & ~hit, env);
    return hit;
}

// ============================================================================
// Loops compiled in place
// ============================================================================
//
// A named let, a do, or a letrec of one lambda whose body calls it, is by
// definition a closure that is called and calls itself. When its name is
// only ever called, in tail position of its body and with the right number
// of arguments, it is a loop: inside a stack-local body its variables take
// let slots, its body is compiled where it stands, and a call to it assigns
// the slots and jumps back (compile_loop_in_place, compile_loop_call). The
// variables around it then need not be captured, and stay in slots too.
//
// This too is predicted from the source, for the walks above, and checked
// against the code emitted.

// The verdicts on the loops of the unit being compiled, by the cell of the
// form. Every walk of an enclosing form asks again, so without this the work
// would multiply with each level of nesting. The environment a verdict was
// reached in is not recorded: that of an enclosing form can differ in what a
// macro's name means, but a wrong verdict here only costs a recompilation.
#define LOOP_VERDICTS 1024
static struct {
    unsigned form;
    bool in_place;
    uint64_t stamp;
} loop_verdicts[LOOP_VERDICTS];

static bool known_loop_verdict(unsigned form, bool *in_place)
{
    unsigned slot = form % LOOP_VERDICTS;
    if (loop_verdicts[slot].form != form ||
        loop_verdicts[slot].stamp != known_forms_stamp())
        return false;
    *in_place = loop_verdicts[slot].in_place;
    return true;
}

static bool note_loop_verdict(unsigned form, bool in_place)
{
    unsigned slot = form % LOOP_VERDICTS;
    loop_verdicts[slot].form = form;
    loop_verdicts[slot].in_place = in_place;
    loop_verdicts[slot].stamp = known_forms_stamp();
    return in_place;
}

// Does expr, itself in tail position of the loop's body or not, use the
// loop's name in any way but calling it from tail position? Unknown macros
// are given the benefit of the doubt.
static bool loop_name_escapes(unsigned expr, int64_t name, bool tail,
                              unsigned env);

// The same for a body, whose last form is in tail position if it is.
static bool loop_name_escapes_body(unsigned body, int64_t name, bool tail,
                                   unsigned env)
{
    for (unsigned e = body; e; e = cdr(e)) {
        if (!IS_PAIR(e))
            return contains_reference(e, name);
        if (loop_name_escapes(car(e), name, tail && !cdr(e), env))
            return true;
    }
    return false;
}

static bool loop_name_escapes_inits(unsigned bindings, int64_t name,
                                    unsigned env)
{
    for (unsigned b = bindings; IS_PAIR(b); b = cdr(b))
        if (IS_PAIR(car(b)) &&
            loop_name_escapes_body(cdr(car(b)), name, false, env))
            return true;
    return false;
}

static bool loop_name_escapes(unsigned expr, int64_t name, bool tail,
                              unsigned env)
{
    COMPILE_STACK_GUARD(true);
    if (!mentions_bits(expr, &name, 1))
        return false;
    if (!IS_PAIR(expr))
        return true;
    unsigned head = car(expr), args = cdr(expr);
    if (!IS_ATOM(head)) {
        unsigned formals = 0, fn_body = 0;
        if (!inlined_lambda_application(expr, env, &formals, &fn_body))
            return loop_name_escapes_body(expr, name, false, env);
        return loop_name_escapes_body(args, name, false, env) ||
               (!formals_bind(formals, name) &&
                loop_name_escapes_body(fn_body, name, tail, env));
    }

    int64_t head_id = CELL_ID(head);
    if (head_id == name)
        return !tail || loop_name_escapes_body(args, name, false, env);
    unsigned binding = lookup_silent(head_id, env);
    bool syntax = binding != TOK_ERROR && IS_SYNTAX(binding);
    if ((binding != TOK_ERROR && !syntax) || !IS_PAIR(args))
        return loop_name_escapes_body(args, name, false, env);

    int64_t kw = kw_canon(head_id);
    if (kw == ctx.kw_quote)
        return false;
    if (kw == ctx.kw_lambda || kw == ctx.kw_define)
        return contains_reference(expr, name);
    if (kw == ctx.kw_begin || kw == ctx.kw_and || kw == ctx.kw_or)
        return loop_name_escapes_body(args, name, tail, env);
    if (kw == ctx.kw_if)
        return loop_name_escapes(car(args), name, false, env) ||
               !IS_PAIR(cdr(args)) ||
               loop_name_escapes(cadr(args), name, tail, env) ||
               loop_name_escapes_body(cddr(args), name, tail, env);
    if (kw == ctx.kw_cond) {
        for (unsigned c = args; IS_PAIR(c); c = cdr(c)) {
            if (!IS_PAIR(car(c)))
                return true;
            if (loop_name_escapes(car(car(c)), name, false, env) ||
                loop_name_escapes_body(cdr(car(c)), name, tail, env))
                return true;
        }
        return false;
    }
    if (kw == ctx.kw_let || kw == ctx.kw_letstar || kw == ctx.kw_letrec) {
        if (!IS_PAIR(cdr(args)))
            return true;
        if (kw == ctx.kw_let && IS_ATOM(car(args))) {
            // From an inner loop's body, only if that is in place itself.
            unsigned bindings = cadr(args), body = cddr(args);
            if (loop_name_escapes_inits(bindings, name, env))
                return true;
            if ((int64_t)CELL_ID(car(args)) == name ||
                binding_names_bits(bindings, &name, 1) ||
                !contains_reference(body, name))
                return false;
            return loop_name_escapes_body(body, name, tail, env) ||
                   !named_let_stays_in_place(expr, env);
        }
        return loop_name_escapes_inits(car(args), name, env) ||
               (!binding_names_bits(car(args), &name, 1) &&
                loop_name_escapes_body(cdr(args), name, tail, env));
    }
    if (head_id == do_keyword_id()) {
        if (!IS_PAIR(cdr(args)) || !IS_PAIR(cadr(args)))
            return true;
        if (loop_name_escapes_inits(car(args), name, env))
            return true;
        if (binding_names_bits(car(args), &name, 1))
            return false;
        return loop_name_escapes(car(cadr(args)), name, false, env) ||
               loop_name_escapes_body(cddr(args), name, false, env) ||
               loop_name_escapes_body(cdr(cadr(args)), name, tail, env) ||
               (contains_reference(cdr(cadr(args)), name) &&
                !do_stays_in_place(expr, env));
    }
    if (syntax && is_stdlib_conditional(head_id)) {
        if (loop_name_escapes(car(args), name, false, env))
            return true;
        if (kw_canon(head_id) != intern("case"))
            return loop_name_escapes_body(cdr(args), name, tail, env);
        for (unsigned c = cdr(args); IS_PAIR(c); c = cdr(c))
            if (!IS_PAIR(car(c)) ||
                loop_name_escapes_body(cdr(car(c)), name, tail, env))
                return true;
        return false;
    }
    return syntax ? false : loop_name_escapes_body(args, name, false, env);
}

// Can body, with the loop's n variables ids, be compiled in place, going by
// its definitions and by what it captures or assigns?
static bool loop_body_stays_in_place(unsigned body, unsigned env)
{
    return IS_PAIR(body) && !body_has_define_syntax(body, env);
}

static bool loop_stays_in_place(int64_t name, const int64_t *ids, unsigned n,
                                unsigned body, unsigned env)
{
    return loop_body_stays_in_place(body, env) &&
           (id_bits(name, ids, var_mask_all(n)) != 0 ||
            !loop_name_escapes_body(body, name, true, env)) &&
           !stack_unsafe_bits(body, ids, n, true, env);
}

// The variables of a let-style binding list into ids[VAR_MASK_BITS]; false
// if there are more, or it is something else.
static bool loop_binding_ids(unsigned bindings, int64_t *ids, unsigned *n)
{
    for (*n = 0; bindings; bindings = cdr(bindings)) {
        if (!IS_PAIR(bindings) || !IS_PAIR(car(bindings)) ||
            !IS_ATOM(car(car(bindings))) || !IS_PAIR(cdr(car(bindings))) ||
            *n == VAR_MASK_BITS)
            return false;
        ids[(*n)++] = CELL_ID(car(car(bindings)));
    }
    return true;
}

// expr is (let name . rest) with name an identifier.
static bool named_let_stays_in_place(unsigned expr, unsigned env)
{
    COMPILE_STACK_GUARD(false);
    bool known;
    if (known_loop_verdict(expr, &known))
        return known;
    int64_t ids[VAR_MASK_BITS];
    unsigned n;
    return note_loop_verdict(
        expr, IS_PAIR(cddr(expr)) && loop_binding_ids(caddr(expr), ids, &n) &&
                  loop_stays_in_place(CELL_ID(cadr(expr)), ids, n, cdddr(expr),
                                      env));
}

// expr is (do . rest). Its name is out of the program's reach.
static bool do_stays_in_place(unsigned expr, unsigned env)
{
    COMPILE_STACK_GUARD(false);
    bool known;
    if (known_loop_verdict(expr, &known))
        return known;
    int64_t ids[VAR_MASK_BITS];
    unsigned n;
    if (!IS_PAIR(cdr(expr)) ||
        !loop_binding_ids(cadr(expr), ids, &n) || !IS_PAIR(cddr(expr)) ||
        !IS_PAIR(caddr(expr)) ||
        !loop_body_stays_in_place(cddr(expr), env))
        return false;
    var_mask all = var_mask_all(n);
    var_mask hit = do_loop_captures(expr, ids, all, env);
    for (unsigned b = cadr(expr); b && !hit; b = cdr(b))
        hit = assigned_in_body(cddr(car(b)), ids, all, env);
    if (!hit)
        hit = assigned_in_body(cddr(expr), ids, all, env);
    return note_loop_verdict(expr, !hit);
}

// ============================================================================
// Compiler Forward Declarations
// ============================================================================

static compile_result compile_expr_internal(unsigned expr, compile_ctx *cctx);
static compile_result compile_if(unsigned expr, compile_ctx *cctx);
static compile_result compile_lambda(unsigned expr, compile_ctx *cctx);
static compile_result compile_begin(unsigned exprs, compile_ctx *cctx);
static compile_result compile_body(unsigned body, compile_ctx *cctx);
static compile_result compile_let(unsigned expr, compile_ctx *cctx);
static compile_result compile_letstar(unsigned expr, compile_ctx *cctx);
static compile_result compile_letrec(unsigned expr, compile_ctx *cctx);
static compile_result compile_and_or(unsigned expr, compile_ctx *cctx,
                                     bool is_and);
static compile_result compile_cond(unsigned expr, compile_ctx *cctx);
static compile_result compile_cond_expand(unsigned expr, compile_ctx *cctx);
static compile_result compile_define(unsigned expr, compile_ctx *cctx);
static compile_result compile_set(unsigned expr, compile_ctx *cctx);
static compile_result compile_call(unsigned expr, compile_ctx *cctx);
static compile_result compile_quasiquote(unsigned expr, compile_ctx *cctx);

// ============================================================================
// Constant Folding Helpers
// ============================================================================

// Pure, and never returns a fresh mutable object (cons, list, append and the
// string constructors are excluded: a folded constant would be shared by
// every evaluation of the call). See PRIM_FOLDABLE in primitive_table.c.
static bool is_foldable_primitive(int64_t prim_id)
{
    return primitive_has_flag(prim_id, PRIM_FOLDABLE);
}

// ============================================================================
// Compiler Context
// ============================================================================

static bool compile_base_is_immutable(unsigned env)
{
    if (!env_chain_acyclic(env))
        return false;
    while (IS_PAIR(env)) {
        if (!environment_is_immutable(env))
            return false;
        env = cdr(env);
    }
    return env == 0;
}

static compile_ctx *cctx_new(compile_ctx *parent, unsigned env)
{
    compile_ctx *cctx = checked_calloc_array(1, sizeof(compile_ctx));
    if (!cctx) {
        show_error("compile: out of memory allocating context");
        return NULL;
    }
    cctx->code = code_new();
    if (!cctx->code) {
        free(cctx);
        show_error("compile: out of memory allocating code object");
        return NULL;
    }
    cctx->parent = parent;
    cctx->env = env;
    cctx->immutable_base = parent ? parent->immutable_base
                                  : compile_base_is_immutable(env);
    cctx->tail_levels = 0;
    cctx->loop_var_id = -1;
    cctx->num_locals = -1;
    // Inherit known_lambdas from parent (they're still in scope)
    cctx->known_lambdas = parent ? parent->known_lambdas : 0;
    cctx->macro_expansion_depth = parent ? parent->macro_expansion_depth : 0;
    // Protect env, known_lambdas, body_names and loop_params so they're
    // updated if GC runs. loop_params matters as much as the other two: compile_lambda
    // copies it into the nested context for the loop optimization, and
    // compile_call later walks it to decide which parameters a self tail call
    // should SET. Compiling a lambda body allocates freely, so a stale
    // loop_params yields SETs against the wrong symbols and the "loop" never
    // advances - an infinite loop rather than a wrong answer.
    gc_protect(&cctx->env);
    gc_protect(&cctx->known_lambdas);
    gc_protect(&cctx->body_names);
    gc_protect(&cctx->loop_params);
    return cctx;
}

static void cctx_free(compile_ctx *cctx)
{
    // Unprotect env, known_lambdas, body_names and loop_params from cctx_new
    gc_unprotect(4);
    // Note: code is transferred out, not freed here
    code_release_const_index(cctx->code);
    free(cctx->let_bindings);
    free(cctx->let_scope_bans);
    free(cctx);
}

// ============================================================================
// Helper: Emit with operand
// ============================================================================

static void emit(compile_ctx *cctx, unsigned op)
{
    code_emit(cctx->code, op);
}

static void emit2(compile_ctx *cctx, unsigned op, unsigned arg)
{
    code_emit(cctx->code, op);
    code_emit(cctx->code, arg);
}

static void emit3(compile_ctx *cctx, unsigned op, unsigned arg1, unsigned arg2)
{
    code_emit(cctx->code, op);
    code_emit(cctx->code, arg1);
    code_emit(cctx->code, arg2);
}

static void emit4(compile_ctx *cctx, unsigned op, unsigned arg1, unsigned arg2,
                  unsigned arg3)
{
    code_emit(cctx->code, op);
    code_emit(cctx->code, arg1);
    code_emit(cctx->code, arg2);
    code_emit(cctx->code, arg3);
}

#define IC_UNCACHED 0xFFFFFFFF

// Track env frame depth for loop optimization safety
static void emit_pushenv(compile_ctx *cctx)
{
    code_emit(cctx->code, OP_PUSHENV);
    cctx->env_depth++;
}

// Push a frame that binds names, a list of count identifiers, to the count
// values on top of the stack, in the order they were pushed. Unlike a frame
// that DEFINE adds names to, one that is complete from the start leaves what
// is known about bindings (env_note_binding_cached) valid.
static void emit_bindenv(compile_ctx *cctx, unsigned names, unsigned count)
{
    for (unsigned n = names; n; n = cdr(n))
        note_binder(car(n));
    emit3(cctx, OP_BINDENV, code_add_const(cctx->code, names), count);
    cctx->env_depth++;
}

// The names in a list of (name value) bindings.
static unsigned binding_names(unsigned bindings)
{
    GC_GUARD;
    unsigned head = 0, tail = 0;
    gc_protect(&bindings);
    gc_protect(&head);
    gc_protect(&tail);
    for (; bindings; bindings = cdr(bindings))
        list_append(&head, &tail, car(car(bindings)));
    return head;
}

static void emit_popenv(compile_ctx *cctx)
{
    code_emit(cctx->code, OP_POPENV);
    if (cctx->env_depth > 0)
        cctx->env_depth--;
}

// Emit a jump instruction, return position to patch
static unsigned emit_jump(compile_ctx *cctx, unsigned op)
{
    code_emit(cctx->code, op);
    unsigned pos = code_current_pos(cctx->code);
    code_emit(cctx->code, 0); // Placeholder
    return pos;
}

static void patch_jump(compile_ctx *cctx, unsigned pos)
{
    code_patch(cctx->code, pos, code_current_pos(cctx->code));
}

// Forward declarations for template helpers
static unsigned collect_template_free_vars(unsigned tmpl, unsigned pattern_vars,
                                           unsigned collected, int64_t ellipsis,
                                           unsigned env);
static unsigned rename_template_vars(unsigned tmpl, unsigned rename_map);

static unsigned add_template_bound_var(unsigned pattern_vars, unsigned var)
{
    if (!IS_ATOM(var))
        return pattern_vars;

    GC_GUARD;
    gc_protect(&pattern_vars);
    gc_protect(&var);
    return alloc_cons(var, pattern_vars);
}

static bool template_id_bound(unsigned pattern_vars, int64_t id)
{
    for (unsigned p = pattern_vars; p; p = cdr(p)) {
        if (IS_ATOM(car(p)) && CELL_ID(car(p)) == id)
            return true;
    }
    return false;
}

static bool template_keyword_bound_as_value(int64_t id, unsigned env)
{
    if (!is_special_form(id))
        return false;
    unsigned value = lookup_silent(id, env);
    return value != TOK_ERROR && !IS_SYNTAX(value) && !IS_MACRO(value);
}

static unsigned add_template_lambda_bounds(unsigned pattern_vars,
                                           unsigned params)
{
    GC_GUARD;
    gc_protect(&pattern_vars);
    gc_protect(&params);

    unsigned p = params;
    gc_protect(&p);
    for (; p; p = IS_PAIR(p) ? cdr(p) : 0) {
        unsigned param = IS_PAIR(p) ? car(p) : p;
        pattern_vars = add_template_bound_var(pattern_vars, param);
        if (!IS_PAIR(p))
            break;
    }
    gc_unprotect(1);

    return pattern_vars;
}

static unsigned add_template_let_bounds(unsigned pattern_vars,
                                        unsigned binding_list)
{
    GC_GUARD;
    gc_protect(&pattern_vars);
    gc_protect(&binding_list);

    unsigned bl = binding_list;
    gc_protect(&bl);
    for (; IS_PAIR(bl); bl = cdr(bl)) {
        unsigned binding = car(bl);
        if (let_binding_has_value(binding))
            pattern_vars = add_template_bound_var(pattern_vars, car(binding));
    }
    gc_unprotect(1);

    return pattern_vars;
}

static unsigned add_template_syntax_bounds(unsigned pattern_vars,
                                           unsigned bindings)
{
    GC_GUARD;
    gc_protect(&pattern_vars);
    gc_protect(&bindings);

    unsigned b = bindings;
    gc_protect(&b);
    for (; IS_PAIR(b); b = cdr(b)) {
        unsigned binding = car(b);
        if (IS_PAIR(binding))
            pattern_vars = add_template_bound_var(pattern_vars, car(binding));
    }
    gc_unprotect(1);

    return pattern_vars;
}

static unsigned collect_template_free_vars_let(unsigned tmpl,
                                               unsigned pattern_vars,
                                               unsigned collected,
                                               int64_t ellipsis,
                                               bool is_letstar,
                                               bool is_letrec,
                                               unsigned env)
{
    unsigned binding_list = cadr(tmpl);
    unsigned body = cddr(tmpl);

    GC_GUARD;
    gc_protect(&binding_list);
    gc_protect(&body);
    gc_protect(&pattern_vars);
    gc_protect(&collected);

    if (!proper_list_silent(binding_list))
        return collect_template_free_vars(body, pattern_vars, collected,
                                          ellipsis, env);

    unsigned body_vars = pattern_vars;
    gc_protect(&body_vars);
    if (is_letrec)
        body_vars = add_template_let_bounds(body_vars, binding_list);

    unsigned bl = binding_list;
    gc_protect(&bl);
    for (; IS_PAIR(bl); bl = cdr(bl)) {
        unsigned binding = car(bl);
        if (!let_binding_has_value(binding))
            continue;

        unsigned val_vars = (is_letstar || is_letrec) ? body_vars : pattern_vars;
        collected =
            collect_template_free_vars(cadr(binding), val_vars, collected,
                                       ellipsis, env);

        if (is_letstar && !is_letrec)
            body_vars = add_template_bound_var(body_vars, car(binding));
    }
    gc_unprotect(1);

    if (!is_letstar && !is_letrec)
        body_vars = add_template_let_bounds(body_vars, binding_list);

    return collect_template_free_vars(body, body_vars, collected, ellipsis,
                                      env);
}

static unsigned collect_template_free_vars_named_let(unsigned tmpl,
                                                     unsigned pattern_vars,
                                                     unsigned collected,
                                                     int64_t ellipsis,
                                                     unsigned env)
{
    unsigned name = cadr(tmpl);
    unsigned binding_list = caddr(tmpl);
    unsigned body = cdddr(tmpl);

    GC_GUARD;
    gc_protect(&name);
    gc_protect(&binding_list);
    gc_protect(&body);
    gc_protect(&pattern_vars);
    gc_protect(&collected);

    if (!proper_list_silent(binding_list))
        return collect_template_free_vars(body, pattern_vars, collected,
                                          ellipsis, env);

    unsigned bl = binding_list;
    gc_protect(&bl);
    for (; IS_PAIR(bl); bl = cdr(bl)) {
        unsigned binding = car(bl);
        if (!let_binding_has_value(binding))
            continue;
        collected = collect_template_free_vars(cadr(binding), pattern_vars,
                                               collected, ellipsis, env);
    }
    gc_unprotect(1);

    unsigned body_vars = add_template_bound_var(pattern_vars, name);
    gc_protect(&body_vars);
    body_vars = add_template_let_bounds(body_vars, binding_list);
    return collect_template_free_vars(body, body_vars, collected, ellipsis,
                                      env);
}

static unsigned collect_template_free_vars_quasiquote(unsigned tmpl,
                                                      unsigned pattern_vars,
                                                      unsigned collected,
                                                      int64_t ellipsis,
                                                      unsigned depth,
                                                      unsigned env)
{
    COMPILE_STACK_GUARD(collected);
    if (!tmpl)
        return collected;

    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&pattern_vars);
    gc_protect(&collected);

    if (IS_PAIR(tmpl)) {
        unsigned head = car(tmpl);
        if (IS_ATOM(head)) {
            int64_t head_id = CELL_ID(head);
            if ((head_id == ctx.kw_unquote ||
                 head_id == ctx.kw_unquote_splicing) &&
                IS_PAIR(cdr(tmpl))) {
                unsigned body = cadr(tmpl);
                if (depth == 1) {
                    return collect_template_free_vars(
                        body, pattern_vars, collected, ellipsis, env);
                }
                return collect_template_free_vars_quasiquote(
                    body, pattern_vars, collected, ellipsis, depth - 1, env);
            }
            if (head_id == ctx.kw_quasiquote && IS_PAIR(cdr(tmpl))) {
                return collect_template_free_vars_quasiquote(
                    cadr(tmpl), pattern_vars, collected, ellipsis, depth + 1,
                    env);
            }
        }

        // A quasiquoted datum can be wide without being deeply nested.
        // Iterate over its ordinary spine and recurse only into elements or
        // the forms whose nesting depth changes quasiquote semantics.
        for (;;) {
            collected = collect_template_free_vars_quasiquote(
                car(tmpl), pattern_vars, collected, ellipsis, depth, env);
            unsigned next = cdr(tmpl);
            if (!IS_PAIR(next))
                return collect_template_free_vars_quasiquote(
                    next, pattern_vars, collected, ellipsis, depth, env);
            if (IS_ATOM(car(next))) {
                int64_t next_id = CELL_ID(car(next));
                if (next_id == ctx.kw_unquote ||
                    next_id == ctx.kw_unquote_splicing ||
                    next_id == ctx.kw_quasiquote)
                    return collect_template_free_vars_quasiquote(
                        next, pattern_vars, collected, ellipsis, depth, env);
            }
            tmpl = next;
        }
    }

    if (IS_VECTOR(tmpl)) {
        unsigned len = vector_len(tmpl);
        for (unsigned i = 0; i < len; i++) {
            unsigned *data = vector_data_ptr(tmpl);
            collected = collect_template_free_vars_quasiquote(
                data[i], pattern_vars, collected, ellipsis, depth, env);
        }
    }

    return collected;
}

// Collect free variables from a syntax-rules template
// pattern_vars: list of pattern variable atoms
// Returns: list of free variable atoms
static unsigned collect_template_free_vars(unsigned tmpl, unsigned pattern_vars,
                                           unsigned collected, int64_t ellipsis,
                                           unsigned env)
{
    COMPILE_STACK_GUARD(collected);
    if (!tmpl)
        return collected;

    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&pattern_vars);
    gc_protect(&collected);

    if (IS_ATOM(tmpl)) {
        int64_t id = CELL_ID(tmpl);
        // Skip if pattern variable, ellipsis, or already collected
        if (id == ellipsis)
            return collected;
        for (unsigned p = pattern_vars; p; p = cdr(p)) {
            if (IS_ATOM(car(p)) && CELL_ID(car(p)) == id)
                return collected;
        }
        for (unsigned c = collected; c; c = cdr(c)) {
            if (IS_ATOM(car(c)) && CELL_ID(car(c)) == id)
                return collected;
        }
        // Core keyword names are still collected here. If they are unbound
        // core syntax, the later definition-site lookup will not alias them;
        // if they are lexically rebound, syntax-rules must preserve that
        // definition-site binding.
        return alloc_cons(tmpl, collected);
    }

    if (IS_PAIR(tmpl)) {
        // Skip quote's contents
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quote &&
            !template_id_bound(pattern_vars, ctx.kw_quote) &&
            !template_keyword_bound_as_value(ctx.kw_quote, env))
            return collected;
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_begin &&
            !template_id_bound(pattern_vars, ctx.kw_begin) &&
            !template_keyword_bound_as_value(ctx.kw_begin, env))
            return collect_template_free_vars(
                cdr(tmpl), pattern_vars, collected, ellipsis, env);
        if (syntax_rules_form_like(tmpl) &&
            !template_id_bound(pattern_vars, ctx.kw_syntax_rules) &&
            !template_keyword_bound_as_value(ctx.kw_syntax_rules, env))
            return collected;
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quasiquote &&
            !template_id_bound(pattern_vars, ctx.kw_quasiquote) &&
            !template_keyword_bound_as_value(ctx.kw_quasiquote, env) &&
            IS_PAIR(cdr(tmpl))) {
            return collect_template_free_vars_quasiquote(
                cadr(tmpl), pattern_vars, collected, ellipsis, 1, env);
        }
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_lambda &&
            !template_id_bound(pattern_vars, ctx.kw_lambda) &&
            !template_keyword_bound_as_value(ctx.kw_lambda, env) &&
            IS_PAIR(cdr(tmpl)) && IS_PAIR(cddr(tmpl))) {
            unsigned body_vars =
                add_template_lambda_bounds(pattern_vars, cadr(tmpl));
            gc_protect(&body_vars);
            return collect_template_free_vars(cddr(tmpl), body_vars,
                                              collected, ellipsis, env);
        }
        if (IS_ATOM(car(tmpl)) &&
            (CELL_ID(car(tmpl)) == ctx.kw_let ||
             CELL_ID(car(tmpl)) == ctx.kw_letstar ||
             CELL_ID(car(tmpl)) == ctx.kw_letrec) &&
            !template_id_bound(pattern_vars, CELL_ID(car(tmpl))) &&
            !template_keyword_bound_as_value(CELL_ID(car(tmpl)), env) &&
            IS_PAIR(cdr(tmpl)) && IS_PAIR(cddr(tmpl))) {
            int64_t head_id = CELL_ID(car(tmpl));
            if (head_id == ctx.kw_let && IS_ATOM(cadr(tmpl))) {
                return collect_template_free_vars_named_let(
                    tmpl, pattern_vars, collected, ellipsis, env);
            }
            return collect_template_free_vars_let(
                tmpl, pattern_vars, collected, ellipsis,
                head_id == ctx.kw_letstar, head_id == ctx.kw_letrec, env);
        }
        if (template_case_form(tmpl)) {
            // A case clause's datum list is quoted data: an alias for a
            // datum such as + would change what the clause matches.
            collected = collect_template_free_vars(car(tmpl), pattern_vars,
                                                   collected, ellipsis, env);
            collected = collect_template_free_vars(cadr(tmpl), pattern_vars,
                                                   collected, ellipsis, env);
            unsigned c = cddr(tmpl);
            gc_protect(&c);
            for (; c; c = cdr(c)) {
                if (IS_PAIR(car(c)))
                    collected = collect_template_free_vars(
                        cdr(car(c)), pattern_vars, collected, ellipsis, env);
            }
            return collected;
        }
        // Templates may contain very wide flat forms.  Their cdr spine is
        // data, not structural nesting, so do not consume a C stack frame for
        // each element while collecting definition-site bindings.
        for (;;) {
            collected = collect_template_free_vars(
                car(tmpl), pattern_vars, collected, ellipsis, env);
            unsigned next = cdr(tmpl);
            if (!IS_PAIR(next))
                return collect_template_free_vars(
                    next, pattern_vars, collected, ellipsis, env);
            if (IS_ATOM(car(next)) &&
                is_special_form(CELL_ID(car(next))))
                return collect_template_free_vars(
                    next, pattern_vars, collected, ellipsis, env);
            tmpl = next;
        }
    }

    // A vector is self-evaluating data; nothing in it refers to a binding.

    return collected;
}

// Renaming a template replaces its free identifiers by the gensyms in a
// rename map, a list of (orig_atom . gensym_atom). How a subtemplate is
// renamed depends on where it sits: in code, inside quasiquoted data at some
// depth, or in code under a let that rebinds quote or quasiquote.
typedef enum {
    RENAME_CODE,
    RENAME_QUASIQUOTED,
    RENAME_SHADOWED_HEADS
} rename_kind;

typedef struct {
    rename_kind kind;
    unsigned depth;           // RENAME_QUASIQUOTED: quasiquote nesting depth
    bool quote_shadowed;      // RENAME_SHADOWED_HEADS
    bool quasiquote_shadowed; // RENAME_SHADOWED_HEADS
} rename_mode;

static const rename_mode rename_as_code = {RENAME_CODE, 0, false, false};
static const rename_mode rename_as_quasiquoted = {RENAME_QUASIQUOTED, 1, false,
                                                  false};

static unsigned rename_template_vars_quasiquote(unsigned tmpl,
                                                unsigned rename_map,
                                                unsigned depth);
static unsigned rename_template_vars_shadowed_heads(unsigned tmpl,
                                                    unsigned rename_map,
                                                    bool quote_shadowed,
                                                    bool quasiquote_shadowed);

static unsigned rename_template_in_mode(unsigned tmpl, unsigned rename_map,
                                        const rename_mode *mode)
{
    switch (mode->kind) {
    case RENAME_QUASIQUOTED:
        return rename_template_vars_quasiquote(tmpl, rename_map, mode->depth);
    case RENAME_SHADOWED_HEADS:
        return rename_template_vars_shadowed_heads(tmpl, rename_map,
                                                   mode->quote_shadowed,
                                                   mode->quasiquote_shadowed);
    default:
        return rename_template_vars(tmpl, rename_map);
    }
}

static unsigned rename_template_atom(unsigned tmpl, unsigned rename_map)
{
    int64_t id = CELL_ID(tmpl);
    for (unsigned m = rename_map; m; m = cdr(m)) {
        unsigned entry = car(m);
        if (IS_ATOM(car(entry)) && CELL_ID(car(entry)) == id)
            return cdr(entry);
    }
    return tmpl;
}

// (head x . rest), rebuilt with x renamed in mode.
static unsigned rename_template_cadr(unsigned tmpl, unsigned rename_map,
                                     const rename_mode *mode)
{
    // The renaming allocates, and tmpl is read after it.
    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&rename_map);
    unsigned new_body = rename_template_in_mode(cadr(tmpl), rename_map, mode);
    if (new_body == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_body);
    unsigned result_tail = alloc_cons(new_body, cddr(tmpl));
    gc_protect(&result_tail);
    return alloc_cons(car(tmpl), result_tail);
}

// True when next, a tail of a list being renamed in mode, has to be renamed
// as a form of its own: its head is a keyword the mode treats specially.
static bool rename_tail_is_form(unsigned next, const rename_mode *mode)
{
    if (!IS_ATOM(car(next)))
        return false;
    int64_t id = CELL_ID(car(next));
    switch (mode->kind) {
    case RENAME_QUASIQUOTED:
        return id == ctx.kw_unquote || id == ctx.kw_unquote_splicing ||
               id == ctx.kw_quasiquote;
    case RENAME_SHADOWED_HEADS:
        return id == ctx.kw_quote || id == ctx.kw_quasiquote ||
               syntax_rules_form_like(next);
    default:
        return is_special_form(id);
    }
}

// Rename each element of the list tmpl in mode, returning tmpl itself when
// nothing changed. Templates may contain very wide flat forms; their cdr
// spine is data, not structural nesting, so iterate over it rather than
// consume a C stack frame per element.
static unsigned rename_template_list(unsigned tmpl, unsigned rename_map,
                                     const rename_mode *mode)
{
    GC_GUARD;
    unsigned original = tmpl;
    unsigned result = 0, result_tail = 0;
    bool changed = false;
    gc_protect(&tmpl);
    gc_protect(&rename_map);
    gc_protect(&original);
    gc_protect(&result);
    gc_protect(&result_tail);
    for (;;) {
        unsigned new_car =
            rename_template_in_mode(car(tmpl), rename_map, mode);
        if (new_car == TOK_ERROR)
            return TOK_ERROR;
        // Compare with the cell as it is now, not the car passed in: a
        // collection in the call moves the original and can hand its old
        // index to the renamed copy, which then looked unchanged and was
        // dropped.
        if (new_car != car(tmpl))
            changed = true;
        gc_protect(&new_car);
        list_append(&result, &result_tail, new_car);
        gc_unprotect(1);

        unsigned next = cdr(tmpl);
        if (!IS_PAIR(next) || rename_tail_is_form(next, mode)) {
            unsigned new_tail = rename_template_in_mode(next, rename_map, mode);
            if (new_tail == TOK_ERROR)
                return TOK_ERROR;
            if (new_tail != cdr(tmpl))
                changed = true;
            if (!changed)
                return original;
            if (new_tail)
                cell_set_cdr(result_tail, new_tail);
            return result;
        }
        tmpl = next;
    }
}

// A vector with each element renamed in mode, or tmpl itself when nothing
// changed.
static unsigned rename_template_vector(unsigned tmpl, unsigned rename_map,
                                       const rename_mode *mode)
{
    GC_GUARD;
    unsigned len = vector_len(tmpl);
    gc_protect(&tmpl);
    gc_protect(&rename_map);
    unsigned new_vec = make_vector(len, 0);
    if (new_vec == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_vec);
    bool changed = false;
    for (unsigned i = 0; i < len; i++) {
        unsigned old_elem = vector_data_ptr(tmpl)[i];
        gc_protect(&old_elem);
        unsigned new_elem = rename_template_in_mode(old_elem, rename_map, mode);
        if (new_elem == TOK_ERROR)
            return TOK_ERROR;
        vector_set_elem(new_vec, i, new_elem);
        if (new_elem != old_elem)
            changed = true;
        gc_unprotect(1);
    }
    return changed ? new_vec : tmpl;
}

// Rename quasiquoted data at the given depth: only unquoted parts are code.
static unsigned rename_template_vars_quasiquote(unsigned tmpl,
                                                unsigned rename_map,
                                                unsigned depth)
{
    if (!tmpl || !rename_map)
        return tmpl;

    rename_mode mode = {RENAME_QUASIQUOTED, depth, false, false};
    if (IS_PAIR(tmpl)) {
        unsigned head = car(tmpl);
        if (IS_ATOM(head) && IS_PAIR(cdr(tmpl))) {
            int64_t head_id = CELL_ID(head);
            if (head_id == ctx.kw_unquote ||
                head_id == ctx.kw_unquote_splicing) {
                rename_mode inner = {RENAME_QUASIQUOTED, depth - 1, false,
                                     false};
                return rename_template_cadr(
                    tmpl, rename_map, depth == 1 ? &rename_as_code : &inner);
            }
            if (head_id == ctx.kw_quasiquote) {
                rename_mode inner = {RENAME_QUASIQUOTED, depth + 1, false,
                                     false};
                return rename_template_cadr(tmpl, rename_map, &inner);
            }
        }
        return rename_template_list(tmpl, rename_map, &mode);
    }

    if (IS_VECTOR(tmpl))
        return rename_template_vector(tmpl, rename_map, &mode);

    return tmpl;
}

static unsigned rename_map_without_id(unsigned rename_map, int64_t id)
{
    if (!rename_map)
        return 0;

    GC_GUARD;
    gc_protect(&rename_map);

    unsigned filtered = 0;
    unsigned tail = 0;
    gc_protect(&filtered);
    gc_protect(&tail);
    bool changed = false;

    unsigned m = rename_map;
    gc_protect(&m);
    for (; m; m = cdr(m)) {
        unsigned entry = car(m);
        if (IS_ATOM(car(entry)) && CELL_ID(car(entry)) == id) {
            changed = true;
            continue;
        }
        list_append(&filtered, &tail, entry);
    }
    gc_unprotect(1);

    return changed ? filtered : rename_map;
}

static unsigned rename_map_without_atom(unsigned rename_map, unsigned var)
{
    if (!IS_ATOM(var))
        return rename_map;
    return rename_map_without_id(rename_map, CELL_ID(var));
}

static unsigned rename_map_without_lambda_bounds(unsigned rename_map,
                                                 unsigned params)
{
    GC_GUARD;
    gc_protect(&rename_map);
    gc_protect(&params);

    unsigned p = params;
    gc_protect(&p);
    for (; p; p = IS_PAIR(p) ? cdr(p) : 0) {
        unsigned param = IS_PAIR(p) ? car(p) : p;
        rename_map = rename_map_without_atom(rename_map, param);
        if (!IS_PAIR(p))
            break;
    }
    gc_unprotect(1);

    return rename_map;
}

static unsigned rename_map_without_let_bounds(unsigned rename_map,
                                              unsigned binding_list)
{
    GC_GUARD;
    gc_protect(&rename_map);
    gc_protect(&binding_list);

    unsigned bl = binding_list;
    gc_protect(&bl);
    for (; IS_PAIR(bl); bl = cdr(bl)) {
        unsigned binding = car(bl);
        if (let_binding_has_value(binding))
            rename_map = rename_map_without_atom(rename_map, car(binding));
    }
    gc_unprotect(1);

    return rename_map;
}

static unsigned rename_template_vars_lambda(unsigned tmpl, unsigned rename_map)
{
    unsigned keyword = car(tmpl);
    unsigned params = cadr(tmpl);
    unsigned body = cddr(tmpl);

    // tmpl is returned as-is when nothing below it changed, and everything
    // below it allocates, so tmpl needs rooting as much as its parts do.
    // Returning a stale index here hands the caller a cell that has since
    // been reused - which silently corrupts the stored macro template.
    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&keyword);
    gc_protect(&params);
    gc_protect(&body);
    gc_protect(&rename_map);

    unsigned body_map = rename_map_without_lambda_bounds(rename_map, params);
    gc_protect(&body_map);
    unsigned new_body = rename_template_vars(body, body_map);
    if (new_body == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_body);

    if (new_body == body)
        return tmpl;
    unsigned result_tail = alloc_cons(params, new_body);
    gc_protect(&result_tail);
    return alloc_cons(keyword, result_tail);
}

// Rename the inits of a let-style binding list under *map, setting *changed
// if any init changed. With sequential (let*), each variable is removed from
// *map, for the inits after it, once its own init is renamed. map must point
// at a rooted variable.
static unsigned rename_let_bindings(unsigned binding_list, unsigned *map,
                                    bool sequential, bool *changed)
{
    GC_GUARD;
    gc_protect(&binding_list);
    unsigned new_bindings = 0;
    unsigned new_tail = 0;
    gc_protect(&new_bindings);
    gc_protect(&new_tail);

    unsigned bl = binding_list;
    gc_protect(&bl);
    for (; IS_PAIR(bl); bl = cdr(bl)) {
        unsigned binding = car(bl);
        if (!let_binding_has_value(binding)) {
            list_append(&new_bindings, &new_tail, binding);
            continue;
        }

        unsigned var = car(binding);
        unsigned val = cadr(binding);
        gc_protect(&var);
        gc_protect(&val);
        unsigned new_val = rename_template_vars(val, *map);
        if (new_val == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&new_val);
        unsigned bind_tail = alloc_cons(new_val, 0);
        gc_protect(&bind_tail);
        unsigned new_binding = alloc_cons(var, bind_tail);
        gc_protect(&new_binding);
        list_append(&new_bindings, &new_tail, new_binding);
        if (new_val != val)
            *changed = true;
        gc_unprotect(5);

        if (sequential)
            *map = rename_map_without_atom(*map, var);
    }
    return new_bindings;
}

static unsigned rename_template_vars_let(unsigned tmpl, unsigned rename_map,
                                         bool is_letstar, bool is_letrec)
{
    unsigned keyword = car(tmpl);
    unsigned binding_list = cadr(tmpl);
    unsigned body = cddr(tmpl);

    // Same as rename_template_vars_lambda: several paths return tmpl
    // unchanged after allocating.
    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&keyword);
    gc_protect(&binding_list);
    gc_protect(&body);
    gc_protect(&rename_map);

    if (!proper_list_silent(binding_list))
        return tmpl;

    // let*'s and letrec's inits see (some of) the bindings: they use, and
    // let* updates, body_map.
    unsigned body_map = rename_map;
    gc_protect(&body_map);
    if (is_letrec)
        body_map = rename_map_without_let_bounds(body_map, binding_list);

    bool changed = false;
    unsigned new_bindings = rename_let_bindings(
        binding_list, (is_letstar || is_letrec) ? &body_map : &rename_map,
        is_letstar && !is_letrec, &changed);
    if (new_bindings == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_bindings);

    if (!is_letstar && !is_letrec)
        body_map = rename_map_without_let_bounds(body_map, binding_list);

    unsigned new_body;
    bool quote_shadowed = binding_list_binds_id(binding_list, ctx.kw_quote);
    bool quasiquote_shadowed =
        binding_list_binds_id(binding_list, ctx.kw_quasiquote);
    if (quote_shadowed || quasiquote_shadowed) {
        new_body = rename_template_vars_shadowed_heads(
            body, body_map, quote_shadowed, quasiquote_shadowed);
    }
    else
        new_body = rename_template_vars(body, body_map);
    if (new_body == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_body);
    if (new_body != body)
        changed = true;

    if (!changed)
        return tmpl;
    unsigned result_tail = alloc_cons(new_bindings, new_body);
    gc_protect(&result_tail);
    return alloc_cons(keyword, result_tail);
}

static unsigned rename_template_vars_named_let(unsigned tmpl,
                                               unsigned rename_map)
{
    unsigned keyword = car(tmpl);
    unsigned name = cadr(tmpl);
    unsigned binding_list = caddr(tmpl);
    unsigned body = cdddr(tmpl);

    // Same as rename_template_vars_lambda: several paths return tmpl
    // unchanged after allocating.
    GC_GUARD;
    gc_protect(&tmpl);
    gc_protect(&keyword);
    gc_protect(&name);
    gc_protect(&binding_list);
    gc_protect(&body);
    gc_protect(&rename_map);

    if (!proper_list_silent(binding_list))
        return tmpl;

    bool changed = false;
    unsigned new_bindings =
        rename_let_bindings(binding_list, &rename_map, false, &changed);
    if (new_bindings == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_bindings);

    unsigned body_map = rename_map_without_atom(rename_map, name);
    gc_protect(&body_map);
    body_map = rename_map_without_let_bounds(body_map, binding_list);

    unsigned new_body = rename_template_vars(body, body_map);
    if (new_body == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&new_body);
    if (new_body != body)
        changed = true;

    if (!changed)
        return tmpl;
    unsigned body_tail = alloc_cons(new_bindings, new_body);
    gc_protect(&body_tail);
    unsigned name_tail = alloc_cons(name, body_tail);
    gc_protect(&name_tail);
    return alloc_cons(keyword, name_tail);
}

static unsigned rename_template_vars(unsigned tmpl, unsigned rename_map)
{
    COMPILE_STACK_GUARD(tmpl);
    if (!tmpl || !rename_map)
        return tmpl;

    if (IS_ATOM(tmpl))
        return rename_template_atom(tmpl, rename_map);

    if (IS_PAIR(tmpl)) {
        bool head_is_alias = false;
        if (IS_ATOM(car(tmpl)))
            head_is_alias =
                assoc_list_has_atom_key_id(rename_map, CELL_ID(car(tmpl)));
        // Skip quote's contents
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quote &&
            !head_is_alias)
            return tmpl;
        if (syntax_rules_form_like(tmpl) && !head_is_alias)
            return tmpl;
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quasiquote &&
            IS_PAIR(cdr(tmpl)) && !head_is_alias)
            return rename_template_cadr(tmpl, rename_map,
                                        &rename_as_quasiquoted);
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_lambda &&
            IS_PAIR(cdr(tmpl)) && IS_PAIR(cddr(tmpl)) && !head_is_alias) {
            return rename_template_vars_lambda(tmpl, rename_map);
        }
        if (IS_ATOM(car(tmpl)) &&
            (CELL_ID(car(tmpl)) == ctx.kw_let ||
             CELL_ID(car(tmpl)) == ctx.kw_letstar ||
             CELL_ID(car(tmpl)) == ctx.kw_letrec) &&
            IS_PAIR(cdr(tmpl)) && IS_PAIR(cddr(tmpl)) && !head_is_alias) {
            int64_t head_id = CELL_ID(car(tmpl));
            if (head_id == ctx.kw_let && IS_ATOM(cadr(tmpl))) {
                return rename_template_vars_named_let(tmpl, rename_map);
            }
            return rename_template_vars_let(tmpl, rename_map,
                                            head_id == ctx.kw_letstar,
                                            head_id == ctx.kw_letrec);
        }
        if (template_case_form(tmpl)) {
            // Rename the key and the clause bodies, never a datum list.
            GC_GUARD;
            gc_protect(&tmpl);
            gc_protect(&rename_map);
            unsigned out = 0, out_tail = 0;
            gc_protect(&out);
            gc_protect(&out_tail);
            list_append(&out, &out_tail,
                        rename_template_vars(car(tmpl), rename_map));
            unsigned key = rename_template_vars(cadr(tmpl), rename_map);
            if (key == TOK_ERROR)
                return TOK_ERROR;
            list_append(&out, &out_tail, key);
            unsigned c = cddr(tmpl);
            gc_protect(&c);
            for (; c; c = cdr(c)) {
                if (!IS_PAIR(car(c))) {
                    list_append(&out, &out_tail, car(c));
                    continue;
                }
                unsigned body = rename_template_vars(cdr(car(c)), rename_map);
                if (body == TOK_ERROR)
                    return TOK_ERROR;
                gc_protect(&body);
                unsigned clause = alloc_cons(car(car(c)), body);
                gc_unprotect(1);
                list_append(&out, &out_tail, clause);
            }
            return out;
        }
        return rename_template_list(tmpl, rename_map, &rename_as_code);
    }

    // A vector is self-evaluating data: an alias inside one would be read
    // back as a gensym, not as the identifier written in the template.
    return tmpl;
}

static unsigned rename_template_vars_shadowed_heads(unsigned tmpl,
                                                    unsigned rename_map,
                                                    bool quote_shadowed,
                                                    bool quasiquote_shadowed)
{
    if (!tmpl || !rename_map)
        return tmpl;

    if (IS_ATOM(tmpl))
        return rename_template_atom(tmpl, rename_map);

    rename_mode mode = {RENAME_SHADOWED_HEADS, 0, quote_shadowed,
                        quasiquote_shadowed};
    if (IS_PAIR(tmpl)) {
        bool head_is_alias = false;
        if (IS_ATOM(car(tmpl)))
            head_is_alias =
                assoc_list_has_atom_key_id(rename_map, CELL_ID(car(tmpl)));
        if (syntax_rules_form_like(tmpl) && !head_is_alias)
            return tmpl;
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quote &&
            !quote_shadowed && !head_is_alias)
            return tmpl;
        if (IS_ATOM(car(tmpl)) && CELL_ID(car(tmpl)) == ctx.kw_quasiquote &&
            IS_PAIR(cdr(tmpl)) && !quasiquote_shadowed && !head_is_alias)
            return rename_template_cadr(tmpl, rename_map,
                                        &rename_as_quasiquoted);
        return rename_template_list(tmpl, rename_map, &mode);
    }

    if (IS_VECTOR(tmpl))
        return rename_template_vector(tmpl, rename_map, &mode);

    return tmpl;
}

// Extract pattern variables from a syntax-rules pattern
static unsigned collect_pattern_vars(unsigned pattern, unsigned collected,
                                     int64_t ellipsis, unsigned literals)
{
    COMPILE_STACK_GUARD(collected);
    if (!pattern)
        return collected;

    GC_GUARD;
    gc_protect(&pattern);
    gc_protect(&collected);
    gc_protect(&literals);

    if (IS_ATOM(pattern)) {
        int64_t id = CELL_ID(pattern);
        // Skip ellipsis, underscore, literals
        if (!identifier_valid(pattern) || id == ellipsis ||
            id == ctx.kw_underscore)
            return collected;
        for (unsigned l = literals; l; l = cdr(l)) {
            if (IS_ATOM(car(l)) && CELL_ID(car(l)) == id)
                return collected;
        }
        // Check if already collected
        for (unsigned c = collected; c; c = cdr(c)) {
            if (IS_ATOM(car(c)) && CELL_ID(car(c)) == id)
                return collected;
        }
        return alloc_cons(pattern, collected);
    }

    if (IS_PAIR(pattern)) {
        // Walk ordinary list spines iteratively.  Macro patterns can be very
        // wide, and relying on tail-call optimization here makes compilation
        // stack-safe only in optimized builds.
        while (IS_PAIR(pattern)) {
            collected =
                collect_pattern_vars(car(pattern), collected, ellipsis, literals);
            pattern = cdr(pattern);
        }
        return collect_pattern_vars(pattern, collected, ellipsis, literals);
    }

    if (IS_VECTOR(pattern)) {
        unsigned len = vector_len(pattern);
        for (unsigned i = 0; i < len; i++) {
            // Refresh data pointer each iteration - GC may have moved pattern
            unsigned *data = vector_data_ptr(pattern);
            collected = collect_pattern_vars(data[i], collected,
                                             ellipsis, literals);
        }
        return collected;
    }

    return collected;
}

// Emit bytecode to define gensyms created during macro expansion
// This ensures gensyms from referential transparency are available at runtime
// A gensym that names a transformer has to be visible to the compiler, not
// only at runtime. The expansion compiled right after this may use it as a
// macro keyword - a syntax-rules macro that recurses through its own name
// (%case-dispatch, guard-aux, do-step) always does - and
// compile_expr_internal classifies a form's head by looking it up in
// cctx->env. The runtime DEFINE alone left that lookup empty, so the nested
// use compiled as a procedure call of the transformer object and its clause
// list as an argument expression: "not a procedure, got integer". Reached
// whenever the template's reference has to be aliased, that is whenever the
// name resolves differently at the use site than where the macro was
// defined: a use site that shadows the inner macro's name, or an eval in a
// scheme-report-environment clone. The define-syntax path binds its own
// transformer into cctx->env the same way after emitting OP_DEFSYNTAX.
static void bind_gensym_transformer_at_compile_time(compile_ctx *cctx,
                                                    unsigned gensym,
                                                    unsigned transformer)
{
    // Uninterned expansion identifiers may be installed in an immutable
    // import environment; they do not alter any of its public bindings.
    defvar(gensym, transformer, cctx->env);
}

static void emit_gensym_definitions(compile_ctx *cctx, unsigned bindings,
                                    unsigned definition_env)
{
    GC_GUARD;
    gc_protect(&definition_env);
    gc_protect(&bindings);
    unsigned b = bindings;
    gc_protect(&b);
    for (; b; b = cdr(b)) {
        unsigned entry = car(b);
        if (!IS_PAIR(entry) || !IS_ATOM(car(entry)))
            continue;

        unsigned gensym = car(entry);
        unsigned target = cdr(entry);
        int64_t gensym_id = CELL_ID(gensym);

        if (IS_BINDING_REF(target)) {
            unsigned binding_ref = target;
            unsigned target_cell = CELL_CAR(binding_ref);
            unsigned target_val = car(target_cell);
            unsigned target_var = cdr(binding_ref);

            if (IS_SYNTAX(target_val) || IS_MACRO(target_val)) {
                emit2(cctx, OP_CONST, code_add_const(cctx->code, target_val));
                emit2(cctx, OP_DEFINE, gensym_id);
                bind_gensym_transformer_at_compile_time(cctx, gensym,
                                                        target_val);
                continue;
            }

            // Library top levels survive expansion too. Prefer their cells
            // even when a use-site local or macro has the same spelling.
            if (binding_cell_in_global_frame(definition_env,
                                             CELL_ID(target_var), target_cell)) {
                emit3(cctx, OP_DEFINE_ALIAS_REF, gensym_id,
                      code_add_const(cctx->code, binding_ref));
                continue;
            }

            unsigned resolved_target = lookup_silent(CELL_ID(target_var), cctx->env);
            if (resolved_target != TOK_ERROR &&
                (IS_SYNTAX(resolved_target) || IS_MACRO(resolved_target))) {
                emit2(cctx, OP_CONST,
                      code_add_const(cctx->code, resolved_target));
                emit2(cctx, OP_DEFINE, gensym_id);
                bind_gensym_transformer_at_compile_time(cctx, gensym,
                                                        resolved_target);
                continue;
            }

            int local_slot = find_stack_local_slot(cctx, CELL_ID(target_var));
            if (local_slot >= 0) {
                emit_local_get_slot(cctx, local_slot);
                emit2(cctx, OP_DEFINE, gensym_id);
                continue;
            }

            if (binding_cell_is_stable_global(cctx, CELL_ID(target_var),
                                             target_cell)) {
                emit3(cctx, OP_DEFINE_ALIAS_REF, gensym_id,
                      code_add_const(cctx->code, binding_ref));
                continue;
            }

            emit3(cctx, OP_DEFINE_ALIAS, gensym_id, CELL_ID(target_var));
            continue;
        }

        emit2(cctx, OP_CONST, code_add_const(cctx->code, target));
        emit2(cctx, OP_DEFINE, gensym_id);
        if (IS_SYNTAX(target) || IS_MACRO(target))
            bind_gensym_transformer_at_compile_time(cctx, gensym, target);
    }
}

// A procedural transformer failed - to be made, or on a use: the code
// raises its message, already reported, where it runs.
static compile_result emit_procedural_syntax_error(compile_ctx *cctx)
{
    char message[sizeof(ctx.last_error)];
    snprintf(message, sizeof(message), "%s",
             ctx.last_error[0] ? ctx.last_error : "macro expansion failed");
    return emit_syntax_error(cctx, message);
}

// A rename of a local variable that the use site shadows cannot be compiled:
// a local is reached by name, and the name now means the shadowing binding.
// (A syntax-rules template's free identifiers are aliased where the macro
// is defined instead, but what a procedural transformer will rename is not
// known until it runs.) The interpreter, whose aliases bind the very cell,
// has no such limit. Reported rather than compiled to the wrong variable.
static bool procedural_aliases_reachable(compile_ctx *cctx, unsigned bindings,
                                         unsigned definition_env)
{
    for (unsigned b = bindings; IS_PAIR(b); b = cdr(b)) {
        unsigned target = IS_PAIR(car(b)) ? cdr(car(b)) : 0;
        if (!IS_BINDING_REF(target) || !IS_ATOM(cdr(target)))
            continue;
        unsigned cell = CELL_CAR(target);
        int64_t var_id = CELL_ID(cdr(target));
        if (IS_SYNTAX(car(cell)) || IS_MACRO(car(cell)) ||
            env_find_binding_cell(var_id, cctx->env) == cell ||
            binding_cell_in_global_frame(definition_env, var_id, cell) ||
            binding_cell_is_stable_global(cctx, var_id, cell))
            continue;
        show_error("macro transformer: renamed local %s is shadowed where "
                   "the macro is used (not supported by the compiler)",
                   ctx.atom_table[var_id]);
        return false;
    }
    return true;
}

// (define-syntax name (er-macro-transformer proc)) and the like. The
// transformer is made now, so that the rest of the unit can use the macro,
// and defined again when the code runs, over the run-time environment
// (OP_DEFSYNTAX), as a syntax-rules one is.
static compile_result compile_procedural_define_syntax(unsigned name,
                                                       unsigned form,
                                                       compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&name);
    gc_protect(&form);
    unsigned transformer =
        macros_make_procedural_transformer(form, cctx->env, "define-syntax");
    if (transformer == TOK_ERROR)
        return emit_procedural_syntax_error(cctx);
    gc_protect(&transformer);
    emit2(cctx, OP_CONST, code_add_const(cctx->code, transformer));
    emit2(cctx, OP_DEFSYNTAX, CELL_ID(name));
    emit2(cctx, OP_CONST, code_add_const(cctx->code, name));
    defvar(name, transformer, cctx->env);
    return dynamic_result();
}

static bool compile_macro_binding(unsigned mac, unsigned expr,
                                  compile_ctx *cctx, compile_result *result)
{
    if (!IS_SYNTAX(mac) && !IS_MACRO(mac))
        return false;

    // Macro expansion runs before the ordinary application compiler, so it
    // must enforce the same proper-list invariant itself.  In particular, a
    // legacy macro with a rest parameter would otherwise accept a cyclic form
    // and expose it to the expander. A syntax-rules use may be dotted, though
    // - (_ a ... . r) exists to match (m 1 2 . 3) - so only a cycle is
    // rejected there, the way the interpreter's apply_syntax already does.
    if (IS_SYNTAX(mac) ? pair_chain_is_circular(expr)
                       : !list_length_checked(cdr(expr), NULL,
                                              "macro application")) {
        if (IS_SYNTAX(mac))
            show_error("macro application: circular form");
        *result = emit_syntax_error(cctx, "macro application: invalid syntax");
        return true;
    }

    if (cctx->macro_expansion_depth >= MAX_COMPILE_MACRO_EXPANSION_DEPTH) {
        // Deliberately silent here: emit_syntax_error defers the error to the
        // point where this code actually runs. A macro that recurses only in
        // a branch guarded by a runtime test (say (if (= n 0) 'done (m 0)))
        // cannot be expanded statically to a fixed point, but the program is
        // still correct as long as the capped branch is never reached.
        // Reporting at compile time would print an error for a program that
        // then runs fine and exits 0.
        *result =
            emit_syntax_error(cctx, "macro expansion exceeded maximum depth");
        return true;
    }

    cctx->macro_expansion_depth++;

    if (IS_SYNTAX(mac)) {
        unsigned bindings = 0;
        gc_protect(&bindings);
        unsigned definition_env = cdr(mac);
        gc_protect(&definition_env);
        bool procedural = macros_is_procedural_transformer(mac);
        unsigned expanded = apply_syntax(mac, expr, cctx->env, &bindings);
        if (procedural && expanded != TOK_ERROR &&
            !procedural_aliases_reachable(cctx, bindings, definition_env))
            expanded = TOK_ERROR;
        if (expanded == TOK_ERROR && procedural) {
            // Raised, when the code runs, with the transformer's own message
            // (already reported) rather than a generic one.
            *result = emit_procedural_syntax_error(cctx);
            cctx->macro_expansion_depth--;
            gc_unprotect(2);
            return true;
        }
        if (expanded == TOK_ERROR) {
            show_error("macro expansion failed");
            *result = emit_syntax_error(cctx, "macro expansion failed");
            cctx->macro_expansion_depth--;
            gc_unprotect(2);
            return true;
        }
        // Expansion may be a large newly allocated tree.  The gensym setup
        // below allocates before compilation starts, so keep that tree rooted
        // across the setup rather than relying on incidental heap headroom.
        gc_protect(&expanded);
        emit_gensym_definitions(cctx, bindings, definition_env);
        *result = compile_expr_internal(expanded, cctx);
        gc_unprotect(3);
        cctx->macro_expansion_depth--;
        return true;
    }

    if (IS_MACRO(mac)) {
        GC_GUARD;
        unsigned params = car(mac);
        unsigned mbody = car(cdr(mac));
        unsigned menv = cdr(cdr(mac));
        gc_protect(&mbody);
        gc_protect(&menv);
        unsigned frame = bind_params(params, cdr(expr));
        if (frame == TOK_ERROR) {
            *result = emit_syntax_error(cctx, "macro expansion failed");
            cctx->macro_expansion_depth--;
            return true;
        }
        gc_protect(&frame);
        unsigned new_env = alloc_cons(frame, menv);
        gc_protect(&new_env);
        // Scheme code running while this unit is compiled: no code-object
        // sweep may free the unit meanwhile (see code_sweep_inhibit).
        code_sweep_inhibit();
        unsigned expanded = eval_cps(mbody, new_env);
        code_sweep_allow();
        gc_protect(&expanded);
        if (expanded == TOK_ERROR) {
            show_error("macro expansion failed");
            *result = emit_syntax_error(cctx, "macro expansion failed");
            cctx->macro_expansion_depth--;
            return true;
        }
        *result = compile_expr_internal(expanded, cctx);
        cctx->macro_expansion_depth--;
        return true;
    }

    cctx->macro_expansion_depth--;
    return false;
}

// ============================================================================
// Syntax-rules hygiene: resolve free identifiers at definition time
// ============================================================================
// A macro's free identifiers must resolve to whatever they meant at the
// macro's OWN definition point, not to whatever happens to be in scope at
// each later use site. define-syntax, let-syntax and letrec-syntax collect
// the transformer's free identifiers, rename them to gensyms in the
// template, and emit alias-defining bytecode immediately - before any later
// shadowing scope in the program has a chance to exist - rather than leave
// their resolution to each use site via apply_syntax (macros.c), a point
// that can be arbitrarily far from the definition and inside arbitrarily
// many intervening shadowing scopes.

// A body's internal defines may follow a define-syntax that refers to them:
// (define-syntax getx (syntax-rules () ((_) x))) (define x 1) ... (getx).
// The definition-time alias below cannot be made at the define-syntax - x has
// no binding yet at that point of the run - so it is deferred until x's own
// define has run. compile_begin records the body's not-yet-compiled define
// names, and the deferred aliases, in a record (pending-names . aliases)
// bound - as (owner . record) - to a private marker in the body's syntax
// frame: compile-time env frames are GC-managed, and the innermost body's
// record is the one lookup finds. The owner is the body's scope - its code
// object and run-time frame depth - so a nested lambda body, or a let body
// compiled inline under a PUSHENV of its own, does not use (and consume)
// its enclosing body's record, while a begin spliced into the body does.
static int64_t pending_defines_marker_id(void)
{
    static int64_t marker_id = 0;
    if (!marker_id)
        marker_id = CELL_ID(make_uninterned_symbol("##pending-defines##"));
    return marker_id;
}

static bool pending_defines_owned_by(unsigned owner, compile_ctx *cctx)
{
    return IS_PAIR(owner) && IS_NUM(car(owner)) && IS_NUM(cdr(owner)) &&
           CELL_ID(car(owner)) == (int64_t)(intptr_t)cctx->code &&
           CELL_ID(cdr(owner)) == (int64_t)cctx->env_depth;
}

static unsigned pending_defines_owner(compile_ctx *cctx)
{
    GC_GUARD;
    unsigned code = store((int64_t)(intptr_t)cctx->code);
    gc_protect(&code);
    unsigned depth = store((int64_t)cctx->env_depth);
    gc_protect(&depth);
    return alloc_cons(code, depth);
}

static unsigned pending_defines_record(compile_ctx *cctx)
{
    unsigned binding = lookup_silent(pending_defines_marker_id(), cctx->env);
    if (!IS_PAIR(binding) || !pending_defines_owned_by(car(binding), cctx) ||
        !IS_PAIR(cdr(binding)))
        return 0;
    return cdr(binding);
}

// First pass: collect free identifiers across all rules of a single
// transformer, adding to a rename map and the alias bindings needed to
// install them. syntax_bindings, letrec-syntax's sibling bindings, are bound
// in every template. With defer_pending, an identifier the current body
// defines later is aliased once that define has run (define-syntax only).
static void collect_syntax_free_vars(compile_ctx *cctx, unsigned rules,
                                     int64_t ellipsis_id, unsigned literals,
                                     unsigned syntax_bindings,
                                     bool defer_pending,
                                     unsigned *rename_map_out,
                                     unsigned *gensym_bindings_out,
                                     unsigned *gensym_const_bindings_out)
{
    unsigned rename_map = *rename_map_out;
    unsigned gensym_bindings = *gensym_bindings_out;
    unsigned gensym_const_bindings = *gensym_const_bindings_out;
    GC_GUARD;
    gc_protect(&rename_map);
    gc_protect(&gensym_bindings);
    gc_protect(&gensym_const_bindings);
    // literals and syntax_bindings are by-value cell parameters that stay
    // live across every iteration below, and collect_pattern_vars /
    // collect_template_free_vars both allocate.
    gc_protect(&literals);
    gc_protect(&syntax_bindings);

    unsigned r = rules;
    gc_protect(&r);
    while (r) {
        unsigned rule = car(r);
        unsigned pattern = car(rule);
        unsigned tmpl = cadr(rule);
        if (IS_PAIR(pattern))
            pattern = cdr(pattern);

        unsigned pattern_vars =
            collect_pattern_vars(pattern, 0, ellipsis_id, literals);
        gc_protect(&pattern_vars);
        pattern_vars = add_template_syntax_bounds(pattern_vars, syntax_bindings);
        unsigned free_vars = collect_template_free_vars(
            tmpl, pattern_vars, 0, ellipsis_id, cctx->env);
        gc_protect(&free_vars);

        unsigned fv = free_vars;
        gc_protect(&fv);
        while (fv) {
            unsigned var_atom = car(fv);
            gc_protect(&var_atom);
            int64_t var_id = CELL_ID(var_atom);

            bool already_mapped = false;
            for (unsigned m = rename_map; m; m = cdr(m)) {
                if (CELL_ID(car(car(m))) == var_id) {
                    already_mapped = true;
                    break;
                }
            }
            if (already_mapped)
                goto next_free_var;

            unsigned pending = defer_pending ? pending_defines_record(cctx) : 0;
            if (pending && atom_list_contains_id(car(pending), var_id)) {
                // Defined later in this body: rename now, alias once the
                // define has run (see pending_defines_marker_id).
                gc_protect(&pending);
                unsigned gensym_atom = do_gensym();
                gc_protect(&gensym_atom);
                macros_note_alias(CELL_ID(gensym_atom), var_id, false);
                unsigned entry = alloc_cons(var_atom, gensym_atom);
                gc_protect(&entry);
                rename_map = alloc_cons(entry, rename_map);
                unsigned deferred = alloc_cons(entry, cdr(pending));
                cell_set_cdr(pending, deferred);
                // Bound for the compile-time checks of later forms, like the
                // gensyms extend_env_with_syntax_gensyms adds.
                defvar(gensym_atom, gensym_atom, cctx->env);
                gc_unprotect(3);
                goto next_free_var;
            }

            unsigned val = lookup_silent(var_id, cctx->env);
            if (val != TOK_ERROR) {
                unsigned gensym_atom = do_gensym();
                gc_protect(&gensym_atom);
                gc_protect(&val);
                // So a renamed case is still seen as case
                macros_note_alias(CELL_ID(gensym_atom), var_id,
                                  IS_SYNTAX(val));

                unsigned entry = alloc_cons(var_atom, gensym_atom);
                gc_protect(&entry);
                rename_map = alloc_cons(entry, rename_map);
                gc_unprotect(1);

                if (IS_SYNTAX(val) || IS_MACRO(val)) {
                    unsigned const_entry = alloc_cons(gensym_atom, val);
                    gc_protect(&const_entry);
                    gensym_const_bindings =
                        alloc_cons(const_entry, gensym_const_bindings);
                    gc_unprotect(1);
                } else {
                    // Resolve the binding cell now, against this definition-
                    // time environment, so the emission can embed it directly
                    // instead of re-resolving var_atom by name at runtime
                    // (which would find whatever shadows it at the use site).
                    // Only safe when the binding lives in the persistent
                    // global frame - see binding_cell_is_stable_global.
                    // A stdlib binding seen from the user environment is
                    // the user's variable until the user defines it: alias
                    // it by name, where the macro is defined, and have a
                    // later top-level define move the alias
                    // (env_note_user_toplevel_alias). The interpreter, which
                    // aliases at each expansion, needs neither.
                    unsigned target_cell =
                        env_find_binding_cell(var_id, cctx->env);
                    bool user_shadowable = binding_cell_shadowable_by_user(
                        cctx->env, var_id, target_cell);
                    if (user_shadowable)
                        env_note_user_toplevel_alias(CELL_ID(gensym_atom));
                    unsigned binding_ref =
                        (target_cell && !user_shadowable &&
                         binding_cell_is_stable_global(cctx, var_id,
                                                       target_cell))
                            ? make_binding_ref_cell(var_atom, target_cell)
                            : 0;
                    gc_protect(&binding_ref);
                    unsigned var_and_ref = alloc_cons(var_atom, binding_ref);
                    gc_protect(&var_and_ref);
                    unsigned bind_entry = alloc_cons(gensym_atom, var_and_ref);
                    gc_protect(&bind_entry);
                    gensym_bindings = alloc_cons(bind_entry, gensym_bindings);
                    gc_unprotect(3);
                }
                gc_unprotect(2); // gensym_atom, val
            }
next_free_var:
            gc_unprotect(1); // var_atom
            fv = cdr(fv);
        }
        gc_unprotect(3); // fv, free_vars, pattern_vars
        r = cdr(r);
    }
    gc_unprotect(1); // r

    *rename_map_out = rename_map;
    *gensym_bindings_out = gensym_bindings;
    *gensym_const_bindings_out = gensym_const_bindings;
}

// Second pass: rebuild a transformer_form with every rule's template
// rewritten to use the gensym names from rename_map instead of the
// original free identifiers.
static unsigned rebuild_syntax_rules_renamed(unsigned transformer_form,
                                             int64_t default_ellipsis_id,
                                             unsigned rename_map)
{
    if (!rename_map)
        return transformer_form;

    GC_GUARD;
    gc_protect(&transformer_form);
    gc_protect(&rename_map);

    int64_t ellipsis_id = 0;
    unsigned literals = 0;
    unsigned rules = 0;
    syntax_rules_parts(transformer_form, default_ellipsis_id, &ellipsis_id,
                       &literals, &rules);
    gc_protect(&literals);
    gc_protect(&rules);

    unsigned renamed_rules = 0, renamed_tail = 0;
    gc_protect(&renamed_rules);
    gc_protect(&renamed_tail);

    unsigned r = rules;
    gc_protect(&r);
    while (r) {
        unsigned rule = car(r);
        unsigned pattern = car(rule);
        unsigned tmpl = cadr(rule);

        gc_protect(&pattern);
        unsigned renamed_tmpl = rename_template_vars(tmpl, rename_map);
        if (renamed_tmpl == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&renamed_tmpl);
        unsigned new_rule_tail = alloc_cons(renamed_tmpl, 0);
        gc_protect(&new_rule_tail);
        unsigned new_rule = alloc_cons(pattern, new_rule_tail);
        gc_protect(&new_rule);

        unsigned new_cell = alloc_cons(new_rule, 0);
        gc_unprotect(4);
        if (!renamed_rules) {
            renamed_rules = new_cell;
            renamed_tail = new_cell;
        } else {
            cell_set_cdr(renamed_tail, new_cell);
            renamed_tail = new_cell;
        }
        r = cdr(r);
    }

    unsigned sr_atom = car(transformer_form);
    unsigned second = cadr(transformer_form);
    gc_protect(&sr_atom);
    gc_protect(&second);
    unsigned sr_tail;
    if (IS_ATOM(second)) {
        unsigned rules_tail = alloc_cons(literals, renamed_rules);
        gc_protect(&rules_tail);
        sr_tail = alloc_cons(second, rules_tail);
        gc_unprotect(1); // rules_tail's slot dies here; the cons below allocates
    } else {
        sr_tail = alloc_cons(literals, renamed_rules);
    }
    return alloc_cons(sr_atom, sr_tail);
}

// Emit bytecode that binds each gensym to its resolved value, executed
// immediately (at the macro's own definition point).
static void emit_syntax_gensym_aliases(compile_ctx *cctx,
                                       unsigned gensym_bindings,
                                       unsigned gensym_const_bindings)
{
    for (unsigned gb = gensym_const_bindings; gb; gb = cdr(gb)) {
        unsigned entry = car(gb);
        unsigned gensym_atom = car(entry);
        unsigned val = cdr(entry);
        emit2(cctx, OP_CONST, code_add_const(cctx->code, val));
        emit2(cctx, OP_DEFINE, CELL_ID(gensym_atom));
    }
    for (unsigned gb = gensym_bindings; gb; gb = cdr(gb)) {
        unsigned entry = car(gb);
        unsigned gensym_atom = car(entry);
        unsigned var_and_ref = cdr(entry);
        unsigned var_atom = car(var_and_ref);
        unsigned binding_ref = cdr(var_and_ref);
        int64_t gensym_id = CELL_ID(gensym_atom);
        int64_t var_id = CELL_ID(var_atom);

        // A VM stack local has no heap binding cell (its value lives in a
        // register), so it must be captured by value.
        int local_slot = find_stack_local_slot(cctx, var_id);
        if (local_slot >= 0) {
            emit_local_get_slot(cctx, local_slot);
            emit2(cctx, OP_DEFINE, gensym_id);
        } else if (binding_ref) {
            emit3(cctx, OP_DEFINE_ALIAS_REF, gensym_id,
                  code_add_const(cctx->code, binding_ref));
        } else {
            emit3(cctx, OP_DEFINE_ALIAS, gensym_id, var_id);
        }
    }
}

// Make the gensyms visible in the compile-time environment env, adding them
// to its first frame like an ordinary internal define.
static void extend_env_with_syntax_gensyms(unsigned env,
                                           unsigned gensym_bindings,
                                           unsigned gensym_const_bindings)
{
    // defvar conses a new binding onto the frame, so it can collect. Both
    // lists arrive as by-value copies that no caller's gc_protect covers, and
    // the cursor walking them has to survive each iteration's allocation -
    // otherwise the second lap reads cdr() out of a reclaimed cell.
    GC_GUARD;
    gc_protect(&env);
    gc_protect(&gensym_bindings);
    gc_protect(&gensym_const_bindings);

    unsigned gb = 0;
    gc_protect(&gb);
    for (gb = gensym_const_bindings; gb; gb = cdr(gb)) {
        unsigned entry = car(gb);
        defvar(car(entry), cdr(entry), env);
    }
    for (gb = gensym_bindings; gb; gb = cdr(gb)) {
        unsigned entry = car(gb);
        unsigned gensym_atom = car(entry);
        // Placeholder value - the real value is only known at runtime;
        // this just marks the gensym as bound for shadowing/hygiene checks
        // during compilation of later forms.
        defvar(gensym_atom, gensym_atom, env);
    }
}

// (define-syntax name transformer)
static compile_result compile_define_syntax(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, 2, "define-syntax"))
        return emit_syntax_error(cctx, "define-syntax: invalid syntax");
    unsigned name = cadr(expr);
    unsigned transformer_form = caddr(expr);
    if (identifier_valid(name) && macros_import_syntax_form(transformer_form)) {
        GC_GUARD;
        gc_protect(&name);
        gc_protect(&transformer_form);
        unsigned binding = macros_make_import_syntax_binding(transformer_form,
                                                              cctx->env);
        if (binding == TOK_ERROR)
            return emit_syntax_error(cctx, "import: invalid syntax binding");
        gc_protect(&binding);
        emit2(cctx, OP_CONST, code_add_const(cctx->code, transformer_form));
        emit2(cctx, OP_DEFSYNTAX, CELL_ID(name));
        emit2(cctx, OP_CONST, code_add_const(cctx->code, name));
        if (defvar(name, binding, cctx->env) == TOK_ERROR)
            return emit_syntax_error(cctx, "import: invalid syntax binding");
        return dynamic_result();
    }
    if (identifier_valid(name) &&
        macros_procedural_transformer_form(transformer_form))
        return compile_procedural_define_syntax(name, transformer_form, cctx);
    int64_t default_ellipsis_id = syntax_default_ellipsis_id(cctx->env);
    if (!identifier_valid(name) ||
        !syntax_rules_valid(transformer_form, default_ellipsis_id,
                            "define-syntax"))
        return emit_syntax_error(cctx, "define-syntax: invalid syntax");

    GC_GUARD;
    gc_protect(&name);
    gc_protect(&transformer_form);

    // Hygiene: resolve the transformer's free identifiers NOW, at this
    // definition point, instead of lazily at each macro use site (which may
    // be arbitrarily far away, inside intervening shadowing scopes that would
    // otherwise capture them). Mirrors let-syntax.
    int64_t ellipsis_id = 0;
    unsigned literals = 0, rules = 0;
    syntax_rules_parts(transformer_form, default_ellipsis_id, &ellipsis_id,
                       &literals, &rules);
    gc_protect(&rules);

    unsigned rename_map = 0, gensym_bindings = 0, gensym_const_bindings = 0;
    gc_protect(&rename_map);
    gc_protect(&gensym_bindings);
    gc_protect(&gensym_const_bindings);
    collect_syntax_free_vars(cctx, rules, ellipsis_id, literals, 0, true,
                             &rename_map, &gensym_bindings,
                             &gensym_const_bindings);

    unsigned renamed_form = rebuild_syntax_rules_renamed(
        transformer_form, default_ellipsis_id, rename_map);
    if (renamed_form == TOK_ERROR)
        return emit_syntax_error(cctx, "define-syntax: invalid syntax");
    gc_protect(&renamed_form);

    emit_syntax_gensym_aliases(cctx, gensym_bindings, gensym_const_bindings);
    // define-syntax does not introduce a scope: the gensyms go in the
    // current frame.
    extend_env_with_syntax_gensyms(cctx->env, gensym_bindings,
                                   gensym_const_bindings);

    emit2(cctx, OP_CONST, code_add_const(cctx->code, renamed_form));
    emit2(cctx, OP_DEFSYNTAX, CELL_ID(name));
    emit2(cctx, OP_CONST, code_add_const(cctx->code, name));

    unsigned transformer = make_syntax_transformer_with_default_ellipsis(
        renamed_form, cctx->env, default_ellipsis_id);
    if (transformer == TOK_ERROR)
        return emit_syntax_error(cctx, "define-syntax: invalid syntax");
    gc_protect(&transformer);
    defvar(name, transformer, cctx->env);
    return dynamic_result();
}

// (let-syntax ((name transformer) ...) body ...)
// (letrec-syntax ((name transformer) ...) body ...)
static compile_result compile_let_syntax(unsigned expr, compile_ctx *cctx,
                                         bool letrec)
{
    const char *form_name = letrec ? "letrec-syntax" : "let-syntax";
    if (!syntax_arity_checked(expr, 2, UINT_MAX, form_name))
        return emit_syntax_error(cctx, "syntax binding: invalid syntax");
    unsigned bindings = cadr(expr);
    unsigned body = cddr(expr);
    if (!binding_list_valid(bindings, form_name) ||
        !list_length_checked(body, NULL, form_name))
        return emit_syntax_error(cctx, "syntax binding: invalid syntax");

    // If no bindings, compile body in the current env so internal
    // defines splice into the enclosing body
    if (!bindings)
        return compile_begin(body, cctx);

    GC_GUARD;
    gc_protect(&bindings);
    gc_protect(&body);

    // The environment the transformers are defined in: letrec-syntax's is a
    // frame of their own, made empty here and filled once they exist.
    unsigned transformer_env = cctx->env;
    gc_protect(&transformer_env);
    if (letrec)
        transformer_env = alloc_cons(alloc_cons(0, 0), cctx->env);

    unsigned rename_map = 0, gensym_bindings = 0, gensym_const_bindings = 0;
    gc_protect(&rename_map);
    gc_protect(&gensym_bindings);
    gc_protect(&gensym_const_bindings);

    // First pass: collect all free variables from all templates
    unsigned b = bindings;
    gc_protect(&b);
    for (; b; b = cdr(b)) {
        unsigned transformer_form = cadr(car(b));
        if (macros_procedural_transformer_form(transformer_form))
            continue; // No template: made in the second pass.
        int64_t default_ellipsis_id =
            syntax_default_ellipsis_id(transformer_env);
        if (!syntax_rules_valid(transformer_form, default_ellipsis_id,
                                form_name))
            return emit_syntax_error(cctx, "syntax binding: invalid syntax");

        int64_t ellipsis_id = 0;
        unsigned literals = 0, rules = 0;
        syntax_rules_parts(transformer_form, default_ellipsis_id, &ellipsis_id,
                           &literals, &rules);
        collect_syntax_free_vars(cctx, rules, ellipsis_id, literals,
                                 letrec ? bindings : 0, false, &rename_map,
                                 &gensym_bindings, &gensym_const_bindings);
    }

    // Second pass: create transformers with renamed templates
    unsigned frame_vars = 0, frame_vals = 0;
    gc_protect(&frame_vars);
    gc_protect(&frame_vals);
    for (b = bindings; b; b = cdr(b)) {
        unsigned name = car(car(b));
        gc_protect(&name);
        unsigned transformer;
        if (macros_procedural_transformer_form(cadr(car(b)))) {
            transformer = macros_make_procedural_transformer(
                cadr(car(b)), transformer_env, form_name);
            if (transformer == TOK_ERROR)
                return emit_procedural_syntax_error(cctx);
        } else {
            int64_t default_ellipsis_id =
                syntax_default_ellipsis_id(transformer_env);
            unsigned renamed_form = rebuild_syntax_rules_renamed(
                cadr(car(b)), default_ellipsis_id, rename_map);
            if (renamed_form == TOK_ERROR)
                return emit_syntax_error(cctx,
                                         "syntax binding: invalid syntax");

            // Free vars are pre-renamed, but the default ellipsis decision
            // still belongs to the transformer definition environment.
            transformer = make_syntax_transformer_with_default_ellipsis(
                renamed_form, transformer_env, default_ellipsis_id);
            if (transformer == TOK_ERROR)
                return emit_syntax_error(cctx,
                                         "syntax binding: invalid syntax");
        }

        // Add to frame
        note_binder(name);
        gc_protect(&transformer);
        unsigned vc = alloc_cons(name, frame_vars);
        gc_protect(&vc);
        unsigned ac = alloc_cons(transformer, frame_vals);
        gc_unprotect(3);
        frame_vars = vc;
        frame_vals = ac;
    }

    unsigned new_env = transformer_env;
    gc_protect(&new_env);
    if (letrec) {
        unsigned frame = car(new_env);
        cell_set_car(frame, frame_vars);
        cell_set_cdr(frame, frame_vals);
    } else {
        new_env = extend_env(frame_vars, frame_vals, cctx->env);
    }

    // Push a new runtime frame for the body
    emit_pushenv(cctx);

    // Bind the gensyms at let-syntax entry, BEFORE any inner scopes, and in
    // a compile-time frame of their own so they're visible in the body
    emit_syntax_gensym_aliases(cctx, gensym_bindings, gensym_const_bindings);
    if (gensym_bindings || gensym_const_bindings) {
        new_env = alloc_cons(alloc_cons(0, 0), new_env);
        extend_env_with_syntax_gensyms(new_env, gensym_bindings,
                                       gensym_const_bindings);
    }

    // Compile body with new compile-time environment. In this context, not a
    // copy of it: the body records things that belong to the whole procedure
    // (let slots and their high-water mark, assignments to stack locals,
    // scopes to recompile) and a copy would drop them on return.
    unsigned body_saved_env = cctx->env;
    unsigned body_saved_known = cctx->known_lambdas;
    gc_protect(&body_saved_env);
    gc_protect(&body_saved_known);
    cctx->env = new_env;
    compile_begin(body, cctx);
    cctx->env = body_saved_env;
    cctx->known_lambdas = body_saved_known;

    // Pop the runtime frame
    emit_popenv(cctx);
    return dynamic_result();
}

// ============================================================================
// Compile Expression
// ============================================================================

static compile_result compile_expr_internal(unsigned expr, compile_ctx *cctx)
{
    if (compile_stack_exhausted || c_stack_exhausted()) {
        compile_stack_exhausted = true;
        emit2(cctx, OP_CONST, code_add_const(cctx->code, 0));
        return dynamic_result();
    }
    // Top-level code is one code object per batch of forms; note where each
    // form starts so a frame in it reports its own form's line.
    if (!cctx->parent && IS_PAIR(expr)) {
        source_info info;
        if (reader_source_info(expr, &info)) {
            code_note_line(cctx->code, info.line);
            code_source *src = code_source_of(cctx->code);
            if (src && !src->file) {
                src->file = info.file;
                cctx->code->source_line = info.line;
            }
        }
    }
    if (!expr) {
        // nil - constant
        emit2(cctx, OP_CONST, code_add_const(cctx->code, 0));
        return const_result(0);
    }
    if (IS_FIXNUM(expr)) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, expr));
        return const_result(expr);
    }
    if (!IS_CELL(expr)) {
        show_error("compile: invalid expression");
        emit(cctx, OP_HALT);
        return dynamic_result();
    }

    GC_GUARD;
    gc_protect(&expr);

    switch (CELL_TYPE(expr)) {
    case BT_NUM:
    case BT_BIGNUM:
    case BT_INEXACT:
    case BT_RATIONAL:
    case BT_COMPLEX:
    case BT_STRING:
    case BT_CHAR:
    case BT_VECTOR:
        // Self-evaluating: push as constant
        emit2(cctx, OP_CONST, code_add_const(cctx->code, expr));
        return const_result(expr);

    case BT_ATOM: {
        if (expr == ctx.atom_true || expr == ctx.atom_false) {
            emit2(cctx, OP_CONST, code_add_const(cctx->code, expr));
            return const_result(expr);
        }

        // Check if this variable is a stack local
        int64_t var_id = CELL_ID(expr);
        int local_slot = find_stack_local_slot(cctx, var_id);
        if (local_slot >= 0) {
            emit_local_get_slot(cctx, local_slot);
            return dynamic_result();
        }
        // An integrated primitive (env.h) is the primitive, whatever its
        // binding holds by the time this runs.
        if (env_reference_integrated(var_id, cctx->env)) {
            unsigned prim = lookup_silent(var_id, cctx->env);
            emit2(cctx, OP_CONST, code_add_const(cctx->code, prim));
            return const_result(prim);
        }
        // Fall back to environment lookup
        emit4(cctx, OP_LOOKUP, var_id, IC_UNCACHED, IC_UNCACHED);
        return dynamic_result();
    }

    case BT_CONS: {
        unsigned head = car(expr);

        // Check for special forms
        if (IS_ATOM(head)) {
            // Dispatch on the keyword, a core alias read as the one it
            // stands for, but look up the head as written: the alias is the
            // core form wherever its name has been rebound.
            int64_t kw = kw_canon(CELL_ID(head));
            unsigned special_binding = lookup_silent(CELL_ID(head), cctx->env);
            compile_result macro_result;
            if (special_binding != TOK_ERROR &&
                compile_macro_binding(special_binding, expr, cctx,
                                      &macro_result))
                return macro_result;

            // A core form, unless its name is bound
            if (special_binding == TOK_ERROR) {
                if (kw == ctx.kw_quote) {
                    if (!syntax_arity_checked(expr, 1, 1, "quote"))
                        return emit_syntax_error(cctx, "quote: invalid syntax");
                    unsigned val = macros_strip_core_aliases(cadr(expr));
                    gc_protect(&val);
                    emit2(cctx, OP_CONST, code_add_const(cctx->code, val));
                    gc_unprotect(1);
                    return const_result(val);
                }
                if (kw == ctx.kw_if)
                    return compile_if(expr, cctx);
                if (kw == ctx.kw_lambda)
                    return compile_lambda(expr, cctx);
                if (kw == ctx.kw_begin)
                    return compile_begin(cdr(expr), cctx);
                if (kw == ctx.kw_let)
                    return compile_let(expr, cctx);
                if (kw == ctx.kw_letstar)
                    return compile_letstar(expr, cctx);
                if (kw == ctx.kw_letrec)
                    return compile_letrec(expr, cctx);
                if (kw == ctx.kw_and || kw == ctx.kw_or)
                    return compile_and_or(expr, cctx, kw == ctx.kw_and);
                if (kw == ctx.kw_cond)
                    return compile_cond(expr, cctx);
                if (kw == ctx.kw_cond_expand)
                    return compile_cond_expand(expr, cctx);
                if (kw == ctx.kw_define)
                    return compile_define(expr, cctx);
                if (kw == ctx.kw_set)
                    return compile_set(expr, cctx);
                if (kw == ctx.kw_quasiquote)
                    return compile_quasiquote(expr, cctx);
                if (kw == ctx.kw_define_syntax)
                    return compile_define_syntax(expr, cctx);
                if (kw == ctx.kw_let_syntax || kw == ctx.kw_letrec_syntax)
                    return compile_let_syntax(expr, cctx,
                                              kw == ctx.kw_letrec_syntax);
            }

            // Check for macro application (silent - don't warn if not found)
            unsigned mac = lookup_silent(kw, cctx->env);
            if (mac != TOK_ERROR) {
                compile_result application_macro_result;
                if (compile_macro_binding(mac, expr, cctx,
                                          &application_macro_result))
                    return application_macro_result;
            }
        }

        // Regular function call
        return compile_call(expr, cctx);
    }

    default:
        // Self-evaluating (ports, functions, etc.)
        emit2(cctx, OP_CONST, code_add_const(cctx->code, expr));
        return const_result(expr);
    }
}

// ============================================================================
// Special Form Compilation
// ============================================================================

// (if test then else)
static compile_result compile_if(unsigned expr, compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&expr);

    if (!syntax_arity_checked(expr, 2, 3, "if"))
        return emit_syntax_error(cctx, "if: invalid syntax");

    unsigned tail = cctx->tail_levels;
    unsigned saved_pos = cctx->code->code_len;

    // Compile test (not in tail position)
    cctx->tail_levels = 0;
    compile_result test_result = compile_expr_internal(cadr(expr), cctx);

    // Branch folding: if test is constant, only compile one branch
    if (test_result.is_const) {
        // Rewind - don't need the test bytecode
        code_truncate(cctx->code, saved_pos, cctx->code->children_len);
        cctx->tail_levels = tail;

        if (IS_TRUTHY(test_result.value)) {
            // Test is truthy - compile only then branch
            return compile_expr_internal(caddr(expr), cctx);
        } else {
            // Test is false - compile only else branch
            if (cdddr(expr)) {
                return compile_expr_internal(cadddr(expr), cctx);
            } else {
                emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC));
                return const_result(CELL_UNSPECIFIC);
            }
        }
    }

    // Non-constant test - emit normal conditional
    // Jump to else if false
    unsigned branch_env = cctx->env;
    gc_protect(&branch_env);
    unsigned else_jump = emit_jump(cctx, OP_JUMPIFNOT);

    // Compile then branch
    cctx->tail_levels = tail;
    compile_result then_result = compile_expr_internal(caddr(expr), cctx);
    cctx->env = branch_env;

    // Jump over else
    unsigned end_jump = emit_jump(cctx, OP_JUMP);

    // Compile else branch
    patch_jump(cctx, else_jump);
    cctx->tail_levels = tail;
    compile_result else_result;
    if (cdddr(expr)) {
        else_result = compile_expr_internal(cadddr(expr), cctx);
    } else {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC));
        else_result = const_result(CELL_UNSPECIFIC);
    }
    cctx->env = branch_env;

    patch_jump(cctx, end_jump);

    (void)then_result;
    (void)else_result;
    return dynamic_result();
}

// (lambda params body...)
// ============================================================================
// Tail Recursion Modulo Cons
// ============================================================================
//
//   (define (build n) (if (= n 0) '() (cons n (build (- n 1)))))
//
// build is not tail recursive: the call sits inside a cons, so every level
// needs a frame to hold the pending cons. TRMC turns it into a loop that
// builds the list forwards and mutates the last cell's cdr in place - what
// map in stdlib.scm already does by hand.
//
// It is sound only while the half-built list is unobservable, and Vesper has
// full multi-shot continuations, so that is not free. If anything in the body
// captures one and it is invoked a second time, the loop resumes with the
// accumulator restored from the captured stack and starts writing into cells
// the first run already returned to somebody. OCaml's [@tail_mod_cons] never
// faces this because OCaml has no call/cc; Gambit and Bigloo restrict the
// transform.
//
// So the whole body has to be capture-free by construction, not just the cons
// operands: the base-case branch runs with the accumulator live too. The
// policy lives in the two predicates below and nowhere else, so widening it
// later is one decision rather than an audit.

// Bound on the recursive walks below. Deep enough for any body worth
// transforming, and it keeps a pathological expression from running the C
// stack out during analysis.
#define TRMC_MAX_SCAN_DEPTH 64

// A primitive with no side effects that cannot re-enter Scheme. Both modes
// need this, for different reasons: HOLE because such a primitive cannot
// capture a continuation, FOLD because deferring its application to the
// return has to be invisible. Everything foldable qualifies; cons, list,
// append and string-append are barred from constant folding only because
// they allocate fresh mutable objects, which is irrelevant to both.
static bool trmc_safe_primitive(int64_t prim_id)
{
    return primitive_has_flag(prim_id, PRIM_PURE);
}

// A plain TAILCALL hands the callee's value straight back to our caller,
// skipping the return that finishes the accumulator. Demoting it to an
// ordinary call is not good enough either: that breaks proper tail calls,
// and unboundedly, not by one frame - a mutual recursion whose cycle passes
// through this body would grow the stack once per round trip. So inside a
// TRMC body a tail call becomes TAILCALL_TRMC, which decides at runtime on
// the one condition that matters: with the accumulator still empty the
// return would pass the value through untouched, so a real tail call is
// equivalent and R7RS requires it.
static unsigned trmc_call_opcode(compile_ctx *cctx, bool tail)
{
    if (!tail)
        return OP_CALL;
    return cctx->trmc_mode != TRMC_MODE_NONE ? OP_TAILCALL_TRMC : OP_TAILCALL;
}

// True if evaluating expr cannot capture a continuation. Narrow on purpose:
// literals, quoted data, variable references, if/begin, and applications of
// capture-free primitives. A general (f x) is excluded because f might
// capture - that is what rules out (cons (f x) (walk (cdr xs))).
static bool trmc_capture_free(unsigned expr, compile_ctx *cctx, int depth)
{
    if (depth > TRMC_MAX_SCAN_DEPTH)
        return false;
    if (!IS_PAIR(expr))
        return true; // self-evaluating literal, or a variable reference

    unsigned head = car(expr);
    if (!IS_ATOM(head))
        return false;

    int64_t kw = kw_canon(CELL_ID(head));
    unsigned binding = lookup_silent(CELL_ID(head), cctx->env);

    if (binding == TOK_ERROR) {
        // Unbound: a special form, but only while unshadowed - the same
        // condition compile_expr_internal uses to dispatch one.
        if (kw == ctx.kw_quote)
            return true;
        if (kw == ctx.kw_if || kw == ctx.kw_begin) {
            for (unsigned r = cdr(expr); IS_PAIR(r); r = cdr(r))
                if (!trmc_capture_free(car(r), cctx, depth + 1))
                    return false;
            return true;
        }
        return false;
    }

    if (!IS_BUILTIN(binding) || !trmc_safe_primitive(CELL_ID(binding)) ||
        !env_binding_is_immutable(CELL_ID(head), cctx->env))
        return false;
    for (unsigned a = cdr(expr); IS_PAIR(a); a = cdr(a))
        if (!trmc_capture_free(car(a), cctx, depth + 1))
            return false;
    return true;
}

// A tail call to the letrec-bound loop variable, at the arity the loop
// optimization can turn into a jump.
static bool trmc_is_self_call(unsigned expr, compile_ctx *cctx)
{
    if (!IS_PAIR(expr) || !IS_ATOM(car(expr)) || cctx->loop_var_id < 0)
        return false;
    if ((int64_t)CELL_ID(car(expr)) != cctx->loop_var_id)
        return false;
    unsigned args = cdr(expr);
    for (unsigned i = 0; i < cctx->loop_arity; i++) {
        if (!IS_PAIR(args))
            return false;
        args = cdr(args);
    }
    return args == 0;
}

// Only these leave an addressable hole: cons ends in one open cdr, append is
// a run of them. Every other operator has to be replayed at the return.
static bool trmc_op_has_hole(int64_t op, unsigned argc)
{
    return (op == PCONS && argc == 2) || (op == PAPPEND && argc >= 2);
}

// A tail-position application of a safe primitive whose last argument is the
// recursive call - the shape both modes rewrite. The operator must still
// denote the builtin here, the same shadowing check the foldable-primitive
// path makes, since a user is allowed to rebind cons or append.
//
// *operands is the whole argument list, whose last element is the call, and
// *call is that call.  Restrict the transform to binary calls.  Collapsing the
// leading operands of an n-ary call before the recursion is not generally
// equivalent: (list a b X) is not (list (list a b) X), comparisons do not
// left-fold through booleans, and even an associative primitive can observe a
// mutable operand only after X has run in the source program.
static bool trmc_classify(unsigned expr, compile_ctx *cctx, unsigned *operands,
                          unsigned *call, int64_t *op)
{
    if (!IS_PAIR(expr) || !IS_ATOM(car(expr)))
        return false;
    unsigned fn = lookup_silent(CELL_ID(car(expr)), cctx->env);
    if (fn == TOK_ERROR || !IS_BUILTIN(fn))
        return false;
    int64_t prim = CELL_ID(fn);
    if (!trmc_safe_primitive(prim))
        return false;

    unsigned args = cdr(expr);
    if (!IS_PAIR(args) || !IS_PAIR(cdr(args)) || cddr(args))
        return false;

    unsigned recursive_call = cadr(args);
    if (!trmc_is_self_call(recursive_call, cctx))
        return false;

    if (operands)
        *operands = args;
    if (call)
        *call = recursive_call;
    if (op)
        *op = prim;
    return true;
}

// What the scan learns about a body. capture_free is what separates the two
// modes: it is only HOLE that needs it, and it has to hold for the whole body
// rather than just the operands, because the base-case branch runs with the
// accumulator live too.
typedef struct {
    bool found;        // saw at least one site
    bool hole_ok;      // every site's operator leaves a hole
    bool capture_free; // nothing anywhere in the body can capture
} trmc_scan_state;

// Walk the tail positions of expr, recording what the scan finds. False only
// when the body cannot be transformed at all; anything that merely rules out
// HOLE mode clears st->capture_free instead. if and begin are followed
// because they push no environment frame, so env_depth stays 0 and the loop
// jump does not skip a POPENV. let does push one, which is why it is not
// followed here.
static bool trmc_scan_tail(unsigned expr, compile_ctx *cctx,
                           trmc_scan_state *st, int depth)
{
    if (depth > TRMC_MAX_SCAN_DEPTH)
        return false;

    unsigned operands = 0, call = 0;
    int64_t op = 0;
    if (trmc_classify(expr, cctx, &operands, &call, &op)) {
        // Each FOLD entry records its own operator; HOLE sites all fill the
        // same final cdr, so cons and append may share an accumulator too.
        st->found = true;
        if (!trmc_op_has_hole(op, list_length(operands)) ||
            !env_binding_is_immutable(CELL_ID(car(expr)), cctx->env))
            st->hole_ok = false;
        for (unsigned a = operands; IS_PAIR(cdr(a)); a = cdr(a))
            if (!trmc_capture_free(car(a), cctx, 0))
                st->capture_free = false;
        for (unsigned a = cdr(call); IS_PAIR(a); a = cdr(a))
            if (!trmc_capture_free(car(a), cctx, 0))
                st->capture_free = false;
        return true;
    }

    if (trmc_is_self_call(expr, cctx)) {
        // A plain self tail call already compiles to a jump, which carries the
        // accumulator along; it just does not add to it.
        for (unsigned a = cdr(expr); IS_PAIR(a); a = cdr(a))
            if (!trmc_capture_free(car(a), cctx, 0))
                st->capture_free = false;
        return true;
    }

    if (IS_PAIR(expr) && IS_ATOM(car(expr))) {
        int64_t kw = kw_canon(CELL_ID(car(expr)));
        if (lookup_silent(CELL_ID(car(expr)), cctx->env) == TOK_ERROR) {
            if (kw == ctx.kw_if) {
                unsigned rest = cdr(expr);
                unsigned len = list_length(rest);
                if (len < 2 || len > 3)
                    return false;
                // The test is not in tail position; the branches are.
                if (!trmc_capture_free(car(rest), cctx, 0))
                    st->capture_free = false;
                if (!trmc_scan_tail(cadr(rest), cctx, st, depth + 1))
                    return false;
                if (len == 3 && !trmc_scan_tail(caddr(rest), cctx, st, depth + 1))
                    return false;
                return true;
            }
            if (kw == ctx.kw_begin) {
                unsigned e = cdr(expr);
                if (!IS_PAIR(e))
                    return true;
                while (IS_PAIR(cdr(e))) {
                    if (!trmc_capture_free(car(e), cctx, 0))
                        st->capture_free = false;
                    e = cdr(e);
                }
                return trmc_scan_tail(car(e), cctx, st, depth + 1);
            }
            if (kw == ctx.kw_cond) {
                // Like if, cond pushes no environment frame, so a site in a
                // clause body is still at env_depth 0.
                for (unsigned c = cdr(expr); IS_PAIR(c); c = cdr(c)) {
                    unsigned clause = car(c);
                    if (!IS_PAIR(clause))
                        return false;
                    unsigned test = car(clause);
                    unsigned conseq = cdr(clause);
                    bool is_else = macros_identifier_is_core(test, cctx->env,
                                                              CF_ELSE);
                    if (!is_else && !trmc_capture_free(test, cctx, 0))
                        st->capture_free = false;
                    if (!IS_PAIR(conseq))
                        continue; // (test): the test value is the result
                    if (macros_identifier_is_core(car(conseq), cctx->env,
                                                  CF_ARROW)) {
                        // (test => receiver) applies the receiver, and a call
                        // can capture whatever the receiver expression is.
                        st->capture_free = false;
                        continue;
                    }
                    unsigned e = conseq;
                    while (IS_PAIR(cdr(e))) {
                        if (!trmc_capture_free(car(e), cctx, 0))
                            st->capture_free = false;
                        e = cdr(e);
                    }
                    if (!trmc_scan_tail(car(e), cctx, st, depth + 1))
                        return false;
                }
                return true;
            }
            if (kw == ctx.kw_lambda)
                return true; // a lambda in tail position is just a value
            if (kw == ctx.kw_let && IS_PAIR(cdr(expr)) &&
                !IS_ATOM(cadr(expr))) {
                // Plain let, not named let. The scan reads the body in the
                // enclosing compile-time environment, so it cannot see that a
                // binding here shadows something it resolved to a primitive -
                // (let ((car f)) ...) would look capture-free and would not
                // be. Rather than extend the environment during analysis,
                // give up on HOLE for these bodies; FOLD has no such
                // requirement and takes them unchanged.
                st->capture_free = false;
                for (unsigned b = cadr(expr); IS_PAIR(b); b = cdr(b))
                    if (!IS_PAIR(car(b)))
                        return false;
                unsigned e = cddr(expr);
                if (!IS_PAIR(e))
                    return true;
                while (IS_PAIR(cdr(e)))
                    e = cdr(e);
                return trmc_scan_tail(car(e), cctx, st, depth + 1);
            }
            if (kw == ctx.kw_and || kw == ctx.kw_or) {
                // Only the last operand is in tail position - compile_and_or
                // keeps the tail levels for the last only - so a site can only
                // appear there.
                unsigned e = cdr(expr);
                if (!IS_PAIR(e))
                    return true;
                while (IS_PAIR(cdr(e))) {
                    if (!trmc_capture_free(car(e), cctx, 0))
                        st->capture_free = false;
                    e = cdr(e);
                }
                return trmc_scan_tail(car(e), cctx, st, depth + 1);
            }
        }
    }

    // ((lambda (v ...) body) arg ...) in tail position - what the stdlib's own
    // let macro expands to, and the shape compile_call inlines rather than
    // building a closure for.
    //
    // The capture walk (form_captures) knows this lambda is inlined, not made
    // into a closure (inlined_lambda_application), so a loop parameter
    // mentioned under a let keeps its stack slot - which TRMC needs for the
    // accumulator's address.
    //
    // Same caveat as a let besides: the scan reads the body without these
    // bindings in scope, so it cannot tell that one shadows a name it
    // resolved to a primitive. HOLE is given up; FOLD is unaffected.
    if (IS_PAIR(expr) && form_is_core(car(expr), ctx.kw_lambda, cctx->env)) {
        unsigned fn = car(expr);
        unsigned params = IS_PAIR(cdr(fn)) ? cadr(fn) : 0;
        unsigned fn_body = IS_PAIR(cdr(fn)) ? cddr(fn) : 0;
        // Only the shape the inliner accepts: fixed arity, exact match.
        unsigned param_count = 0;
        bool ok = !IS_ATOM(params);
        for (unsigned p = params; ok && p; p = IS_PAIR(p) ? cdr(p) : 0) {
            if (IS_ATOM(p)) {
                ok = false; // rest parameter
                break;
            }
            param_count++;
        }
        if (ok && param_count == list_length(cdr(expr)) && IS_PAIR(fn_body)) {
            st->capture_free = false;
            for (unsigned a = cdr(expr); IS_PAIR(a); a = cdr(a))
                if (!trmc_capture_free(car(a), cctx, 0))
                    st->capture_free = false;
            unsigned e = fn_body;
            while (IS_PAIR(cdr(e)))
                e = cdr(e);
            return trmc_scan_tail(car(e), cctx, st, depth + 1);
        }
    }

    // Any other tail position - the base case, typically. FOLD mode does not
    // care what it is, since its accumulator is never mutated and so is never
    // reachable from a continuation captured here.
    if (!trmc_capture_free(expr, cctx, 0))
        st->capture_free = false;
    return true;
}

// Decided for the whole body before it is compiled, so TRMC_INIT can be
// emitted ahead of the loop entry point. Returns the mode, and the operator
// to use in FOLD mode.
static unsigned char trmc_body_qualifies(unsigned body, compile_ctx *cctx)
{
    // Stack locals only: the accumulator lives at bp + trmc_slot, and bp is
    // only per-invocation for functions whose parameters are stack locals.
    // An environment-frame call leaves bp pointing at the caller's window.
    if (!cctx->code->use_locals || cctx->loop_var_id < 0 ||
        cctx->loop_arity == 0 || cctx->loop_arity > 16)
        return TRMC_MODE_NONE;

    unsigned e = body;
    if (!IS_PAIR(e))
        return TRMC_MODE_NONE;

    trmc_scan_state st = {false, true, true};
    while (IS_PAIR(cdr(e))) {
        if (!trmc_capture_free(car(e), cctx, 0))
            st.capture_free = false;
        e = cdr(e);
    }
    if (!trmc_scan_tail(car(e), cctx, &st, 0) || !st.found)
        return TRMC_MODE_NONE;

    // HOLE needs stable external bindings as well as a capture-free body.
    // Mutable environments use deferred calls so later rebinding is visible.
    return (cctx->immutable_base && st.hole_ok && st.capture_free)
               ? TRMC_MODE_HOLE : TRMC_MODE_FOLD;
}

// A TAILCALL anywhere in a TRMC body would hand back the callee's value
// without closing the accumulator chain, silently truncating the list.
// trmc_body_qualifies is meant to rule that out, but it reads the body before
// macro expansion, so check what was actually emitted rather than trusting
// the pre-pass. A mismatch costs one recompile, not a wrong answer.
static bool trmc_code_has_tailcall(const code_object *code, unsigned from)
{
    for (unsigned ip = from; ip < code->code_len;) {
        unsigned size = instruction_size(code->code[ip]);
        if (size == 0 || size > code->code_len - ip)
            return true; // malformed; do not risk it
        if (code->code[ip] == OP_TAILCALL)
            return true;
        ip += size;
    }
    return false;
}

// True if code (a closure compiled inside a stack-local body) or anything
// nested in it reaches sym through the environment. A stack local has no
// environment binding, so such a reference would resolve to some outer
// binding instead. A nested lambda's own parameter of that name shadows it.
static bool formals_bind(unsigned formals, int64_t sym)
{
    for (unsigned guard = 0; formals && guard < 1000000; guard++) {
        if (IS_ATOM(formals))
            return CELL_ID(formals) == sym;
        if (!IS_PAIR(formals))
            return false;
        if (IS_ATOM(car(formals)) && CELL_ID(car(formals)) == sym)
            return true;
        formals = cdr(formals);
    }
    return false;
}

// The same of the instructions from `from` on, closures made there aside.
static bool instructions_reach_symbol(const code_object *code, unsigned from,
                                      int64_t sym)
{
    for (unsigned ip = from; ip < code->code_len;) {
        unsigned op = code->code[ip];
        unsigned size = instruction_size(op);
        if (size == 0 || size > code->code_len - ip)
            return true;
        switch (op) {
        case OP_LOOKUP:
        case OP_SET:
        case OP_SET_VOID:
            if ((int64_t)code->code[ip + 1] == sym)
                return true;
            break;
        case OP_GUARD_PRIMITIVE:
        case OP_DEFINE_ALIAS:
            if ((int64_t)code->code[ip + 2] == sym)
                return true;
            break;
        default:
            break;
        }
        ip += size;
    }
    return false;
}

static bool code_reaches_symbol(const code_object *code, int64_t sym)
{
    COMPILE_STACK_GUARD(true);
    if (!code || code->code_len > code->code_cap ||
        code->children_len > code->children_cap || !code->code ||
        (code->children_len && !code->children))
        return true; // be conservative
    if (code->params < code->const_len &&
        formals_bind(code->constants[code->params], sym))
        return false;
    if (instructions_reach_symbol(code, 0, sym))
        return true;
    for (unsigned i = 0; i < code->children_len; i++)
        if (code_reaches_symbol(code->children[i], sym))
            return true;
    return false;
}

// True if code emitted from 'from' on defines into whatever frame is current
// when it starts: a DEFINE (or alias, or syntax definition) not inside a
// PUSHENV ... POPENV of its own. The frame for the names a body defines,
// pushed by the instruction ending at body_frame_end if there is one, does
// not count as its own: what else is defined there, by a macro, may shadow a
// variable in a slot unnoticed.
static bool code_defines_outside_own_frames(const code_object *code,
                                            unsigned from,
                                            unsigned body_frame_end)
{
    unsigned depth = 0;
    for (unsigned ip = from; ip < code->code_len;) {
        unsigned op = code->code[ip];
        unsigned size = instruction_size(op);
        if (size == 0 || size > code->code_len - ip)
            return true;
        switch (op) {
        case OP_PUSHENV:
        case OP_BINDENV:
            if (ip + size == body_frame_end)
                break;
            depth++;
            break;
        case OP_POPENV:
            if (depth > 0)
                depth--;
            break;
        case OP_DEFINE:
        case OP_DEFINE_ALIAS:
        case OP_DEFINE_ALIAS_REF:
        case OP_DEFSYNTAX:
            if (depth == 0)
                return true;
            break;
        default:
            break;
        }
        ip += size;
    }
    return false;
}

// True if a closure made since children_start reaches sym by name.
static bool children_reach_symbol(const code_object *code,
                                  unsigned children_start, int64_t sym)
{
    for (unsigned i = children_start; i < code->children_len; i++)
        if (code_reaches_symbol(code->children[i], sym))
            return true;
    return false;
}

// Does a let binding in a slot, one of those from the first-th on, turn out
// to be assigned, or reached by name by one of the closures from
// children_start on?
static bool slot_bindings_unsafe(const compile_ctx *cctx, unsigned first,
                                 unsigned children_start)
{
    for (unsigned k = first; k < cctx->let_binding_count; k++) {
        const struct let_slot_binding *b = &cctx->let_bindings[k];
        if (b->assigned ||
            children_reach_symbol(cctx->code, children_start, b->var_id))
            return true;
    }
    return false;
}

// A stack-local body must not need an environment frame of its own. The
// decision to use locals is made from the unexpanded source, so check what
// was actually emitted:
// - a definition at the body's own scope (no PUSHENV around it) would land
//   in the closure's environment - for a top-level procedure, the global
//   one - e.g. from a macro that expands into define or define-values;
// - a closure created in the body that reaches a parameter by name would
//   find an outer binding, since the parameter lives only in a stack slot.
// compile_lambda_application checks each let scope that uses slots the same
// way.
static bool locals_body_needs_environment(const code_object *code,
                                          unsigned body_start,
                                          unsigned children_start,
                                          unsigned body_frame_end,
                                          unsigned params)
{
    if (code_defines_outside_own_frames(code, body_start, body_frame_end))
        return true;
    unsigned p = params;
    for (; IS_PAIR(p); p = cdr(p)) {
        if (IS_ATOM(car(p)) &&
            children_reach_symbol(code, children_start, CELL_ID(car(p))))
            return true;
    }
    // A rest parameter is the improper tail of the formals.
    if (IS_ATOM(p) && children_reach_symbol(code, children_start, CELL_ID(p)))
        return true;
    return false;
}

// The name compile_lambda gives the code object of procedure_name_expr:
// define, letrec and named let set it around compiling a binding's value, so
// only a lambda that IS the value is named - (define f (let (...) (lambda
// ...))) stays anonymous, as in MIT. compile_lambda clears it on use, so a
// lambda nested in the value can never pick it up.
static unsigned procedure_name_expr;
static int64_t procedure_name_id = -1;

static compile_result compile_named_value(unsigned value, unsigned name,
                                          compile_ctx *cctx)
{
    GC_GUARD;
    unsigned saved_expr = procedure_name_expr;
    int64_t saved_id = procedure_name_id;
    gc_protect(&saved_expr);
    procedure_name_expr = value;
    procedure_name_id = IS_ATOM(name) ? CELL_ID(name) : -1;
    gc_protect(&procedure_name_expr);
    compile_result result = compile_expr_internal(value, cctx);
    procedure_name_expr = saved_expr;
    procedure_name_id = saved_id;
    return result;
}

// Record a procedure's name and where it was read. The position comes from
// the reader (keyed by the body list, which define and named let pass on
// unchanged); a lambda a macro built has a fresh body, so it gets the
// position of the code it is compiled within instead.
static void note_procedure_source(code_object *code, int64_t name_id,
                                  unsigned body, compile_ctx *parent)
{
    source_info info;
    bool found = reader_source_info(body, &info);
    if (name_id < 0 && found)
        name_id = info.name;
    const char *file = NULL;
    if (found && info.line) {
        file = info.file;
        code->source_line = info.line;
    } else if (parent && parent->code) {
        file = code_file(parent->code);
        code->source_line =
            code_line_at(parent->code, parent->code->code_len);
    }
    const char *name = atom_name(name_id);
    if (!name && !file)
        return;
    code_source *src = code_source_of(code);
    if (!src)
        return;
    src->name = name;
    src->file = file;
}

static compile_result compile_lambda(unsigned expr, compile_ctx *cctx)
{
    GC_GUARD;
    unsigned rest = cdr(expr);
    if (!IS_PAIR(rest))
        return emit_syntax_error(cctx, "lambda: expected formals and body");
    unsigned params = car(rest);
    unsigned body = cdr(rest);
    int64_t name_id = -1;
    if (procedure_name_expr && procedure_name_expr == expr) {
        name_id = procedure_name_id;
        procedure_name_expr = 0;
    }

    // Create compile-time environment that shadows lambda parameters
    // This prevents the compiler from inlining builtins that are shadowed
    // by lambda parameters (e.g., (lambda (exit) (exit 'x)) should not
    // call the exit primitive)
    unsigned lambda_env = cctx->env;

    gc_protect(&params);
    gc_protect(&body);
    gc_protect(&lambda_env);

    if (!body || !list_length_checked(body, NULL, "lambda"))
        return emit_syntax_error(cctx, "lambda: invalid syntax");
    if (!lower_optional_formals(&params, &body) || !lambda_params_valid(params))
        return emit_syntax_error(cctx, "lambda: invalid formals");

    // Build a dummy frame with parameters as vars, all bound to 0
    unsigned arity = 0;
    bool has_rest = false;
    {
        GC_GUARD;
        unsigned vars = 0, vals = 0;
        gc_protect(&vars);
        gc_protect(&vals);
        unsigned vars_tail = 0, vals_tail = 0;
        gc_protect(&vars_tail);
        gc_protect(&vals_tail);

        unsigned p = params;
        gc_protect(&p);
        for (; p; p = cdr(p)) {
            has_rest = !IS_PAIR(p);
            unsigned var = has_rest ? p : car(p);
            unsigned vc = alloc_cons(var, 0);
            gc_protect(&vc);
            unsigned ac = alloc_cons(0, 0); // dummy value
            if (!vars) {
                vars = vc;
                vals = ac;
            } else {
                cell_set_cdr(vars_tail, vc);
                cell_set_cdr(vals_tail, ac);
            }
            vars_tail = vc;
            vals_tail = ac;
            gc_unprotect(1);
            if (has_rest)
                break;
            arity++;
        }

        gc_unprotect(1);

        if (vars)
            lambda_env = extend_env(vars, vals, lambda_env);
    }

    // Create new compilation context for lambda body with shadowed params
    compile_ctx *lambda_cctx = cctx_new(cctx, lambda_env);
    if (!lambda_cctx) {
        emit(cctx, OP_HALT);
        return dynamic_result();
    }
    lambda_cctx->tail_levels = 1;

    // Pick up loop info staged by an enclosing letrec. Only the letrec
    // binding's own lambda may take it (loop_pending); lambdas nested inside
    // the loop body must NOT inherit it, or their tail calls to the loop
    // variable would compile as self-jumps into the wrong code object.
    if (cctx->loop_pending && cctx->loop_var_id >= 0) {
        lambda_cctx->loop_var_id = cctx->loop_var_id;
        lambda_cctx->loop_params = cctx->loop_params;
        lambda_cctx->loop_arity = cctx->loop_arity;
        // Clear parent's loop info so it doesn't leak to other children
        cctx->loop_var_id = -1;
        cctx->loop_pending = false;
    }

    note_procedure_source(lambda_cctx->code, name_id, body, cctx);

    // Store params in constant pool so they survive GC
    lambda_cctx->code->params = code_add_const(lambda_cctx->code, params);
    lambda_cctx->code->arity = arity;
    lambda_cctx->code->has_rest = has_rest;
    unsigned optional_max;
    if (has_rest && lowered_optional_max_arity(params, &optional_max))
        lambda_cctx->code->optional_max_plus_one = optional_max + 1;
    // A self tail call compiled as a jump (or TRMC) re-enters with exactly
    // arity arguments, which would skip packing the rest list.
    if (has_rest)
        lambda_cctx->loop_var_id = -1;

    // Stack locals: keep params on VM stack for direct access (LOCAL_GET)
    // instead of in environment frames. Only for fixed-arity functions where
    // no parameter is captured by an inner closure or assigned (see the
    // prediction walks above). A procedure without parameters qualifies too:
    // its let bindings can use slots.
    // A rest parameter takes one more slot, holding the list of the extra
    // arguments (vm_apply packs it before the call).
    unsigned local_slots = arity + (has_rest ? 1 : 0);
    if (local_slots <= 8) {
        unsigned slot = 0;
        unsigned p = params;
        for (; p && IS_PAIR(p); p = cdr(p), slot++)
            lambda_cctx->local_ids[slot] = CELL_ID(car(p));
        if (has_rest && IS_ATOM(p))
            lambda_cctx->local_ids[slot++] = CELL_ID(p);
        bool can_use_locals =
            !stack_unsafe_bits(body, lambda_cctx->local_ids, slot, true,
                               lambda_env);
        if (can_use_locals) {
            lambda_cctx->num_locals = (int)local_slots;
            lambda_cctx->code->use_locals = true;
            lambda_cctx->locals_env_len = compile_env_length(lambda_env);
            lambda_cctx->let_slots = true;
        }
    }

    // compile_begin leaves its scope frames on the context's environment, so
    // a recompile below must start again from the lambda's own environment.
    unsigned body_start = lambda_cctx->code->code_len;
    unsigned body_env = lambda_cctx->env;
    gc_protect(&body_env);
    unsigned body_known = lambda_cctx->known_lambdas;
    gc_protect(&body_known);
    unsigned children_start = lambda_cctx->code->children_len;
    bool allow_trmc = true;
    unsigned let_attempts = 0;

    // Compile the body, and again whenever what was emitted shows that a
    // decision made beforehand from the source was wrong. Each retry gives
    // up something, so this ends: banned let scopes (bounded attempts, then
    // no let slots at all), then stack locals, then TRMC.
    for (;;) {
        code_truncate(lambda_cctx->code, body_start, children_start);
        lambda_cctx->env = body_env;
        lambda_cctx->known_lambdas = body_known;
        lambda_cctx->env_depth = 0;
        lambda_cctx->tail_levels = 1;
        lambda_cctx->locals_assigned = false;
        lambda_cctx->let_slot_retry = false;
        lambda_cctx->let_scope = 0;
        lambda_cctx->let_scope_children = 0;
        lambda_cctx->let_binding_count = 0;

        // Tail recursion modulo cons. Decided before the body is compiled,
        // since TRMC_INIT has to sit ahead of the loop entry point.
        unsigned char trmc_mode = allow_trmc
                                      ? trmc_body_qualifies(body, lambda_cctx)
                                      : TRMC_MODE_NONE;
        lambda_cctx->trmc_mode = trmc_mode;
        lambda_cctx->code->trmc_mode = trmc_mode;
        if (trmc_mode != TRMC_MODE_NONE) {
            lambda_cctx->trmc_slot = (unsigned)lambda_cctx->num_locals;
            lambda_cctx->code->trmc_slot = lambda_cctx->trmc_slot;
            emit(lambda_cctx, OP_TRMC_INIT);
        }
        // Self tail calls jump here, not to ip 0: re-running TRMC_INIT would
        // discard the accumulator. Set unconditionally so the loop
        // optimization stops assuming nothing is ever emitted before the
        // body.
        lambda_cctx->loop_start = lambda_cctx->code->code_len;

        // Let slots follow the parameters and the TRMC accumulator. Their
        // count is known only once the body is compiled, so the reservation
        // is patched afterwards (and dropped by the peephole pass if zero).
        // It sits at the loop entry, so a self call clears them too.
        unsigned reserve_operand = 0;
        if (lambda_cctx->let_slots) {
            unsigned base = (unsigned)lambda_cctx->num_locals +
                            (trmc_mode == TRMC_MODE_HOLE   ? 2
                             : trmc_mode == TRMC_MODE_FOLD ? 1
                                                           : 0);
            lambda_cctx->let_slot_base = base;
            lambda_cctx->let_slot_next = base;
            lambda_cctx->let_slot_max = base;
            emit2(lambda_cctx, OP_RESERVE_LOCALS, 0);
            reserve_operand = lambda_cctx->code->code_len - 1;
        }

        compile_body(body, lambda_cctx);

        if (lambda_cctx->let_slot_retry) {
            // A let scope needs an environment frame after all, or a loop a
            // closure, and is now banned. Its path is the same in the next
            // attempt (the same source compiles in the same order), but give
            // up on let slots for this body rather than loop if it somehow
            // is not.
            if (++let_attempts >= 4 || !lambda_cctx->let_slots) {
                lambda_cctx->let_slots = false;
                lambda_cctx->let_scope_ban_count = 0;
            }
            continue;
        }
        if (lambda_cctx->code->use_locals &&
            (lambda_cctx->locals_assigned ||
             locals_body_needs_environment(
                 lambda_cctx->code, body_start, children_start,
                 lambda_cctx->body_frame_end, params))) {
            // See locals_body_needs_environment and compile_set: the
            // pre-pass over the source chose stack locals, but the expanded
            // body needs the parameters in an environment frame. Compile it
            // again that way.
            lambda_cctx->code->use_locals = false;
            lambda_cctx->num_locals = -1;
            lambda_cctx->let_slots = false;
            continue;
        }
        if (trmc_mode != TRMC_MODE_NONE &&
            trmc_code_has_tailcall(lambda_cctx->code, body_start)) {
            // See trmc_code_has_tailcall. trmc_call_opcode should have kept
            // every tail call in this body out of TAILCALL form, so reaching
            // here means some path emitted one anyway. Throw the body away
            // and compile it again plainly rather than return a truncated
            // result.
            allow_trmc = false;
            continue;
        }
        if (reserve_operand)
            code_patch(lambda_cctx->code, reserve_operand,
                       lambda_cctx->let_slot_max - lambda_cctx->let_slot_base);
        break;
    }

    if (lambda_cctx->code->use_locals) {
        emit2(lambda_cctx, OP_RETURN_LOCALS, lambda_cctx->num_locals);
    } else {
        emit(lambda_cctx, OP_RETURN);
    }

    // Add child code object
    unsigned child_idx = code_add_child(cctx->code, lambda_cctx->code);

    // Emit closure creation in parent
    emit2(cctx, OP_CLOSURE, child_idx);

    cctx_free(lambda_cctx);

    // Lambdas are never compile-time constants (they capture environment)
    return dynamic_result();
}

// Helper to check if an expression is an internal define
// Returns the variable name if it's a define, 0 otherwise
static unsigned is_internal_define(unsigned expr, unsigned env)
{
    if (!IS_PAIR(expr))
        return 0;
    if (!form_is_core(expr, ctx.kw_define, env))
        return 0;
    if (!IS_PAIR(cdr(expr)))
        return 0;
    unsigned second = cadr(expr);
    // (define (name params...) body...) or (define name expr). A name that
    // is no identifier is left to compile_define to report: bound into the
    // compile-time frame it corrupted that frame for every later define.
    unsigned name = IS_PAIR(second) ? car(second) : second;
    return identifier_valid(name) ? name : 0;
}

// Splice nested begins while collecting the leading definitions. Return
// false at the first expression so callers stop scanning the enclosing body.
static bool collect_internal_defines(unsigned body, unsigned env,
                                     unsigned *names)
{
    COMPILE_STACK_GUARD(false);
    GC_GUARD;
    gc_protect(&body);
    gc_protect(&env);

    while (IS_PAIR(body)) {
        unsigned expr = car(body);
        gc_protect(&expr);

        // Check for direct define
        unsigned name = is_internal_define(expr, env);
        if (name) {
            gc_protect(&name);
            *names = alloc_cons(name, *names);
            gc_unprotect(1);
            body = cdr(body);
            gc_unprotect(1);
            continue;
        }

        // A begin can contain more begins, all in the same definition scope.
        if (IS_PAIR(expr) && IS_KEYWORD(car(expr), ctx.kw_begin) &&
            !is_keyword_shadowed(CELL_ID(car(expr)), env)) {
            if (collect_internal_defines(cdr(expr), env, names)) {
                body = cdr(body);
                gc_unprotect(1);
                continue;
            }
        }

        // define-syntax is a definition too (R7RS 5.3, 5.4): the defines
        // after it share the body's scope. Stopping here left them out of
        // the compile-time frame, so a macro defined first resolved their
        // names past the body - to a global, or to nothing at all.
        if (IS_PAIR(expr) && IS_KEYWORD(car(expr), ctx.kw_define_syntax) &&
            !is_keyword_shadowed(CELL_ID(car(expr)), env)) {
            body = cdr(body);
            gc_unprotect(1);
            continue;
        }

        return false;
    }
    return body == 0;
}

// The atoms in a list, each once.
static unsigned distinct_atoms(unsigned atoms)
{
    GC_GUARD;
    unsigned distinct = 0;
    gc_protect(&atoms);
    gc_protect(&distinct);
    for (; atoms; atoms = cdr(atoms))
        if (!atom_list_contains_id(distinct, CELL_ID(car(atoms))))
            distinct = alloc_cons(car(atoms), distinct);
    return distinct;
}

// Internal definitions may be nested inside any number of begin forms.
static unsigned scan_internal_defines(unsigned body, unsigned env)
{
    GC_GUARD;
    unsigned names = 0;
    gc_protect(&names);
    collect_internal_defines(body, env, &names);
    return names;
}

// Helper to extend compile-time env with a list of variable names
// Build a frame of non-builtin placeholders from names or binding forms.
static unsigned extend_compile_env_frame(unsigned env, unsigned entries,
                                         bool binding_forms)
{
    GC_GUARD;
    gc_protect(&env);
    gc_protect(&entries);
    unsigned vars = 0, vals = 0;
    gc_protect(&vars);
    gc_protect(&vals);
    for (; entries; entries = cdr(entries)) {
        unsigned name = car(entries);
        if (binding_forms)
            name = car(name);
        vars = alloc_cons(name, vars);
        vals = alloc_cons(0, vals);
    }
    return extend_env(vars, vals, env);
}

static unsigned extend_compile_env_with_names(unsigned env, unsigned names)
{
    return names ? extend_compile_env_frame(env, names, false) : env;
}

// True if a define-syntax appears among a body's forms, spliced begins
// included. Only such a body needs a pending-defines record (see
// pending_defines_marker_id).
static bool body_has_define_syntax(unsigned exprs, unsigned env)
{
    COMPILE_STACK_GUARD(true);
    for (unsigned e = exprs; IS_PAIR(e); e = cdr(e)) {
        unsigned form = car(e);
        if (!IS_PAIR(form))
            continue;
        if (IS_KEYWORD(car(form), ctx.kw_define_syntax) &&
            !is_keyword_shadowed(CELL_ID(car(form)), env))
            return true;
        if (IS_KEYWORD(car(form), ctx.kw_begin) &&
            !is_keyword_shadowed(CELL_ID(car(form)), env) &&
            proper_list_silent(cdr(form)) &&
            body_has_define_syntax(cdr(form), env))
            return true;
    }
    return false;
}

// expr, one form of a body, has just been compiled. If it defines names a
// define-syntax earlier in the body was waiting for, the defines have now run
// at this point of the code, so emit the deferred aliases here and drop the
// names from the pending list.
static void emit_pending_define_aliases(compile_ctx *cctx, unsigned pending,
                                        unsigned expr)
{
    GC_GUARD;
    gc_protect(&pending);
    unsigned defined = 0;
    gc_protect(&defined);
    unsigned name = is_internal_define(expr, cctx->env);
    if (name && IS_ATOM(name))
        defined = alloc_cons(name, 0);
    else if (IS_PAIR(expr) && IS_KEYWORD(car(expr), ctx.kw_begin) &&
             !is_keyword_shadowed(CELL_ID(car(expr)), cctx->env))
        defined = scan_internal_defines(cdr(expr), cctx->env);
    if (!defined)
        return;

    unsigned kept_names = 0, kept_aliases = 0;
    gc_protect(&kept_names);
    gc_protect(&kept_aliases);
    unsigned p = car(pending);
    gc_protect(&p);
    for (; p; p = cdr(p)) {
        if (!atom_list_contains_id(defined, CELL_ID(car(p))))
            kept_names = alloc_cons(car(p), kept_names);
    }
    for (p = cdr(pending); p; p = cdr(p)) {
        unsigned entry = car(p); // (var . gensym)
        int64_t var_id = CELL_ID(car(entry));
        if (!atom_list_contains_id(defined, var_id)) {
            kept_aliases = alloc_cons(entry, kept_aliases);
            continue;
        }
        int64_t gensym_id = CELL_ID(cdr(entry));
        int local_slot = find_stack_local_slot(cctx, var_id);
        if (local_slot >= 0) {
            emit_local_get_slot(cctx, local_slot);
            emit2(cctx, OP_DEFINE, gensym_id);
        } else {
            emit3(cctx, OP_DEFINE_ALIAS, gensym_id, var_id);
        }
    }
    cell_set_car(pending, kept_names);
    cell_set_cdr(pending, kept_aliases);
}

// The members of ids[0..n), names that body defines, that cannot live in a
// stack slot: besides those a let could not keep in one, the ones that could
// be read before their definition has run, which has to be noticed. Such a
// name occurs in an earlier definition or in its own initializer.
static var_mask body_unsafe_bits(unsigned body, const int64_t *ids, unsigned n,
                                 unsigned env)
{
    var_mask undefined = var_mask_all(n);
    var_mask hit = stack_unsafe_bits(body, ids, n, true, env);
    for (unsigned e = body; e && undefined; e = cdr(e)) {
        unsigned form = car(e);
        unsigned name = is_internal_define(form, env);
        // Any other form is a begin around definitions, or follows them all.
        hit |= contains_reference_bits(name ? cddr(form) : form, ids,
                                       undefined);
        if (name)
            undefined &= ~id_bits(CELL_ID(name), ids, undefined);
    }
    return hit;
}

// Give each of the names that body defines and that can be in a stack slot
// one. The others, as a list, and their number.
static unsigned slot_body_names(compile_ctx *cctx, unsigned body,
                                unsigned names, unsigned *count)
{
    GC_GUARD;
    gc_protect(&names);
    unsigned framed = 0;
    gc_protect(&framed);
    int64_t ids[VAR_MASK_BITS];
    unsigned n = 0;
    for (unsigned p = names; p && n < VAR_MASK_BITS; p = cdr(p))
        ids[n++] = CELL_ID(car(p));
    var_mask unsafe = body_unsafe_bits(body, ids, n, cctx->env);
    unsigned frame_pos = compile_env_length(cctx->env) + 1;
    *count = 0;
    for (unsigned k = 0; names; names = cdr(names), k++) {
        if (k < n && !(unsafe >> k & 1) &&
            cctx->let_slot_next < LET_SLOT_LIMIT &&
            let_binding_push(cctx, frame_pos, ids[k], cctx->let_slot_next)) {
            cctx->let_slot_next++;
        } else {
            framed = alloc_cons(car(names), framed);
            ++*count;
        }
    }
    if (cctx->let_slot_next > cctx->let_slot_max)
        cctx->let_slot_max = cctx->let_slot_next;
    return framed;
}

// A <body>: a lambda's, or a let-family form's (not let-syntax's, which the
// interpreter runs form by form too). Its leading internal definitions are
// one letrec* scope, so each name is bound - unassigned - from the start of
// the body, in a frame of the body's own, and reading it before its
// definition has run is an "Unassigned variable" error, as in the
// interpreter (which binds them all up front, macros.c) and MIT Scheme. The
// definitions themselves then assign (emit_definition). In a stack-local
// body the names that can have slots, as let's can, need no frame.
// A begin spliced into a body or at top level is no scope of its own and is
// compiled by compile_begin directly.
static compile_result compile_body(unsigned body, compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&body);
    unsigned outer_names = cctx->body_names;
    unsigned outer_depth = cctx->body_depth;
    gc_protect(&outer_names);
    unsigned outer_slot_next = cctx->let_slot_next;
    unsigned outer_binding_count = cctx->let_binding_count;
    unsigned children_start = cctx->code->children_len;

    cctx->body_names = proper_list_silent(body)
                           ? distinct_atoms(
                                 scan_internal_defines(body, cctx->env))
                           : 0;
    unsigned framed = cctx->body_names, framed_count = 0;
    gc_protect(&framed);
    FORLIST(n, framed) { framed_count++; }
    uint64_t scope = 0;
    struct let_scope outer_scope = {0, 0};
    bool in_scope = framed && cctx->let_slots;
    if (in_scope) {
        scope = let_scope_enter(cctx, &outer_scope);
        if (!let_scope_banned(cctx, scope) &&
            !body_has_define_syntax(body, cctx->env))
            framed = slot_body_names(cctx, body, framed, &framed_count);
    }
    unsigned frame_end = 0;
    if (framed) {
        for (unsigned i = 0; i < framed_count; i++)
            emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNASSIGNED));
        emit_bindenv(cctx, framed, framed_count);
        frame_end = cctx->code->code_len;
    }
    cctx->body_depth = cctx->env_depth;

    compile_result result = compile_begin(body, cctx);

    if (framed)
        emit_popenv(cctx);
    if (cctx->body_names)
        result = dynamic_result();
    if (in_scope) {
        // Check the predictions against what was emitted.
        if (slot_bindings_unsafe(cctx, outer_binding_count, children_start))
            let_scope_ban(cctx, scope);
        let_scope_leave(cctx, &outer_scope);
        cctx->let_binding_count = outer_binding_count;
        cctx->let_slot_next = outer_slot_next;
    }
    cctx->body_names = outer_names;
    cctx->body_depth = outer_depth;
    cctx->body_frame_end = frame_end;
    return result;
}

// Bind name, defined here, to the value on top of the stack, and pop it: one
// of the leading definitions of a body has its place already.
static void emit_definition(compile_ctx *cctx, unsigned name)
{
    int64_t id = CELL_ID(name);
    if (cctx->env_depth != cctx->body_depth ||
        !atom_list_contains_id(cctx->body_names, id)) {
        emit2(cctx, OP_DEFINE, id);
        return;
    }
    int slot = find_stack_local_slot(cctx, id);
    if (slot >= 0)
        emit2(cctx, OP_LOCAL_SET_VOID, (unsigned)slot);
    else
        emit2(cctx, OP_INIT, id);
}

// Compile sequence of expressions
static compile_result compile_begin(unsigned exprs, compile_ctx *cctx)
{
    if (!list_length_checked(exprs, NULL, "begin"))
        return emit_syntax_error(cctx, "begin: invalid syntax");

    if (!exprs) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC)); // unspecified
        return const_result(CELL_UNSPECIFIC);
    }

    // Scan for internal defines and extend compile-time environment
    // This ensures defines shadow any macros from enclosing scopes.
    // The extension deliberately persists past this function: spliced
    // define-syntax bindings must stay visible to later forms compiled in
    // this context (see the empty-syntax-binding splice tests).
    GC_GUARD;
    gc_protect(&exprs);
    unsigned internal_defs = scan_internal_defines(exprs, cctx->env);
    gc_protect(&internal_defs);

    if (internal_defs) {
        cctx->env = extend_compile_env_with_names(cctx->env, internal_defs);
        // At top level these placeholders stand for globals the defines
        // will create (a file's consecutive top-level forms compile as one
        // such begin). Mark the frame so macro hygiene treats a name bound
        // only here as the global it becomes, not as a use-site local: a
        // helper defined after the macro that calls it was renamed to an
        // unbound gensym, and a literal defined after its macro failed to
        // match. See macros_toplevel_defines_marker_id.
        if (!cctx->parent && cctx->env_depth == 0) {
            // The id first: making it the first time allocates, which
            // would collect the marker cell from under us.
            int64_t marker_id = macros_toplevel_defines_marker_id();
            unsigned marker = alloc();
            CELL_TYPE(marker) = BT_ATOM;
            CELL_ID(marker) = marker_id;
            defvar(marker, ctx.atom_true, cctx->env);
        }
    }
    unsigned syntax_frame = alloc_cons(0, 0);
    gc_protect(&syntax_frame);
    cctx->env = alloc_cons(syntax_frame, cctx->env);

    // A define-syntax here may refer to defines after it; record their names
    // in this body's syntax frame (see pending_defines_marker_id). A begin
    // spliced into a body that has a record adds its names to that one.
    unsigned pending = pending_defines_record(cctx);
    gc_protect(&pending);
    if (pending) {
        unsigned n = internal_defs;
        gc_protect(&n);
        for (; n; n = cdr(n)) {
            unsigned names = alloc_cons(car(n), car(pending));
            cell_set_car(pending, names);
        }
        gc_unprotect(1);
    } else if (internal_defs && body_has_define_syntax(exprs, cctx->env)) {
        pending = alloc_cons(internal_defs, 0);
        unsigned owner = pending_defines_owner(cctx);
        gc_protect(&owner);
        unsigned binding = alloc_cons(owner, pending);
        gc_protect(&binding);
        int64_t marker_id = pending_defines_marker_id(); // may allocate
        unsigned marker = alloc();
        CELL_TYPE(marker) = BT_ATOM;
        CELL_ID(marker) = marker_id;
        defvar(marker, binding, cctx->env);
        gc_unprotect(2);
    }

    unsigned tail = cctx->tail_levels;
    compile_result result = dynamic_result();
    bool had_prior_expr = false;

    while (exprs) {
        bool is_last = !cdr(exprs);
        cctx->tail_levels = is_last ? tail : 0;

        result = compile_expr_internal(car(exprs), cctx);

        if (!is_last) {
            emit(cctx, OP_POP); // Discard non-final values
            had_prior_expr = true;
        }
        if (pending) {
            if (cdr(pending))
                had_prior_expr = true; // code may follow the value; no folding
            emit_pending_define_aliases(cctx, pending, car(exprs));
        }

        exprs = cdr(exprs);
    }

    // A multi-expression begin may contain effects before the final value.
    // Reporting the final value as a constant lets outer folds erase those
    // effects by rewinding emitted bytecode.
    return had_prior_expr ? dynamic_result() : result;
}

// Helper to extend compile-time environment with variable bindings
// This prevents primitive inlining for shadowed variables
static unsigned extend_compile_env(unsigned env, unsigned bindings)
{
    return extend_compile_env_frame(env, bindings, true);
}

static unsigned extend_compile_env_with_binding(unsigned env, unsigned name)
{
    GC_GUARD;
    gc_protect(&env);
    gc_protect(&name);
    unsigned vals = alloc_cons(0, 0);
    gc_protect(&vals);
    unsigned vars = alloc_cons(name, 0);
    return extend_env(vars, vals, env);
}

static compile_result compile_named_let(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 3, UINT_MAX, "let"))
        return emit_syntax_error(cctx, "let: invalid syntax");

    unsigned name = cadr(expr);
    unsigned bindings = caddr(expr);
    unsigned body = cdddr(expr);
    if (!identifier_valid(name) || !binding_list_valid(bindings, "let") ||
        !list_length_checked(body, NULL, "let"))
        return emit_syntax_error(cctx, "let: invalid named let syntax");

    GC_GUARD;
    gc_protect(&name);
    gc_protect(&bindings);
    gc_protect(&body);

    unsigned params = 0, args = 0;
    gc_protect(&params);
    gc_protect(&args);
    unsigned argc = let_bindings_split(bindings, &params, &args);
    unsigned tail = cctx->tail_levels;
    cctx->tail_levels = 0;

    unsigned a = args;
    gc_protect(&a);
    while (a) {
        compile_expr_internal(car(a), cctx);
        a = cdr(a);
    }
    gc_unprotect(1);

    // Bound but unassigned until the SET below: the lambda is its init.
    emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNASSIGNED));
    emit_bindenv(cctx, alloc_cons(name, 0), 1);

    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);

    cctx->env = extend_compile_env_with_binding(cctx->env, name);

    unsigned lambda_tail = 0, lambda_expr = 0;
    gc_protect(&lambda_tail);
    gc_protect(&lambda_expr);
    lambda_tail = alloc_cons(params, body);
    lambda_expr = alloc_cons(atom_from_string("lambda"), lambda_tail);
    procedure_name_expr = lambda_expr;
    procedure_name_id = CELL_ID(name);
    compile_lambda(lambda_expr, cctx);
    procedure_name_expr = 0;
    emit(cctx, OP_DUP);
    emit2(cctx, OP_INIT, CELL_ID(name));
    emit2(cctx, OP_CALL, argc);

    cctx->env = saved_env;
    cctx->tail_levels = tail;
    emit_popenv(cctx);

    return dynamic_result();
}

// (let ((var val) ...) body...)
static compile_result compile_let(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, UINT_MAX, "let"))
        return emit_syntax_error(cctx, "let: invalid syntax");

    unsigned bindings = cadr(expr);
    if (IS_ATOM(bindings))
        return compile_named_let(expr, cctx);

    unsigned body = cddr(expr);
    if (!binding_list_valid(bindings, "let") ||
        !list_length_checked(body, NULL, "let"))
        return emit_syntax_error(cctx, "let: invalid syntax");

    GC_GUARD;
    gc_protect(&bindings);
    gc_protect(&body);

    // Count bindings
    unsigned count = 0;
    FORLIST(b, bindings) { count++; }

    unsigned tail = cctx->tail_levels;

    // Compile all values first (in current environment)
    cctx->tail_levels = 0;
    unsigned bind_cursor = bindings;
    gc_protect(&bind_cursor);
    while (bind_cursor) {
        compile_expr_internal(cadr(car(bind_cursor)), cctx);
        bind_cursor = cdr(bind_cursor);
    }
    gc_unprotect(1);

    emit_bindenv(cctx, binding_names(bindings), count);

    // Extend compile-time environment for body compilation
    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);
    cctx->env = extend_compile_env(cctx->env, bindings);

    // Track lambda bindings for escape analysis inlining
    // Save and extend known_lambdas for bindings of form (var (lambda ...))
    // Only track non-self-referential lambdas (self-ref needs letrec semantics)
    unsigned saved_known = cctx->known_lambdas;
    gc_protect(&saved_known);
    unsigned b = bindings;
    gc_protect(&b);
    for (; b; b = cdr(b)) {
        unsigned binding = car(b);
        unsigned var = car(binding);
        unsigned val_expr = cadr(binding);

        // Check if value is a lambda expression
        if (form_is_core(val_expr, ctx.kw_lambda, cctx->env)) {
            // Only inline if the lambda doesn't reference the bound variable
            // (self-referential lambdas need letrec semantics to work)
            unsigned lambda_body = cddr(val_expr);
            if (!contains_reference(lambda_body, CELL_ID(var)))
                register_known_lambda(cctx, var, val_expr);
        }
    }
    gc_unprotect(1);

    // Compile body in the same tail context as the let expression.
    cctx->tail_levels = tail;
    compile_result result = compile_body(body, cctx);

    // Restore compile-time environment and known_lambdas
    cctx->env = saved_env;
    cctx->known_lambdas = saved_known;

    // Pop environment frame
    emit_popenv(cctx);

    // let introduces bindings, so result is dynamic even if body is constant
    (void)result;
    return dynamic_result();
}

// (let* ((var val) ...) body...)
static compile_result compile_letstar(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, UINT_MAX, "let*"))
        return emit_syntax_error(cctx, "let*: invalid syntax");

    unsigned bindings = cadr(expr);
    unsigned body = cddr(expr);
    if (!binding_list_valid(bindings, "let*") ||
        !list_length_checked(body, NULL, "let*"))
        return emit_syntax_error(cctx, "let*: invalid syntax");

    GC_GUARD;
    gc_protect(&bindings);
    gc_protect(&body);

    // Save original compile-time environment
    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);

    unsigned tail = cctx->tail_levels;

    // Each binding has a frame of its own, for the bindings after it and the
    // body to run in. Without any, the body has a frame for its definitions.
    cctx->tail_levels = 0;
    unsigned frames = 0;
    unsigned b = bindings;
    gc_protect(&b);
    for (; b; b = cdr(b), frames++) {
        unsigned binding = car(b);
        gc_protect(&binding);
        compile_expr_internal(cadr(binding), cctx);
        emit_bindenv(cctx, alloc_cons(car(binding), 0), 1);

        // Extend compile-time env with this binding for next iteration
        cctx->env = extend_compile_env_with_binding(cctx->env, car(binding));
        gc_unprotect(1);
    }
    gc_unprotect(1);
    if (!frames) {
        emit_pushenv(cctx);
        frames++;
    }

    // Compile body in the same tail context as the let* expression.
    cctx->tail_levels = tail;
    compile_body(body, cctx);

    // Restore compile-time environment
    cctx->env = saved_env;

    while (frames--)
        emit_popenv(cctx);

    return dynamic_result();
}

// (letrec ((var val) ...) body...)
static bool single_lambda_letrec(unsigned expr, unsigned env, unsigned *name,
                                 unsigned *lambda, unsigned *body);
static bool compile_loop_in_place(unsigned name, unsigned lambda,
                                  unsigned args, bool name_in_args,
                                  compile_ctx *cctx);

static compile_result compile_letrec(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, UINT_MAX, "letrec"))
        return emit_syntax_error(cctx, "letrec: invalid syntax");

    unsigned bindings = cadr(expr);
    unsigned body = cddr(expr);
    if (!binding_list_valid(bindings, "letrec") ||
        !list_length_checked(body, NULL, "letrec"))
        return emit_syntax_error(cctx, "letrec: invalid syntax");

    // (letrec ((name (lambda ...))) (name arg ...)): what do becomes.
    unsigned loop_name, loop_lambda, loop_call;
    if (single_lambda_letrec(expr, cctx->env, &loop_name, &loop_lambda,
                             &loop_call) &&
        IS_PAIR(loop_call) && IS_ATOM(car(loop_call)) &&
        CELL_ID(car(loop_call)) == CELL_ID(loop_name) &&
        compile_loop_in_place(loop_name, loop_lambda, cdr(loop_call), true,
                              cctx))
        return dynamic_result();

    GC_GUARD;
    gc_protect(&bindings);
    gc_protect(&body);

    unsigned binding_count = 0;
    // Can code of the program's run, and capture a continuation, before all
    // variables have their values?
    bool inits_run = false;
    FORLIST(b, bindings)
    {
        binding_count++;
        inits_run = inits_run || !form_is_core(cadr(car(b)), ctx.kw_lambda,
                                               cctx->env);
    }

    // Bind all variables, unassigned until their inits run, so reading one
    // early reports "Unassigned variable" (see CELL_UNASSIGNED).
    for (unsigned i = 0; i < binding_count; i++)
        emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNASSIGNED));
    emit_bindenv(cctx, binding_names(bindings), binding_count);

    // Mark this frame as letrec for continuation save/restore
    if (inits_run)
        emit2(cctx, OP_LETREC_MARK, binding_count);

    // Extend compile-time environment with all bindings
    // (letrec bindings are mutually recursive, all visible during value compilation)
    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);
    cctx->env = extend_compile_env(cctx->env, bindings);

    // Save tail position from enclosing context
    unsigned tail = cctx->tail_levels;

    // Detect loop pattern: single binding of form (loop (lambda (params) body))
    // Pass loop info to the lambda compiler so recursive tail calls become SET+JUMP
    int64_t loop_var = -1;
    unsigned loop_params = 0;
    unsigned loop_arity = 0;
    if (binding_count == 1) {
        unsigned binding = car(car(bindings));
        unsigned val_expr = cadr(car(bindings));
        if (IS_ATOM(binding) &&
            form_is_core(val_expr, ctx.kw_lambda, cctx->env) &&
            IS_PAIR(cdr(val_expr))) {
            unsigned lparams = cadr(val_expr);
            unsigned lbody = cddr(val_expr);
            // The SET+JUMP transform reuses one mutable frame across
            // iterations, so it is only safe when the lambda has no rest
            // parameter (a matching-arity call would leave it stale) and no
            // parameter is captured by an inner closure (each iteration must
            // see a fresh binding).
            bool safe = true;
            unsigned count = 0;
            for (unsigned p = lparams; p; p = IS_PAIR(p) ? cdr(p) : 0) {
                if (!IS_PAIR(p)) {
                    safe = false; // rest parameter
                    break;
                }
                if (!IS_ATOM(car(p))) {
                    safe = false;
                    break;
                }
                count++;
            }
            if (safe) {
                int64_t ids[VAR_MASK_BITS];
                unsigned n = 0;
                for (unsigned p = lparams; safe && p; p = cdr(p)) {
                    ids[n++] = CELL_ID(car(p));
                    if (n == VAR_MASK_BITS || !cdr(p)) {
                        safe = !stack_unsafe_bits(lbody, ids, n, false,
                                                  cctx->env);
                        n = 0;
                    }
                }
            }
            if (safe) {
                loop_var = CELL_ID(binding);
                loop_params = lparams;
                loop_arity = count;
            }
        }
    }

    // Second pass: compile values and set variables
    cctx->tail_levels = 0;
    // Temporarily set loop info so compile_lambda can pick it up
    int64_t saved_loop_var = cctx->loop_var_id;
    unsigned saved_loop_params = cctx->loop_params;
    unsigned saved_loop_arity = cctx->loop_arity;
    gc_protect(&saved_loop_params);
    cctx->loop_var_id = loop_var;
    cctx->loop_params = loop_params;
    gc_protect(&cctx->loop_params);
    cctx->loop_arity = loop_arity;
    cctx->loop_pending = loop_var >= 0;
    unsigned b = bindings;
    gc_protect(&b);
    for (; b; b = cdr(b)) {
        unsigned binding = car(b);
        gc_protect(&binding);
        compile_named_value(cadr(binding), car(binding), cctx);
        emit2(cctx, OP_INIT, CELL_ID(car(binding)));
        gc_unprotect(1);
    }
    gc_unprotect(2);
    cctx->loop_var_id = saved_loop_var;
    cctx->loop_params = saved_loop_params;
    cctx->loop_arity = saved_loop_arity;
    cctx->loop_pending = false;

    // End letrec initialization - continuations after this won't restore values
    if (inits_run)
        emit(cctx, OP_LETREC_DONE);

    // Compile body with correct tail position from enclosing context
    cctx->tail_levels = tail;
    compile_body(body, cctx);

    // Restore compile-time environment
    cctx->env = saved_env;

    // Pop environment frame
    emit_popenv(cctx);

    return dynamic_result();
}

// (and expr ...) and (or expr ...): every expression but the last that
// decides the form - one that is false for and, true for or - jumps to the
// end with its value.
static compile_result compile_and_or(unsigned expr, compile_ctx *cctx,
                                     bool is_and)
{
    unsigned args = cdr(expr);
    if (!list_length_checked(args, NULL, is_and ? "and" : "or"))
        return emit_syntax_error(cctx, is_and ? "and: invalid syntax"
                                              : "or: invalid syntax");

    GC_GUARD;
    gc_protect(&args);

    if (!args) {
        // (and) => #t, (or) => #f
        unsigned value = is_and ? ctx.atom_true : ctx.atom_false;
        emit2(cctx, OP_CONST, code_add_const(cctx->code, value));
        return const_result(value);
    }

    // Count expressions
    unsigned expr_count = 0;
    FORLIST(a, args) { expr_count++; }

    unsigned tail = cctx->tail_levels;
    unsigned saved_pos = cctx->code->code_len;

    // Dynamically allocate jump array
    unsigned *exit_jumps = checked_malloc_array(expr_count, sizeof(unsigned));
    if (!exit_jumps) {
        show_error(is_and ? "and: out of memory" : "or: out of memory");
        emit(cctx, OP_HALT);
        return dynamic_result();
    }
    unsigned jump_count = 0;
    unsigned merge_env = 0;
    gc_protect(&merge_env);
    bool has_short_circuit_path = false;

    while (args) {
        bool is_last = !cdr(args);
        cctx->tail_levels = is_last ? tail : 0;

        unsigned expr_saved_pos = cctx->code->code_len;
        compile_result result = compile_expr_internal(car(args), cctx);

        if (result.is_const) {
            if (IS_FALSE(result.value) == is_and) {
                // A constant that decides the form short-circuits the rest.
                // If no prior runtime tests were emitted, the whole form is
                // constant; otherwise keep the already-emitted code so its
                // effects still happen (and or's tests their value).
                if (jump_count == 0) {
                    code_truncate(cctx->code, saved_pos, cctx->code->children_len);
                    emit2(cctx, OP_CONST,
                          code_add_const(cctx->code, result.value));
                    free(exit_jumps);
                    return const_result(result.value);
                }
                break;
            }
            // A constant that does not decide it can be skipped if not last
            if (!is_last) {
                // Rewind bytecode for this constant, continue with rest
                code_truncate(cctx->code, expr_saved_pos, cctx->code->children_len);
                args = cdr(args);
                continue;
            }
            // Last expression is constant - return it
        }

        if (!is_last) {
            // Duplicate to test and preserve value
            emit(cctx, OP_DUP);
            exit_jumps[jump_count++] =
                emit_jump(cctx, is_and ? OP_JUMPIFNOT : OP_JUMPIF);
            if (!has_short_circuit_path) {
                merge_env = cctx->env;
                has_short_circuit_path = true;
            }
            emit(cctx, OP_POP); // Discard if continuing
        }

        args = cdr(args);
    }

    // Patch all exit jumps to here
    for (unsigned i = 0; i < jump_count; i++) {
        patch_jump(cctx, exit_jumps[i]);
    }

    free(exit_jumps);
    if (has_short_circuit_path)
        cctx->env = merge_env;
    return dynamic_result();
}

// (cond (test expr ...) ... (else expr ...))
static compile_result compile_cond_expand(unsigned expr, compile_ctx *cctx)
{
    unsigned clauses = cdr(expr);
    if (!list_length_checked(clauses, NULL, "cond-expand"))
        return emit_syntax_error(cctx, "cond-expand: invalid syntax");

    FORLIST(c, clauses) {
        unsigned clause = car(c);
        if (!IS_PAIR(clause))
            return emit_syntax_error(cctx, "cond-expand: invalid syntax");
        unsigned requirement = car(clause);
        unsigned body = cdr(clause);
        if (!list_length_checked(body, NULL, "cond-expand"))
            return emit_syntax_error(cctx, "cond-expand: invalid syntax");
        bool is_else = macros_identifier_is_core(requirement, cctx->env,
                                                  CF_ELSE);
        if (is_else || cond_expand_requirement_satisfied(requirement))
            return compile_begin(body, cctx);
    }

    emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC));
    return const_result(CELL_UNSPECIFIC);
}

static compile_result compile_cond(unsigned expr, compile_ctx *cctx)
{
    unsigned clauses = cdr(expr);
    if (!cond_clauses_valid(clauses, "cond", cctx->env))
        return emit_syntax_error(cctx, "cond: invalid syntax");

    GC_GUARD;
    gc_protect(&clauses);

    if (!clauses) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC)); // unspecified
        return const_result(CELL_UNSPECIFIC);
    }

    // Count clauses
    unsigned clause_count = 0;
    FORLIST(c, clauses) { clause_count++; }

    unsigned tail = cctx->tail_levels;

    // Dynamically allocate end jump array
    unsigned *end_jumps = checked_malloc_array(clause_count, sizeof(unsigned));
    if (!end_jumps) {
        show_error("cond: out of memory");
        emit(cctx, OP_HALT);
        return dynamic_result();
    }
    unsigned end_count = 0;
    bool found_else = false;
    unsigned merge_env = 0;
    gc_protect(&merge_env);
    bool has_conditional_path = false;

    while (clauses) {
        unsigned clause = car(clauses);
        gc_protect(&clause);
        unsigned test = car(clause);
        unsigned conseq = cdr(clause);
        gc_protect(&test);
        gc_protect(&conseq);

        // Check for else clause
        if (macros_identifier_is_core(test, cctx->env, CF_ELSE)) {
            cctx->tail_levels = tail;
            if (conseq) {
                compile_begin(conseq, cctx);
            } else {
                emit2(cctx, OP_CONST,
                      code_add_const(cctx->code, ctx.atom_true));
            }
            found_else = true;
            gc_unprotect(3);
            break;
        }

        // Compile test
        cctx->tail_levels = 0;
        unsigned test_saved_pos = cctx->code->code_len;
        compile_result test_result = compile_expr_internal(test, cctx);
        if (test_result.is_const) {
            code_truncate(cctx->code, test_saved_pos, cctx->code->children_len);
            if (IS_FALSE(test_result.value)) {
                clauses = cdr(clauses);
                gc_unprotect(3);
                continue;
            }

            cctx->tail_levels = tail;
            bool is_arrow = conseq &&
                macros_identifier_is_core(car(conseq), cctx->env, CF_ARROW);
            if (is_arrow) {
                emit2(cctx, OP_CONST,
                      code_add_const(cctx->code, test_result.value));
                unsigned receiver_expr = cadr(conseq);
                gc_protect(&receiver_expr);
                cctx->tail_levels = 0;
                compile_expr_internal(receiver_expr, cctx);
                cctx->tail_levels = tail;
                gc_unprotect(1);
                emit2(cctx, trmc_call_opcode(cctx, in_tail_position(cctx)), 1);
            } else if (conseq) {
                compile_begin(conseq, cctx);
            } else {
                emit2(cctx, OP_CONST,
                      code_add_const(cctx->code, test_result.value));
            }
            found_else = true;
            gc_unprotect(3);
            break;
        }
        unsigned false_env = cctx->env;
        gc_protect(&false_env);

        // Check if we need the test value (=> syntax or no consequent)
        bool is_arrow = conseq &&
                        macros_identifier_is_core(car(conseq), cctx->env,
                                                  CF_ARROW);
        bool need_test_value = is_arrow || !conseq;

        if (need_test_value) {
            // Duplicate test result for => receiver or (test) form
            emit(cctx, OP_DUP);
        }

        unsigned next_clause = emit_jump(cctx, OP_JUMPIFNOT);
        if (!has_conditional_path) {
            merge_env = false_env;
            has_conditional_path = true;
        }

        // Compile consequence
        cctx->tail_levels = tail;
        if (is_arrow) {
            // (test => receiver) syntax
            // Stack has: test-value (from DUP)
            unsigned receiver_expr = cadr(conseq);
            gc_protect(&receiver_expr);
            cctx->tail_levels = 0;
            compile_expr_internal(receiver_expr, cctx);
            cctx->tail_levels = tail;
            gc_unprotect(1);
            // Stack has: test-value receiver
            // CALL pops fn first, then args - already in correct order
            emit2(cctx, trmc_call_opcode(cctx, in_tail_position(cctx)), 1);
        } else if (conseq) {
            // Normal consequent - compile expressions
            compile_begin(conseq, cctx);
        }
        // else: no conseq, test value already on stack from DUP

        // Always jump to end after true branch
        end_jumps[end_count++] = emit_jump(cctx, OP_JUMP);
        cctx->env = false_env;

        // Patch false branch entry point
        patch_jump(cctx, next_clause);

        // Pop test value on false branch if we DUP'd
        if (need_test_value) {
            emit(cctx, OP_POP);
        }

        clauses = cdr(clauses);
        gc_unprotect(4);
    }

    // If no else clause was found, emit unspecified for fall-through
    if (!found_else) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, CELL_UNSPECIFIC));
    }

    // Patch all end jumps
    for (unsigned i = 0; i < end_count; i++) {
        patch_jump(cctx, end_jumps[i]);
    }

    free(end_jumps);
    if (has_conditional_path)
        cctx->env = merge_env;
    return dynamic_result();
}

// (define var expr) or (define (name params...) body...)
bool compile_postponing;
static unsigned postponed_count;

// The value of a top-level define of name, if it is a lambda expression whose
// compilation can wait. False if it cannot.
static bool postpone_procedure(unsigned lambda, unsigned name,
                               compile_ctx *cctx)
{
    unsigned arity, rest;
    if (!compile_postponing || cctx->parent || !IS_PAIR(cdr(lambda)) ||
        !IS_PAIR(cddr(lambda)) ||
        !lambda_params_validate(cadr(lambda), &arity, &rest))
        return false;
    code_object *code = code_new();
    if (!code)
        return false;
    code_add_const(code, lambda);
    code_add_const(code, name);
    code->postponed = true;
    postponed_count++;
    code->arity = arity;
    code->has_rest = rest != 0;
    unsigned optional_max;
    if (rest && lowered_optional_max_arity(cadr(lambda), &optional_max))
        code->optional_max_plus_one = optional_max + 1;
    note_procedure_source(code, CELL_ID(name), cddr(lambda), cctx);
    emit2(cctx, OP_CLOSURE, code_add_child(cctx->code, code));
    return true;
}

static compile_result compile_define(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, UINT_MAX, "define"))
        return emit_syntax_error(cctx, "define: invalid syntax");

    unsigned second = cadr(expr);

    if (IS_PAIR(second)) {
        // (define (name params...) body...) => (define name (lambda ...))
        unsigned name = car(second);
        unsigned params = cdr(second);
        unsigned body = cddr(expr);
        GC_GUARD;
        gc_protect(&name);
        gc_protect(&params);
        gc_protect(&body);
        if (!identifier_valid(name) || !body ||
            !list_length_checked(body, NULL, "define") ||
            !lower_optional_formals(&params, &body) ||
            !lambda_params_valid(params))
            return emit_syntax_error(cctx, "define: invalid syntax");

        // Build lambda expression
        unsigned lambda_atom = atom_from_string("lambda");
        gc_protect(&lambda_atom);
        unsigned lambda_args = alloc_cons(params, body);
        gc_protect(&lambda_args);
        unsigned lambda_expr = alloc_cons(lambda_atom, lambda_args);
        gc_protect(&lambda_expr);

        cctx->tail_levels = 0;
        if (!postpone_procedure(lambda_expr, name, cctx))
            compile_named_value(lambda_expr, name, cctx);
        env_note_primitive_define(CELL_ID(name));
        emit_definition(cctx, name);

        // Return the name
        emit2(cctx, OP_CONST, code_add_const(cctx->code, name));
    } else {
        if (!identifier_valid(second) || cdddr(expr))
            return emit_syntax_error(cctx, "define: invalid syntax");

        // (define var expr)
        GC_GUARD;
        gc_protect(&second);
        cctx->tail_levels = 0;
        compile_named_value(caddr(expr), second, cctx);
        // Covers guards for the name compiled before this runs, too: the
        // VM's OP_DEFINE leaves guards alone (env.h).
        env_note_primitive_define(CELL_ID(second));
        emit_definition(cctx, second);

        // Return the name
        emit2(cctx, OP_CONST, code_add_const(cctx->code, second));
    }

    return dynamic_result();
}

// (set! var expr)
static compile_result compile_set(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 2, 2, "set!"))
        return emit_syntax_error(cctx, "set!: invalid syntax");

    unsigned var = cadr(expr);
    unsigned val_expr = caddr(expr);
    if (!identifier_valid(var))
        return emit_syntax_error(cctx, "set!: expected variable");

    GC_GUARD;
    gc_protect(&var);
    gc_protect(&val_expr);

    cctx->tail_levels = 0;
    compile_expr_internal(val_expr, cctx);

    // Use LOCAL_SET if variable is a stack local (and not shadowed)
    int64_t var_id = CELL_ID(var);
    int binding = -1;
    int local_slot = resolve_stack_local(cctx, var_id, &binding);
    if (local_slot >= 0) {
        // The source scan (assigned_in_body) keeps assigned variables out
        // of slots, since a re-entered continuation would restore the slot
        // to its value at capture time instead of seeing the assignment.
        // Reaching one here means a macro's expansion assigned it: the code
        // emitted is a placeholder, and the body is compiled again with the
        // variable in an environment frame.
        if (binding >= 0)
            cctx->let_bindings[binding].assigned = true;
        else
            cctx->locals_assigned = true;
        emit2(cctx, OP_LOCAL_SET, (unsigned)local_slot);
        return dynamic_result();
    }
    emit4(cctx, OP_SET, var_id, IC_UNCACHED, IC_UNCACHED);

    return dynamic_result();
}

// Evaluate a recursive call exactly like a general call (arguments, then
// callee). Let the VM decide whether the binding still denotes this closure:
// set! and lexical shadowing can change it even after compilation.
static void emit_self_call_loop(unsigned fn, unsigned args, compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&fn);
    gc_protect(&args);
    unsigned tail = cctx->tail_levels;
    cctx->tail_levels = 0;
    for (; args; args = cdr(args))
        compile_expr_internal(car(args), cctx);
    compile_expr_internal(fn, cctx);
    cctx->tail_levels = tail;

    if (cctx->code->use_locals) {
        emit(cctx, OP_RECURSE);
        code_emit(cctx->code, cctx->loop_start);
        code_emit(cctx->code, cctx->loop_arity);
        code_emit(cctx->code, cctx->env_depth);
    } else {
        // Environment parameters require fresh bindings at each call. The
        // ordinary tail-call path already reuses the control frame.
        emit2(cctx, trmc_call_opcode(cctx, true), cctx->loop_arity);
    }
}

// Build a proper list from the values already on the operand stack.
static void emit_stack_list(compile_ctx *cctx, unsigned count)
{
    if (count == 0)
        emit2(cctx, OP_CONST, code_add_const(cctx->code, 0));
    else if (count <= 3)
        emit(cctx, OP_LIST1 + count - 1);
    else
        emit2(cctx, OP_LISTN, count);
}

// Keep argument evaluation separate from opcode selection: a mutable binding
// is checked only after all arguments have run, and fallback needs them intact.
static void emit_primitive_operation(compile_ctx *cctx, int64_t prim, unsigned argc,
                                     bool tail)
{
    if (prim == PLIST) {
        emit_stack_list(cctx, argc);
        return;
    }
    if (argc == 1) {
        switch (prim) {
        case PCAR: emit(cctx, OP_CAR); return;
        case PCDR: emit(cctx, OP_CDR); return;
        // The deeper compositions go through OP_PRIM: a chain of CAR/CDR
        // would report a failure under car or cdr instead of their own name.
        case PCAAR: emit(cctx, OP_CAAR); return;
        case PCADR: emit(cctx, OP_CADR); return;
        case PCDAR: emit(cctx, OP_CDAR); return;
        case PCDDR: emit(cctx, OP_CDDR); return;
        case PNULLP: emit(cctx, OP_NULLP); return;
        case PCONSP: emit(cctx, OP_PAIRP); return;
        case PNOT: emit(cctx, OP_NOT); return;
        case PSYMP: emit(cctx, OP_SYMBOLP); return;
        case PNUMP: emit(cctx, OP_NUMBERP); return;
        case PSTRINGP: emit(cctx, OP_STRINGP); return;
        case PVECTORP: emit(cctx, OP_VECTORP); return;
        case PBOOLP: emit(cctx, OP_BOOLEANP); return;
        case PLISTP: emit(cctx, OP_LISTP); return;
        case PINTEGERP: emit(cctx, OP_INTEGERP); return;
        case PLENGTH: emit(cctx, OP_LENGTH); return;
        case PREVERSE: emit(cctx, OP_REVERSE); return;
        case PVECLEN: emit(cctx, OP_VECTORLEN); return;
        case PABS: emit(cctx, OP_ABS); return;
        case PCALLCC: emit(cctx, OP_CALLCC); return;
        default: break;
        }
    }
    if (argc == 2) {
        switch (prim) {
        case PCONS: emit(cctx, OP_CONS); return;
        case PEQ: emit(cctx, OP_EQ); return;
        case PPLUS: emit(cctx, OP_ADD); return;
        case PMINUS: emit(cctx, OP_SUB); return;
        case PTIMES: emit(cctx, OP_MUL); return;
        case PDIV: emit(cctx, OP_DIV); return;
        case PMOD: emit(cctx, OP_MOD); return;
        case PLT: emit(cctx, OP_LT); return;
        case PGT: emit(cctx, OP_GT); return;
        case PLEQ: emit(cctx, OP_LE); return;
        case PGEQ: emit(cctx, OP_GE); return;
        case PEQUAL: emit(cctx, OP_NUMEQ); return;
        case PSETCAR: emit(cctx, OP_SETCAR); return;
        case PSETCDR: emit(cctx, OP_SETCDR); return;
        case PAPPEND: emit(cctx, OP_APPEND); return;
        case PVECREF: emit(cctx, OP_VECTORREF); return;
        case PRECORDOFP: emit(cctx, OP_RECORDOF); return;
        default: break;
        }
    }
    if (argc == 3) {
        switch (prim) {
        case PVECSET: emit(cctx, OP_VECTORSET); return;
        default: break;
        }
    }
    if (argc == 4 && prim == PRECORDREF) {
        emit(cctx, OP_RECORDREF);
        return;
    }
    // apply and call-with-values call their procedure argument, which R7RS
    // requires to be a tail call when they are themselves in tail position.
    bool tail_flag = tail && (prim == PAPPLY || prim == PCALLWITHVALUES);
    emit3(cctx, OP_PRIM, prim, tail_flag ? argc | PRIM_TAIL_FLAG : argc);
}

// Discard a known unit/zero operand only after the guard, so a replacement
// procedure still receives the original argument list without reevaluation.
static bool emit_unary_arithmetic(compile_ctx *cctx, int64_t prim,
                                  compile_result *args, unsigned argc)
{
    if (argc != 2)
        return false;
    // Only a constant second operand: the opcodes forget operand order,
    // which MIT's error messages report ("passed as the second argument to
    // integer-add"), so (+ 1 n) stays a general addition.
    for (unsigned i = 1; i < 2; i++) {
        if (!args[i].is_const || !IS_NUM(args[i].value))
            continue;
        int64_t value = CELL_ID(args[i].value);
        unsigned op = OP_COUNT;
        if (prim == PPLUS && (value == 1 || value == -1))
            op = value == 1 ? OP_ADD1 : OP_SUB1;
        else if (prim == PMINUS && i == 1 && (value == 1 || value == -1))
            op = value == 1 ? OP_SUB1 : OP_ADD1;
        else if (prim == PEQUAL && value == 0)
            op = OP_ZEROP;
        if (op != OP_COUNT) {
            if (i == 0)
                emit(cctx, OP_SWAP);
            emit(cctx, OP_POP);
            emit(cctx, op);
            return true;
        }
    }
    return false;
}

// (f args ...) where f is bound to primitive prim: inlined as an opcode, or
// folded to a constant, behind a guard that falls back to an ordinary call
// unless the binding is immutable.
static compile_result compile_primitive_call(unsigned fn_expr, unsigned args,
                                             unsigned argc, int64_t prim,
                                             compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&fn_expr);
    gc_protect(&args);
    bool tail = in_tail_position(cctx);
    // An integrated primitive (env.h) is as fixed as an immutable binding.
    bool immutable = (cctx->immutable_base &&
                      env_binding_is_immutable(CELL_ID(fn_expr), cctx->env)) ||
                     env_reference_integrated(CELL_ID(fn_expr), cctx->env);
    cctx->tail_levels = 0;
    unsigned saved_pos = cctx->code->code_len;
    // The operands' results, kept for folding (up to 256 of them) and for
    // emit_unary_arithmetic. Small calls use the array in this frame, which
    // stays small: it is on the C stack once per nesting level of the code
    // being compiled.
    compile_result small_results[4] = {{0}};
    compile_result *results = small_results;
    unsigned results_cap = 4;
    bool all_const = argc <= 256 && is_foldable_primitive(prim);
    if (all_const && argc > results_cap) {
        compile_result *heap_results =
            checked_calloc_array(argc, sizeof(compile_result));
        if (heap_results) {
            results = heap_results;
            results_cap = argc;
        } else {
            all_const = false;
        }
    }
    unsigned a = args, i = 0;
    gc_protect(&a);
    for (; a; a = cdr(a), i++) {
        compile_result result = compile_expr_internal(car(a), cctx);
        if (i < results_cap) {
            results[i] = result;
            if (result.is_const)
                gc_protect(&results[i].value);
        }
        if (!result.is_const)
            all_const = false;
    }

    unsigned guard = 0;
    if (!immutable) {
        guard = cctx->code->code_len;
        env_note_primitive_guard(CELL_ID(fn_expr), cctx->env);
        emit(cctx, OP_GUARD_PRIMITIVE);
        code_emit(cctx->code, 0); // fallback resumes after the fast path
        code_emit(cctx->code, CELL_ID(fn_expr));
        code_emit(cctx->code, prim);
        code_emit(cctx->code, argc);
        code_emit(cctx->code, tail);
        code_emit(cctx->code, 0xFFFFFFFF); // lookup cache
        code_emit(cctx->code, 0xFFFFFFFF);
    }

    bool folded = false;
    unsigned constant = 0;
    gc_protect(&constant);
    // A call with the wrong argument count is left for run time, which
    // reports it; folding it here would number the builtin (see
    // primitive_accepts_argc) for code that may never run.
    if (all_const && primitive_accepts_argc(prim, argc)) {
        unsigned values = 0;
        gc_protect(&values);
        for (unsigned j = argc; j > 0; j--)
            values = alloc_cons(results[j - 1].value, values);
        bool suppress = ctx.suppress_error_output;
        ctx.suppress_error_output = true;
        constant = apply_primitive(prim, values);
        ctx.suppress_error_output = suppress;
        ctx.last_error[0] = '\0';
        folded = constant != TOK_ERROR;
        if (folded) {
            if (immutable)
                code_truncate(cctx->code, saved_pos, cctx->code->children_len);
            else
                for (unsigned j = 0; j < argc; j++)
                    emit(cctx, OP_POP);
            emit2(cctx, OP_CONST, code_add_const(cctx->code, constant));
        }
        gc_unprotect(1);
    }
    if (!folded && !emit_unary_arithmetic(cctx, prim, results, argc))
        emit_primitive_operation(cctx, prim, argc, tail);
    if (!immutable)
        code_patch(cctx->code, guard + 1, cctx->code->code_len);
    compile_result outcome =
        immutable && folded ? const_result(constant) : dynamic_result();
    // Nothing allocates between here and the GC_GUARD release that drops
    // the roots into the array.
    if (results != small_results)
        free(results);
    return outcome;
}

static bool compile_lambda_application(unsigned fn_expr, unsigned args,
                                       unsigned arg_count, compile_ctx *cctx,
                                       compile_result *result);

static compile_result compile_general_call(unsigned fn_expr, unsigned args,
                                           unsigned argc, compile_ctx *cctx)
{
    GC_GUARD;
    gc_protect(&fn_expr);
    bool tail = in_tail_position(cctx);

    // Compile arguments first (left to right)
    cctx->tail_levels = 0;
    unsigned a = args;
    gc_protect(&a);
    while (a) {
        compile_expr_internal(car(a), cctx);
        a = cdr(a);
    }
    gc_unprotect(1);

    // Compile function expression
    compile_expr_internal(fn_expr, cctx);

    // Emit call
    emit2(cctx, trmc_call_opcode(cctx, tail), argc);

    return dynamic_result();
}

// (f args ...) where f is a let-bound lambda known at compile time
// (escape analysis): compiled as ((lambda ...) args ...). False when f's
// binding may have changed since it was registered.
static bool compile_known_lambda_call(unsigned fn_expr, unsigned args,
                                      unsigned argc, compile_ctx *cctx,
                                      compile_result *result)
{
    int64_t var_id = CELL_ID(fn_expr);
    unsigned reg_env_len = 0;
    unsigned lambda_expr =
        lookup_known_lambda(var_id, cctx->known_lambdas, &reg_env_len);
    // Inline only while the compile-time environment is unchanged: a
    // scope pushed since registration (nested lambda, let, begin with
    // internal defines) may rebind var, and inlining would then use
    // the wrong binding (non-capture-avoiding substitution).
    if (!lambda_expr || compile_env_length(cctx->env) != reg_env_len)
        return false;

    GC_GUARD;
    // Remove this binding while compiling the lambda to prevent recursive
    // calls from trying to inline it again.
    unsigned saved_known = cctx->known_lambdas;
    gc_protect(&saved_known);
    gc_protect(&lambda_expr);
    gc_protect(&args);
    unsigned new_known = 0;
    gc_protect(&new_known);
    unsigned entry = cctx->known_lambdas;
    gc_protect(&entry);
    while (entry) {
        unsigned pair = car(entry);
        if (!IS_PAIR(pair) || !IS_ATOM(car(pair)) ||
            CELL_ID(car(pair)) != var_id) {
            new_known = alloc_cons(pair, new_known);
        }
        entry = cdr(entry);
    }
    gc_unprotect(1);
    cctx->known_lambdas = new_known;

    if (!form_is_core(lambda_expr, ctx.kw_lambda, cctx->env) ||
        !compile_lambda_application(lambda_expr, args, argc, cctx, result))
        *result = compile_general_call(lambda_expr, args, argc, cctx);

    cctx->known_lambdas = saved_known;
    return true;
}

// ((lambda (params) body) args): inlined as a let, which avoids closure
// allocation and function call overhead. False, having compiled nothing,
// when the arguments do not fit the parameters.
static bool compile_lambda_application(unsigned fn_expr, unsigned args,
                                       unsigned arg_count, compile_ctx *cctx,
                                       compile_result *result)
{
    if (!syntax_arity_checked(fn_expr, 2, UINT_MAX, "lambda")) {
        *result = emit_syntax_error(cctx, "lambda: invalid syntax");
        return true;
    }

    GC_GUARD;
    gc_protect(&fn_expr);
    gc_protect(&args);
    unsigned lambda_params = cadr(fn_expr);
    unsigned lambda_body = cddr(fn_expr);
    gc_protect(&lambda_params);
    gc_protect(&lambda_body);
    if (!list_length_checked(lambda_body, NULL, "lambda")) {
        *result = emit_syntax_error(cctx, "lambda: invalid syntax");
        return true;
    }
    // Optional lambdas need their argument handling lowered before use.
    // Let the ordinary closure path perform that lowering.
    unsigned optional_max;
    if (formals_have_optional(lambda_params) ||
        lowered_optional_max_arity(lambda_params, &optional_max))
        return false;
    unsigned param_count, rest_param;
    if (!lambda_params_validate(lambda_params, &param_count, &rest_param)) {
        *result = emit_syntax_error(cctx, "lambda: invalid formals");
        return true;
    }
    bool has_rest = rest_param != 0;

    // Inline if: exact match, OR rest param with enough args
    bool can_inline = (!has_rest && param_count == arg_count) ||
                      (has_rest && arg_count >= param_count);
    if (!can_inline)
        return false;

    gc_protect(&rest_param);

    // Save tail position before compiling arguments
    unsigned tail = cctx->tail_levels;
    cctx->tail_levels = 0;

    // Compile fixed arguments first
    unsigned args_remaining = args;
    gc_protect(&args_remaining);
    for (unsigned i = 0; i < param_count; i++) {
        compile_expr_internal(car(args_remaining), cctx);
        args_remaining = cdr(args_remaining);
    }

    if (has_rest) {
        for (; args_remaining; args_remaining = cdr(args_remaining))
            compile_expr_internal(car(args_remaining), cctx);
        emit_stack_list(cctx, arg_count - param_count);
    }
    gc_unprotect(1);

    // The bindings, fixed parameters first and the rest parameter
    // last, and for each the stack slot holding it (-1: the frame).
    unsigned var_count = param_count + (has_rest ? 1 : 0);
    int64_t *param_ids = NULL;
    int *param_slots = NULL;
    if (var_count > 0) {
        param_ids = checked_malloc_array(var_count, sizeof *param_ids);
        param_slots =
            checked_malloc_array(var_count, sizeof *param_slots);
        if (!param_ids || !param_slots) {
            free(param_ids);
            free(param_slots);
            show_error("lambda: out of memory for parameters");
            emit(cctx, OP_HALT);
            *result = dynamic_result();
            return true;
        }
    }

    // Collect parameter names (only if params is a list)
    unsigned i = 0;
    if (param_count > 0 && IS_PAIR(lambda_params)) {
        for (unsigned p = lambda_params; p && i < param_count;
             p = cdr(p)) {
            if (IS_ATOM(p))
                break; // Stop at rest param
            param_ids[i++] = CELL_ID(car(p));
        }
    }
    if (i != param_count) {
        free(param_ids);
        free(param_slots);
        *result = emit_syntax_error(cctx, "lambda: invalid syntax");
        return true;
    }
    if (has_rest)
        param_ids[param_count] = CELL_ID(rest_param);

    GC_GUARD;
    // Extend compile-time environment with params for body compilation
    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);
    {
        GC_GUARD;
        gc_protect(&lambda_params);
        gc_protect(&lambda_body);
        unsigned frame_vars = 0, frame_vals = 0;
        gc_protect(&frame_vars);
        gc_protect(&frame_vals);

        // Add fixed params (only if lambda_params is a list)
        if (IS_PAIR(lambda_params)) {
            unsigned p = lambda_params;
            gc_protect(&p);
            for (; p; p = IS_PAIR(p) ? cdr(p) : 0) {
                if (IS_ATOM(p))
                    break;
                unsigned var = car(p);
                gc_protect(&var);
                unsigned vc = alloc_cons(var, frame_vars);
                frame_vars = vc;
                unsigned val = alloc_cons(0, frame_vals);
                frame_vals = val;
                gc_unprotect(1);
            }
            gc_unprotect(1);
        }

        // Add rest param if present
        if (has_rest) {
            unsigned vc = alloc_cons(rest_param, frame_vars);
            frame_vars = vc;
            unsigned val = alloc_cons(0, frame_vals);
            frame_vals = val;
        }

        cctx->env = extend_env(frame_vars, frame_vals, cctx->env);
    }

    // Let slots. In a stack-local body a binding that no closure
    // captures and nothing assigns can live in a stack slot (see the
    // prediction walks near the top of this file), so a let - the
    // stdlib's let, let* and named let all arrive here - costs no
    // environment frame, no defvar and no lookups. The scope still
    // needs a frame if its body defines anything, or if any binding
    // must stay in one; a scope with none pushes nothing, which also
    // keeps the loop optimization's self calls at env_depth 0.
    uint64_t scope = 0;
    struct let_scope outer_scope = {0, 0};
    bool in_scope = cctx->let_slots;
    bool frameless = false;
    unsigned saved_slot_next = cctx->let_slot_next;
    unsigned saved_binding_count = cctx->let_binding_count;
    if (in_scope) {
        scope = let_scope_enter(cctx, &outer_scope);
        frameless = !let_scope_banned(cctx, scope) &&
                    !body_has_define_syntax(lambda_body, cctx->env);
    }
    unsigned frame_pos = frameless ? compile_env_length(cctx->env) : 0;
    bool needs_frame = !frameless;
    // Which bindings must stay in the frame is asked of the body in
    // batches, each when its first binding comes up.
    var_mask pinned = 0;
    for (unsigned k = 0; k < var_count; k++) {
        param_slots[k] = -1;
        bool slot_free = frameless && cctx->let_slot_next < LET_SLOT_LIMIT;
        if (slot_free && k % VAR_MASK_BITS == 0) {
            unsigned n = var_count - k;
            if (n > VAR_MASK_BITS)
                n = VAR_MASK_BITS;
            pinned = stack_unsafe_bits(lambda_body, param_ids + k, n, true,
                                       cctx->env);
        }
        if (slot_free &&
            !(pinned >> (k % VAR_MASK_BITS) & 1) &&
            let_binding_push(cctx, frame_pos, param_ids[k],
                             cctx->let_slot_next)) {
            param_slots[k] = (int)cctx->let_slot_next++;
        } else {
            needs_frame = true;
        }
    }
    if (cctx->let_slot_next > cctx->let_slot_max)
        cctx->let_slot_max = cctx->let_slot_next;

    // Bind in reverse, popping the values just computed: the rest
    // parameter's list is on top.
    unsigned framed = 0;
    while (framed < var_count && param_slots[framed] < 0)
        framed++;
    for (unsigned k = framed; k < var_count; k++)
        if (param_slots[k] < 0)
            framed = 0; // not all of those for the frame are the lowest
    if (needs_frame && !framed)
        emit_pushenv(cctx);
    for (unsigned k = var_count; k-- > framed;) {
        if (param_slots[k] >= 0)
            emit2(cctx, OP_LOCAL_SET_VOID, (unsigned)param_slots[k]);
        else
            emit2(cctx, OP_DEFINE, (unsigned)param_ids[k]);
    }
    if (framed) {
        unsigned names = 0;
        gc_protect(&names);
        for (unsigned k = framed; k-- > 0;) {
            unsigned name = alloc();
            CELL_TYPE(name) = BT_ATOM;
            CELL_ID(name) = param_ids[k];
            names = alloc_cons(name, names);
        }
        gc_unprotect(1);
        emit_bindenv(cctx, names, framed);
    }

    // Track lambda arguments for escape analysis inlining
    // When ((lambda (var) body) (lambda ...)) is inlined, we can inline
    // calls to var within body if the lambda doesn't self-reference var
    unsigned saved_known = cctx->known_lambdas;
    gc_protect(&saved_known);
    {
        unsigned a = args;
        gc_protect(&a);
        if (IS_PAIR(lambda_params)) {
            unsigned p = lambda_params;
            gc_protect(&p);
            for (; p && a; p = IS_PAIR(p) ? cdr(p) : 0) {
                if (IS_ATOM(p))
                    break;
                unsigned var = car(p);
                unsigned val_expr = car(a);
                // Check if arg is a lambda that doesn't self-reference
                if (form_is_core(val_expr, ctx.kw_lambda,
                                 cctx->env)) {
                    unsigned arg_body = cddr(val_expr);
                    if (!contains_reference(arg_body, CELL_ID(var)))
                        register_known_lambda(cctx, var, val_expr);
                }
                a = cdr(a);
            }
            gc_unprotect(1);
        }
        gc_unprotect(1);
    }

    // Compile body — IIFE params shadow any same-named stack locals
    int saved_num_locals = cctx->num_locals;
    int64_t saved_local_ids[8];
    if (saved_num_locals > 0)
        memcpy(saved_local_ids, cctx->local_ids,
               sizeof(int64_t) * saved_num_locals);
    // Remove locals that are shadowed by IIFE params, including a
    // rest parameter. Otherwise a reference to the rest binding can
    // incorrectly compile as LOCAL_GET of an outer parameter.
    if (cctx->num_locals > 0) {
        unsigned p = lambda_params;
        while (p) {
            unsigned param = IS_PAIR(p) ? car(p) : p;
            int64_t pid = CELL_ID(param);
            for (int k = 0; k < cctx->num_locals; k++) {
                if (cctx->local_ids[k] == pid)
                    cctx->local_ids[k] = -1; // disable this slot
            }
            if (!IS_PAIR(p))
                break;
            p = cdr(p);
        }
    }
    cctx->tail_levels = tail;
    unsigned body_code_start = cctx->code->code_len;
    unsigned body_children_start = cctx->code->children_len;
    compile_body(lambda_body, cctx);
    cctx->num_locals = saved_num_locals;
    if (saved_num_locals > 0)
        memcpy(cctx->local_ids, saved_local_ids,
               sizeof(int64_t) * saved_num_locals);

    // The decisions above were made from the unexpanded body. Check
    // what it compiled to, as compile_lambda does for parameters: a
    // definition with no frame of this scope's to land in, a closure
    // reaching a slot binding by name, or an assignment to one (a
    // macro's doing, all three) means this scope needs its frame.
    if (frameless) {
        bool unsafe = !needs_frame &&
                      code_defines_outside_own_frames(cctx->code,
                                                      body_code_start,
                                                      cctx->body_frame_end);
        if (unsafe || slot_bindings_unsafe(cctx, saved_binding_count,
                                           body_children_start))
            let_scope_ban(cctx, scope);
    }
    if (in_scope)
        let_scope_leave(cctx, &outer_scope);
    cctx->let_binding_count = saved_binding_count;
    cctx->let_slot_next = saved_slot_next;
    free(param_ids);
    free(param_slots);

    // Restore compile-time environment and known_lambdas
    cctx->env = saved_env;
    cctx->known_lambdas = saved_known;

    // Pop environment frame
    if (needs_frame)
        emit_popenv(cctx);

    *result = dynamic_result();
    return true;
}

// A loop being compiled in place, linked from the innermost outwards.
struct open_loop {
    struct open_loop *outer;
    int64_t name;
    unsigned name_frame; // position of the compile-env frame binding name
    unsigned arity;
    unsigned first_slot; // of its variables, in order
    unsigned start;      // ip its calls jump to
    unsigned env_depth;  // environment frames pushed at start
};

// (let name ((var arg) ...) body ...), given as name, (lambda (var ...)
// body ...) and the args; name_in_args if they are in the scope of name.
// Compiled in place if it is a loop (see "Loops compiled in place" above);
// otherwise false, with nothing compiled.
static bool compile_loop_in_place(unsigned name, unsigned lambda,
                                  unsigned args, bool name_in_args,
                                  compile_ctx *cctx)
{
    if (!cctx->let_slots || !IS_PAIR(cdr(lambda)))
        return false;
    unsigned formals = cadr(lambda), body = cddr(lambda);
    int64_t ids[VAR_MASK_BITS];
    unsigned arity, rest, argc;
    if (!lambda_params_validate(formals, &arity, &rest) || rest ||
        !list_length_checked(args, &argc, "application") || argc != arity ||
        arity > VAR_MASK_BITS ||
        cctx->let_slot_next + arity > LET_SLOT_LIMIT)
        return false;
    unsigned n = 0;
    for (unsigned p = formals; p; p = cdr(p))
        ids[n++] = CELL_ID(car(p));

    struct let_scope outer_scope;
    uint64_t scope = let_scope_enter(cctx, &outer_scope);
    if (let_scope_banned(cctx, scope) || !proper_list_silent(body) ||
        (name_in_args &&
         loop_name_escapes_body(args, CELL_ID(name), false, cctx->env)) ||
        !loop_stays_in_place(CELL_ID(name), ids, n, body, cctx->env)) {
        let_scope_leave(cctx, &outer_scope);
        return false;
    }

    GC_GUARD;
    gc_protect(&name);
    gc_protect(&formals);
    gc_protect(&body);
    gc_protect(&args);
    unsigned saved_env = cctx->env;
    gc_protect(&saved_env);
    unsigned saved_slot_next = cctx->let_slot_next;
    unsigned saved_binding_count = cctx->let_binding_count;
    unsigned tail = cctx->tail_levels;
    unsigned code_start = cctx->code->code_len;
    unsigned children_start = cctx->code->children_len;

    cctx->tail_levels = 0;
    for (; args; args = cdr(args))
        compile_expr_internal(car(args), cctx);
    if (!name_in_args) {
        code_start = cctx->code->code_len;
        children_start = cctx->code->children_len;
    }
    cctx->env = extend_compile_env_with_binding(cctx->env, name);
    unsigned name_frame = compile_env_length(cctx->env);
    cctx->env = extend_compile_env_with_names(cctx->env, formals);
    bool fits = true;
    for (unsigned k = 0; k < arity; k++)
        fits = let_binding_push(cctx, name_frame + 1, ids[k],
                                cctx->let_slot_next++) &&
               fits;
    if (cctx->let_slot_next > cctx->let_slot_max)
        cctx->let_slot_max = cctx->let_slot_next;
    for (unsigned k = arity; k-- > 0;)
        emit2(cctx, OP_LOCAL_SET_VOID, saved_slot_next + k);

    struct open_loop loop = {
        cctx->open_loop, CELL_ID(name),          name_frame,     arity,
        saved_slot_next, cctx->code->code_len, cctx->env_depth};
    cctx->open_loop = &loop;
    cctx->open_loop_count++;
    cctx->tail_levels = tail + 1;
    compile_body(body, cctx);
    cctx->tail_levels = tail;
    cctx->open_loop_count--;
    cctx->open_loop = loop.outer;

    // Check the predictions against what was emitted, as for a let scope:
    // a use of the name other than the calls compiled to jumps looks it up.
    bool unsafe = !fits ||
                  code_defines_outside_own_frames(cctx->code, loop.start,
                                                  cctx->body_frame_end) ||
                  instructions_reach_symbol(cctx->code, code_start,
                                            loop.name) ||
                  children_reach_symbol(cctx->code, children_start,
                                        loop.name) ||
                  slot_bindings_unsafe(cctx, saved_binding_count,
                                       children_start);
    if (unsafe)
        let_scope_ban(cctx, scope);

    let_scope_leave(cctx, &outer_scope);
    cctx->let_binding_count = saved_binding_count;
    cctx->let_slot_next = saved_slot_next;
    cctx->env = saved_env;
    return true;
}

// The position of the innermost compile-env frame binding var_id, 0 if none.
static unsigned compile_binding_frame(unsigned env, int64_t var_id)
{
    unsigned pos = compile_env_length(env);
    for (; IS_PAIR(env); env = cdr(env), pos--)
        if (compile_frame_binds(car(env), var_id))
            return pos;
    return 0;
}

// (name arg ...) where name is a loop being compiled in place and the call
// is in tail position of its body: assign its variables and jump back.
// False, with nothing compiled, for any other call.
static bool compile_loop_call(unsigned name, unsigned args, unsigned argc,
                              compile_ctx *cctx)
{
    const struct open_loop *loop = cctx->open_loop;
    unsigned level = 1;
    while (loop && loop->name != CELL_ID(name)) {
        loop = loop->outer;
        level++;
    }
    if (!loop || cctx->tail_levels < level || argc != loop->arity ||
        compile_binding_frame(cctx->env, loop->name) != loop->name_frame)
        return false;

    GC_GUARD;
    gc_protect(&args);
    unsigned tail = cctx->tail_levels;
    cctx->tail_levels = 0;
    var_mask unchanged = 0;
    unsigned k = 0;
    for (; args; args = cdr(args), k++) {
        unsigned arg = car(args);
        if (IS_ATOM(arg) && find_stack_local_slot(cctx, CELL_ID(arg)) ==
                                (int)(loop->first_slot + k))
            unchanged |= (var_mask)1 << k;
        else
            compile_expr_internal(arg, cctx);
    }
    cctx->tail_levels = tail;
    while (k-- > 0)
        if (!(unchanged >> k & 1))
            emit2(cctx, OP_LOCAL_SET_VOID, loop->first_slot + k);
    // Leave the frames pushed since. The code that follows this jump still
    // has them, so env_depth stays as it is.
    for (unsigned d = cctx->env_depth; d > loop->env_depth; d--)
        emit(cctx, OP_POPENV);
    emit2(cctx, OP_JUMP, loop->start);
    return true;
}

// The name and lambda of (letrec ((name (lambda ...))) body), and the body.
static bool single_lambda_letrec(unsigned expr, unsigned env, unsigned *name,
                                 unsigned *lambda, unsigned *body)
{
    if (!proper_list_silent(expr) || !IS_PAIR(cdr(expr)) ||
        !IS_PAIR(cddr(expr)) || cdddr(expr))
        return false;
    unsigned bindings = cadr(expr);
    if (!IS_PAIR(bindings) || cdr(bindings) ||
        !proper_list_silent(car(bindings)))
        return false;
    unsigned binding = car(bindings);
    if (!binding || !identifier_valid(car(binding)) || !cdr(binding) ||
        cddr(binding) || !form_is_core(cadr(binding), ctx.kw_lambda, env))
        return false;
    *name = car(binding);
    *lambda = cadr(binding);
    *body = caddr(expr);
    return true;
}

static compile_result compile_validated_call(unsigned expr, unsigned argc,
                                             compile_ctx *cctx);

static compile_result compile_call(unsigned expr, compile_ctx *cctx)
{
    unsigned argc;
    if (!list_length_checked(cdr(expr), &argc, "application")) {
        GC_GUARD;
        unsigned msg = make_string_copy("malformed application");
        gc_protect(&msg);
        emit2(cctx, OP_CONST, code_add_const(cctx->code, msg));
        emit3(cctx, OP_PRIM, PERROR, 1);
        return dynamic_result();
    }
    return compile_validated_call(expr, argc, cctx);
}

static compile_result compile_validated_call(unsigned expr, unsigned argc,
                                             compile_ctx *cctx)
{
    unsigned fn_expr = car(expr);
    unsigned args = cdr(expr);
    GC_GUARD;
    gc_protect(&fn_expr);
    gc_protect(&args);

    // ========================================================================
    // Tail recursion modulo cons: (cons E (self a1..an)) in tail position
    // ========================================================================
    // Append E to the accumulator and reuse the ordinary self-call loop for
    // the arguments, so the list is built forwards in constant frame space.
    // This has to come before primitive inlining, which would otherwise
    // compile the cons and leave the recursive call under it.
    unsigned trmc_operands = 0, trmc_call = 0;
    int64_t trmc_op = 0;
    // The guarded loop call unwinds pending environment frames only on its
    // fast path, and updates the original parameter slots even when an inner
    // let shadows their names.
    if (cctx->trmc_mode != TRMC_MODE_NONE && in_tail_position(cctx) &&
        trmc_classify(expr, cctx, &trmc_operands, &trmc_call, &trmc_op)) {
        gc_protect(&trmc_operands);
        gc_protect(&trmc_call);
        unsigned tail = cctx->tail_levels;
        cctx->tail_levels = 0;
        // Classification admits only (op E (self ...)). Evaluate E once;
        // there are no leading n-ary operands to combine or traverse here.
        compile_expr_internal(car(trmc_operands), cctx);
        unsigned accumulate = OP_TRMC_PUSH;
        if (cctx->trmc_mode == TRMC_MODE_HOLE)
            accumulate = trmc_op == PCONS ? OP_TRMC_APPEND : OP_TRMC_SPLICE;
        emit(cctx, accumulate);
        if (accumulate == OP_TRMC_PUSH)
            code_emit(cctx->code, code_add_const(cctx->code, fn_expr));
        cctx->tail_levels = tail;
        emit_self_call_loop(car(trmc_call), cdr(trmc_call), cctx);
        return dynamic_result();
    }

    if (IS_ATOM(fn_expr)) {
        unsigned fn = lookup_silent(CELL_ID(fn_expr), cctx->env);
        if (fn != TOK_ERROR && IS_BUILTIN(fn))
            return compile_primitive_call(fn_expr, args, argc, CELL_ID(fn), cctx);
    }

    if (IS_ATOM(fn_expr) && cctx->open_loop &&
        compile_loop_call(fn_expr, args, argc, cctx))
        return dynamic_result();

    // ((letrec ((name (lambda ...))) name) arg ...): what named let becomes.
    unsigned loop_name, loop_lambda, loop_body;
    if (form_is_core(fn_expr, ctx.kw_letrec, cctx->env) &&
        single_lambda_letrec(fn_expr, cctx->env, &loop_name, &loop_lambda,
                             &loop_body) &&
        IS_ATOM(loop_body) && CELL_ID(loop_body) == CELL_ID(loop_name) &&
        compile_loop_in_place(loop_name, loop_lambda, args, false, cctx))
        return dynamic_result();

    // ========================================================================
    // Loop Optimization: recursive tail call to letrec-bound lambda
    // ========================================================================
    // The VM reuses stack locals when the resolved callee still has this
    // activation's code and environment, without allocating a call frame.
    if (IS_ATOM(fn_expr) && in_tail_position(cctx) &&
        cctx->loop_var_id >= 0 &&
        CELL_ID(fn_expr) == cctx->loop_var_id &&
        cctx->env_depth == 0) {
        // Only safe when not inside nested let/begin frames (env_depth == 0)
        // because JUMP 0 would skip their POPENV instructions
        if (argc == cctx->loop_arity && cctx->loop_arity <= 16) {
            emit_self_call_loop(fn_expr, args, cctx);
            return dynamic_result();
        }
    }

    // ========================================================================
    // Escape Analysis Inlining: (f args) where f is a known lambda
    // ========================================================================
    // If f is bound to a lambda in a let, we can inline it at the call site
    if (IS_ATOM(fn_expr) && cctx->known_lambdas) {
        compile_result result;
        if (compile_known_lambda_call(fn_expr, args, argc, cctx, &result))
            return result;
    }

    // ========================================================================
    // Lambda Inlining: ((lambda (params) body) args) -> inline as let
    // ========================================================================
    // This avoids closure allocation and function call overhead
    if (form_is_core(fn_expr, ctx.kw_lambda, cctx->env)) {
        compile_result result;
        if (compile_lambda_application(fn_expr, args, argc, cctx, &result))
            return result;
    }

    return compile_general_call(fn_expr, args, argc, cctx);
}

// True when the rest of a template spine is an unquote/unquote-splicing/
// quasiquote tail form, e.g. `(a . ,b) which reads as (a unquote b)
static bool qq_compile_spine_tail_unquote(unsigned l, compile_ctx *cctx)
{
    unsigned h = car(l);
    return (IS_KEYWORD(h, ctx.kw_unquote) &&
            !is_keyword_shadowed(CELL_ID(h), cctx->env)) ||
           (IS_KEYWORD(h, ctx.kw_unquote_splicing) &&
            !is_keyword_shadowed(CELL_ID(h), cctx->env)) ||
           (IS_KEYWORD(h, ctx.kw_quasiquote) &&
            !is_keyword_shadowed(CELL_ID(h), cctx->env));
}

// Validate the whole template even after finding an active unquote.
static bool qq_analyze_template(unsigned x, compile_ctx *cctx, int depth,
                                unsigned structural_depth, bool *has_unquote)
{
    COMPILE_STACK_GUARD(false);
    if (structural_depth >= 1024)
        return false;
    if (IS_VECTOR(x)) {
        const vector_data *vector = GET_VECTOR_PTR(x);
        if (!vector_data_well_formed(vector))
            return true;
        for (unsigned i = 0; i < vector->len; i++) {
            if (!qq_analyze_template(vector->data[i], cctx, depth,
                                     structural_depth + 1, has_unquote))
                return false;
        }
        return true;
    }

    if (!IS_PAIR(x))
        return true;
    if (pair_chain_is_circular(x))
        return false;

    unsigned head = car(x);
    if (IS_KEYWORD(head, ctx.kw_unquote) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env)) {
        if (!syntax_arity_checked(x, 1, 1, "unquote"))
            return false;
        if (depth == 1) {
            *has_unquote = true;
            return true;
        }
        return qq_analyze_template(cadr(x), cctx, depth - 1,
                               structural_depth + 1, has_unquote);
    }
    if (IS_KEYWORD(head, ctx.kw_unquote_splicing) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env)) {
        if (!syntax_arity_checked(x, 1, 1, "unquote-splicing"))
            return false;
        if (depth == 1) {
            *has_unquote = true;
            return true;
        }
        return qq_analyze_template(cadr(x), cctx, depth - 1,
                               structural_depth + 1, has_unquote);
    }
    if (IS_KEYWORD(head, ctx.kw_quasiquote) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env)) {
        return syntax_arity_checked(x, 1, 1, "quasiquote") &&
               qq_analyze_template(cadr(x), cctx, depth + 1,
                               structural_depth + 1, has_unquote);
    }

    unsigned l = x;
    for (; IS_PAIR(l); l = cdr(l)) {
        // (... . ,tail) reads as (... unquote tail): the rest of the spine
        // is an unquote form, not further elements
        if (l != x && qq_compile_spine_tail_unquote(l, cctx))
            return qq_analyze_template(l, cctx, depth, structural_depth + 1,
                                       has_unquote);
        if (!qq_analyze_template(car(l), cctx, depth, structural_depth + 1,
                                 has_unquote))
            return false;
    }
    if (l && !qq_analyze_template(l, cctx, depth, structural_depth + 1,
                                  has_unquote))
        return false;

    return true;
}

static void compile_qq_error(compile_ctx *cctx, const char *message)
{
    unsigned msg = make_string_copy(message);
    gc_protect(&msg);
    emit2(cctx, OP_CONST, code_add_const(cctx->code, msg));
    emit3(cctx, OP_PRIM, PERROR, 1);
    gc_unprotect(1);
}

static void compile_qq_rec(unsigned x, compile_ctx *cctx, int depth);

// Compile one segment of a spliced template as a proper list.
static void compile_qq_segment(unsigned elem, compile_ctx *cctx, int depth)
{
    if (qq_is_splice(elem, cctx->env, depth)) {
        compile_expr_internal(cadr(elem), cctx);
        // Validate and copy the splice before evaluating the next element.
        emit2(cctx, OP_CONST, code_add_const(cctx->code, 0));
        emit3(cctx, OP_PRIM, PAPPEND, 2);
    } else {
        compile_qq_rec(elem, cctx, depth);
        emit(cctx, OP_LIST1);
    }
}

// Compile quasiquote recursively - generates runtime code
static void compile_qq_rec(unsigned x, compile_ctx *cctx, int depth)
{
    if (compile_stack_exhausted || c_stack_exhausted()) {
        compile_stack_exhausted = true;
        emit2(cctx, OP_CONST, code_add_const(cctx->code, 0));
        return;
    }
    // The compile calls below allocate (macro expansion, env frames), so the
    // template and traversal cursor must stay rooted across them
    GC_GUARD;
    gc_protect(&x);

    if (IS_VECTOR(x)) {
        const vector_data *vector = GET_VECTOR_PTR(x);
        unsigned len = vector_data_well_formed(vector) ? vector->len : 0;
        unsigned segments = 0, pending = 0;
        for (unsigned i = 0; i < len; i++) {
            // The rooted vector keeps its backing array alive. GC forwards
            // the elements in place when it moves their cells.
            unsigned elem = vector->data[i];
            if (qq_is_splice(elem, cctx->env, depth)) {
                if (pending) {
                    emit3(cctx, OP_PRIM, PVECTOR, pending);
                    segments++;
                    pending = 0;
                }
                compile_expr_internal(cadr(elem), cctx);
                // Validate and snapshot before evaluating later elements.
                emit3(cctx, OP_PRIM, PVECSPLICE, 1);
                segments++;
            } else {
                compile_qq_rec(elem, cctx, depth);
                pending++;
            }
        }
        if (pending || segments == 0) {
            emit3(cctx, OP_PRIM, PVECTOR, pending);
            segments++;
        }
        // A lone segment is already a fresh vector.
        if (segments > 1)
            emit3(cctx, OP_PRIM, PVECAPPEND, segments);
        return;
    }

    if (!IS_PAIR(x)) {
        // Non-pair: just quote it. Quoted data never shows a core alias.
        x = macros_strip_core_aliases(x);
        emit2(cctx, OP_CONST, code_add_const(cctx->code, x));
        return;
    }

    unsigned head = car(x);

    // (unquote expr) at depth 1: compile the expression
    if (IS_KEYWORD(head, ctx.kw_unquote) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env) && depth == 1) {
        compile_expr_internal(cadr(x), cctx);
        return;
    }

    if (IS_KEYWORD(head, ctx.kw_unquote_splicing) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env) &&
        depth == 1) {
        compile_qq_error(cctx, "unquote-splicing not inside list");
        return;
    }

    // (unquote expr) at depth > 1: decrement depth and wrap result
    if (IS_KEYWORD(head, ctx.kw_unquote) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env) && depth > 1) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, ctx.atom_unquote));
        compile_qq_rec(cadr(x), cctx, depth - 1);
        emit(cctx, OP_LIST2);
        return;
    }

    // (unquote-splicing expr) at depth > 1: decrement depth and wrap result
    if (IS_KEYWORD(head, ctx.kw_unquote_splicing) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env) &&
        depth > 1) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, ctx.atom_unquote_splicing));
        compile_qq_rec(cadr(x), cctx, depth - 1);
        emit(cctx, OP_LIST2);
        return;
    }

    // Nested quasiquote: keep structure but recurse with depth+1
    if (IS_KEYWORD(head, ctx.kw_quasiquote) &&
        !is_keyword_shadowed(CELL_ID(head), cctx->env)) {
        emit2(cctx, OP_CONST, code_add_const(cctx->code, ctx.atom_quasiquote));
        compile_qq_rec(cadr(x), cctx, depth + 1);
        emit(cctx, OP_LIST2);
        return;
    }

    unsigned last_splice = 0;
    for (unsigned l = x; depth == 1 && IS_PAIR(l); l = cdr(l)) {
        if (!last_splice && l != x && qq_compile_spine_tail_unquote(l, cctx))
            break;
        unsigned elem = car(l);
        // Once segment assembly is required, keep potentially shadowed
        // splices in that prefix. An earlier expression may affect scope.
        if (last_splice ? IS_PAIR(elem) &&
                              IS_KEYWORD(car(elem), ctx.kw_unquote_splicing)
                        : qq_is_splice(elem, cctx->env, depth))
            last_splice = l;
    }
    gc_protect(&last_splice);

    unsigned cursor = x;
    gc_protect(&cursor);
    unsigned segments = 0, suffix = 0;
    for (; IS_PAIR(cursor); cursor = cdr(cursor)) {
        if (cursor != x && qq_compile_spine_tail_unquote(cursor, cctx))
            break;
        if (last_splice) {
            compile_qq_segment(car(cursor), cctx, depth);
            segments++;
            if (cursor == last_splice)
                last_splice = 0;
        } else {
            compile_qq_rec(car(cursor), cctx, depth);
            suffix++;
        }
    }
    if (cursor) {
        // Preserve the identity of a dynamic dotted tail.
        compile_qq_rec(cursor, cctx, depth);
        for (unsigned i = 0; i < suffix; i++)
            emit(cctx, OP_CONS);
    } else {
        emit_stack_list(cctx, suffix);
    }
    for (unsigned i = 0; i < segments; i++)
        emit3(cctx, OP_PRIM, PAPPEND, 2);
}

// Quasiquote expansion
static compile_result compile_quasiquote(unsigned expr, compile_ctx *cctx)
{
    if (!syntax_arity_checked(expr, 1, 1, "quasiquote"))
        return emit_syntax_error(cctx, "quasiquote: invalid syntax");

    unsigned tmpl = cadr(expr);
    bool has_unquote = false;
    if (!qq_analyze_template(tmpl, cctx, 1, 0, &has_unquote))
        return emit_syntax_error(cctx, "quasiquote: invalid syntax");

    // Check if quasiquote has any unquotes that need runtime evaluation
    if (!has_unquote) {
        // No unquotes - can expand at compile time
        unsigned expanded = qq_expand_validated(tmpl, cctx->env);
        if (expanded == TOK_ERROR) {
            show_error("quasiquote expansion failed");
            emit(cctx, OP_HALT);
            return dynamic_result();
        }
        expanded = macros_strip_core_aliases(expanded);
        gc_protect(&expanded);
        emit2(cctx, OP_CONST, code_add_const(cctx->code, expanded));
        gc_unprotect(1);
        return const_result(expanded);
    }

    // Has unquotes - generate runtime code. The unquoted expressions are
    // never in tail position, even when the quasiquote is: the template's
    // value is assembled after they return, so a tail call there would
    // return the unquoted value alone from the enclosing procedure.
    unsigned tail = cctx->tail_levels;
    cctx->tail_levels = 0;
    compile_qq_rec(tmpl, cctx, 1);
    cctx->tail_levels = tail;
    return dynamic_result();
}

// ============================================================================
// Top-Level Compilation
// ============================================================================

// Compile expr, a procedure to be named name if that is not 0.
static code_object *compile_unit(unsigned expr, unsigned name, unsigned env,
                                 unsigned terminator)
{
    GC_GUARD;
    gc_protect(&expr);
    gc_protect(&name);
    gc_protect(&env);

    compile_ctx *cctx = cctx_new(NULL, env);
    if (!cctx)
        return NULL;
    cctx->tail_levels = 0;
    procedure_name_expr = 0; // a panic may have left them set
    compile_unit_count++;
    cctx->code->toplevel = true;

    // A unit compiled from inside another (a procedural transformer calling
    // eval) has its own verdict.
    bool outer_exhausted = compile_stack_exhausted;
    compile_stack_exhausted = false;
    if (name)
        compile_named_value(expr, name, cctx);
    else
        compile_expr_internal(expr, cctx);
    bool exhausted = compile_stack_exhausted;
    compile_stack_exhausted = outer_exhausted;
    if (exhausted) {
        // The code object is unreachable now; the code-object sweep frees it.
        cctx_free(cctx);
        show_error("Aborting!: maximum recursion depth exceeded");
        return NULL;
    }
    emit(cctx, terminator);

    code_object *result = cctx->code;
    peephole_optimize(result);
    cctx_free(cctx);
    return result;
}

code_object *compile_toplevel(unsigned expr, unsigned env)
{
    return compile_unit(expr, 0, env, OP_HALT);
}

// For eval inside a running VM. The VM pushes a frame and runs the unit in
// place, so it ends in RETURN and hands its value back through that frame
// like any call would. HALT would stop the VM with the caller's frames still
// pending.
code_object *compile_for_eval(unsigned expr, unsigned env)
{
    return compile_unit(expr, 0, env, OP_RETURN);
}

bool compile_postponed(code_object *code)
{
    // This may be called from a macro's transformer, while something else is
    // being compiled.
    GC_GUARD;
    unsigned outer_name_expr = procedure_name_expr;
    int64_t outer_name_id = procedure_name_id;
    gc_protect(&outer_name_expr);
    unsigned errors = syntax_errors;
    code->postponed = false;
    postponed_count--;
    code_object *unit = compile_unit(code->constants[0], code->constants[1],
                                     ctx.global_environment, OP_RETURN);
    procedure_name_expr = outer_name_expr;
    procedure_name_id = outer_name_id;
    if (!unit || unit->children_len != 1)
        return false;
    code_become(code, unit->children[0]);
    if (syntax_errors != errors)
        fprintf(stderr, "Warning: syntax error in %s of the stdlib\n",
                code_name(code));
    return true;
}

void compile_all_postponed(void)
{
    // Compiling one adds others to the front of the registry.
    code_object *code = code_object_registry;
    while (code && postponed_count) {
        if (code->postponed) {
            compile_postponed(code);
            code = code_object_registry;
        } else {
            code = code->gc_next;
        }
    }
}
