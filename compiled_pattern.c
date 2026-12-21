/**
 * @file compiled_pattern.c
 * @brief Compiled pattern matching for syntax-rules macros
 *
 * This file implements pattern compilation and execution for hygienic macros.
 * Patterns are compiled to bytecode at macro definition time and executed
 * during expansion.
 *
 * ## Lifecycle
 * 1. compile_pattern() creates a compiled_pattern from a syntax-rules pattern
 * 2. execute_pattern() runs the bytecode against macro input
 * 3. GC updates constants during collection
 * 4. gc_sweep_patterns() frees unreachable patterns
 */

#include "compiled_pattern.h"
#include "context.h"
#include "env.h"
#include "macros.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// ============================================================================
// Pattern Registry (for GC)
// ============================================================================

compiled_pattern *compiled_pattern_registry = NULL;
static pat_match_state *active_match_state = NULL;

// A lisp_panic longjmp out of execute_pattern skips its restore of the
// previous match state, leaving active_match_state pointing into a dead stack
// frame that the next collection would walk.
void pattern_reset_after_panic(void)
{
    active_match_state = NULL;
}

// Registrations since the last sweep, how many survived it, and the
// full-collection count it ran at: gc_sweep_patterns_if_due rate-limits the
// heap scan with them, as gc_sweep_code_objects_if_due does for code.
static size_t patterns_since_sweep;
static size_t patterns_live_after_sweep;
static unsigned major_collections_at_last_pattern_sweep;

// Whether a pointer is a live registered pattern is asked on every macro
// expansion (once per rule), for every pattern cell the sweep finds, and on
// every registration, so it is answered from a set of the registered
// pointers rather than by walking the list: walking made expansion cost grow
// with the number of patterns ever defined and not yet swept. The list stays
// for iteration. The set is open-addressed with linear probing, at most half
// full, and compares pointers without following them - the pointer asked
// about may be stale or bogus. If it cannot grow, it is dropped for good and
// the list walk answers instead.
static compiled_pattern **pattern_set;
static size_t pattern_set_cap; // a power of two, or 0
static size_t pattern_set_used;
static bool pattern_set_failed;

static size_t pattern_set_home(const compiled_pattern *pat, size_t cap)
{
    uint64_t h = (uint64_t)(uintptr_t)pat * 0x9E3779B97F4A7C15ull;
    return (size_t)(h >> 32) & (cap - 1);
}

static bool pattern_set_grow(void)
{
    size_t cap = pattern_set_cap ? pattern_set_cap * 2 : 256;
    if (cap > UINT_MAX)
        return false;
    compiled_pattern **slots =
        checked_calloc_array((unsigned)cap, sizeof *slots);
    if (!slots)
        return false;
    for (size_t i = 0; i < pattern_set_cap; i++) {
        compiled_pattern *pat = pattern_set[i];
        if (!pat)
            continue;
        size_t j = pattern_set_home(pat, cap);
        while (slots[j])
            j = (j + 1) & (cap - 1);
        slots[j] = pat;
    }
    free(pattern_set);
    pattern_set = slots;
    pattern_set_cap = cap;
    return true;
}

static void pattern_set_insert(compiled_pattern *pat)
{
    if (pattern_set_failed)
        return;
    if ((pattern_set_used + 1) * 2 > pattern_set_cap && !pattern_set_grow()) {
        free(pattern_set);
        pattern_set = NULL;
        pattern_set_cap = 0;
        pattern_set_used = 0;
        pattern_set_failed = true;
        return;
    }
    size_t i = pattern_set_home(pat, pattern_set_cap);
    while (pattern_set[i]) {
        if (pattern_set[i] == pat)
            return;
        i = (i + 1) & (pattern_set_cap - 1);
    }
    pattern_set[i] = pat;
    pattern_set_used++;
}

// Delete by shifting later members of the probe run back, so no tombstones
// are needed.
static void pattern_set_remove(const compiled_pattern *pat)
{
    if (!pattern_set_cap)
        return;
    size_t mask = pattern_set_cap - 1;
    size_t i = pattern_set_home(pat, pattern_set_cap);
    while (pattern_set[i] != pat) {
        if (!pattern_set[i])
            return;
        i = (i + 1) & mask;
    }
    pattern_set[i] = NULL;
    pattern_set_used--;
    for (size_t j = (i + 1) & mask; pattern_set[j]; j = (j + 1) & mask) {
        size_t home = pattern_set_home(pattern_set[j], pattern_set_cap);
        // Move it into the hole unless its home lies cyclically in (i, j].
        if (((j - home) & mask) >= ((j - i) & mask)) {
            pattern_set[i] = pattern_set[j];
            pattern_set[j] = NULL;
            i = j;
        }
    }
}

void pattern_register(compiled_pattern *pat)
{
    if (!pat || compiled_pattern_is_registered(pat))
        return;
    pat->gc_next = compiled_pattern_registry;
    compiled_pattern_registry = pat;
    pattern_set_insert(pat);
    patterns_since_sweep++;
}

static void pattern_unregister(compiled_pattern *pat)
{
    compiled_pattern **prev = &compiled_pattern_registry;
    while (*prev) {
        if (*prev == pat) {
            *prev = pat->gc_next;
            pat->gc_next = NULL;
            pattern_set_remove(pat);
            return;
        }
        prev = &(*prev)->gc_next;
    }
}

// ============================================================================
// Allocation and Cleanup
// ============================================================================

static void compiled_pattern_destroy_unregistered(compiled_pattern *pat);

static bool pattern_arrays_well_formed(const compiled_pattern *pat)
{
    return pat && pat->code_len <= pat->code_cap &&
           pat->const_len <= pat->const_cap && pat->var_count <= pat->var_cap &&
           (pat->code_len == 0 || pat->code != NULL) &&
           (pat->const_len == 0 || pat->constants != NULL) &&
           (pat->var_count == 0 || pat->var_slots != NULL);
}

static vector_data *pattern_vector_data(unsigned value)
{
    if (!IS_VECTOR(value))
        return NULL;
    vector_data *vd = GET_VECTOR_PTR(value);
    return vector_data_well_formed(vd) ? vd : NULL;
}

compiled_pattern *compiled_pattern_new(void)
{
    compiled_pattern *pat = checked_calloc_array(1, sizeof(compiled_pattern));
    if (!pat)
        return NULL;

    pat->code_cap = 32;
    pat->code = checked_malloc_array(pat->code_cap, sizeof(pat_instruction));
    if (!pat->code) {
        compiled_pattern_destroy_unregistered(pat);
        return NULL;
    }

    pat->const_cap = 8;
    pat->constants = checked_malloc_array(pat->const_cap, sizeof(unsigned));
    if (!pat->constants) {
        compiled_pattern_destroy_unregistered(pat);
        return NULL;
    }

    pat->var_cap = 8;
    pat->var_slots = checked_malloc_array(pat->var_cap, sizeof(pat_var_slot));
    if (!pat->var_slots) {
        compiled_pattern_destroy_unregistered(pat);
        return NULL;
    }

    // Register with GC
    pattern_register(pat);

    return pat;
}

void compiled_pattern_free(compiled_pattern *pat)
{
    if (!pat || !compiled_pattern_is_registered(pat))
        return;
    pattern_unregister(pat);
    free(pat->code);
    free(pat->constants);
    free(pat->var_slots);
    free(pat);
}

static void compiled_pattern_destroy_unregistered(compiled_pattern *pat)
{
    if (!pat)
        return;
    free(pat->code);
    free(pat->constants);
    free(pat->var_slots);
    free(pat);
}

// ============================================================================
// Bytecode Emission
// ============================================================================

void pattern_emit(compiled_pattern *pat, unsigned opcode, unsigned operand)
{
    if (pat->code_len >= pat->code_cap) {
        unsigned new_cap =
            checked_grow_capacity(pat->code_cap, sizeof(pat_instruction),
                                  "pattern_emit: capacity overflow");
        pat_instruction *new_code = checked_realloc_array(
            pat->code, new_cap, sizeof(pat_instruction));
        if (!new_code)
            lisp_panic("pattern_emit: realloc failed");
        pat->code = new_code;
        pat->code_cap = new_cap;
    }
    pat->code[pat->code_len].opcode = opcode;
    pat->code[pat->code_len].operand = operand;
    pat->code_len++;
}

unsigned pattern_current_pos(compiled_pattern *pat)
{
    return pat->code_len;
}

void pattern_patch(compiled_pattern *pat, unsigned pos, unsigned value)
{
    if (!pat || pos >= pat->code_len)
        lisp_panic("pattern_patch: position out of bounds");
    pat->code[pos].operand = value;
}

// ============================================================================
// Constant Pool
// ============================================================================

unsigned pattern_add_constant(compiled_pattern *pat, unsigned value)
{
    // Check if constant already exists
    for (unsigned i = 0; i < pat->const_len; i++) {
        if (pat->constants[i] == value)
            return i;
    }

    if (pat->const_len >= pat->const_cap) {
        unsigned new_cap = checked_grow_capacity(
            pat->const_cap, sizeof(unsigned),
            "pattern_add_constant: capacity overflow");
        unsigned *new_constants =
            checked_realloc_array(pat->constants, new_cap, sizeof(unsigned));
        if (!new_constants)
            lisp_panic("pattern_add_constant: realloc failed");
        pat->constants = new_constants;
        pat->const_cap = new_cap;
    }
    pat->constants[pat->const_len] = value;
    return pat->const_len++;
}

// ============================================================================
// Variable Slots
// ============================================================================

unsigned pattern_add_var(compiled_pattern *pat, unsigned atom, bool is_ellipsis,
                         unsigned depth)
{
    // Check if variable already exists
    for (unsigned i = 0; i < pat->var_count; i++) {
        if (pat->var_slots[i].atom == atom) {
            // Update ellipsis status if needed
            if (is_ellipsis && !pat->var_slots[i].is_ellipsis) {
                pat->var_slots[i].is_ellipsis = true;
                pat->var_slots[i].depth = depth;
            }
            return i;
        }
    }

    if (pat->var_count >= pat->var_cap) {
        unsigned new_cap =
            checked_grow_capacity(pat->var_cap, sizeof(pat_var_slot),
                                  "pattern_add_var: capacity overflow");
        pat_var_slot *new_slots = checked_realloc_array(
            pat->var_slots, new_cap, sizeof(pat_var_slot));
        if (!new_slots)
            lisp_panic("pattern_add_var: realloc failed");
        pat->var_slots = new_slots;
        pat->var_cap = new_cap;
    }

    pat->var_slots[pat->var_count].atom = atom;
    pat->var_slots[pat->var_count].is_ellipsis = is_ellipsis;
    pat->var_slots[pat->var_count].depth = depth;
    return pat->var_count++;
}

// ============================================================================
// GC Integration
// ============================================================================

static void update_all_patterns(unsigned (*update)(unsigned))
{
    for (compiled_pattern *pat = compiled_pattern_registry; pat;
         pat = pat->gc_next) {
        if (!pattern_arrays_well_formed(pat))
            continue;
        // Update constants
        for (unsigned i = 0; i < pat->const_len; i++) {
            pat->constants[i] = update(pat->constants[i]);
        }
        // Update variable atoms
        for (unsigned i = 0; i < pat->var_count; i++) {
            pat->var_slots[i].atom = update(pat->var_slots[i].atom);
        }
    }
}

// Update constants during major GC (called before scan phase)
void gc_update_all_patterns(void)
{
    update_all_patterns(collect);
}

void minor_gc_update_all_patterns(void)
{
    update_all_patterns(collect_to_old);
}

static void update_match_state_roots(pat_match_state *state,
                                     unsigned (*update)(unsigned))
{
    if (!state)
        return;

    state->input = update(state->input);
    state->literal_closure_env = update(state->literal_closure_env);
    state->literal_use_env = update(state->literal_use_env);
    state->vec_iter_vec = update(state->vec_iter_vec);
    for (unsigned i = 0; i < state->vec_sp; i++)
        state->vec_stack[i].vec = update(state->vec_stack[i].vec);

    for (unsigned i = 0; i < state->input_sp; i++) {
        state->input_stack[i] = update(state->input_stack[i]);
    }
    for (unsigned i = 0; i < state->choice_sp; i++) {
        state->choices[i].input = update(state->choices[i].input);
        state->choices[i].vec_iter_vec = update(state->choices[i].vec_iter_vec);
        for (unsigned j = 0; j < state->choices[i].vec_sp; j++)
            state->choices[i].vec_stack[j].vec =
                update(state->choices[i].vec_stack[j].vec);
        unsigned n = state->pattern ? state->pattern->var_count : 0;
        for (unsigned j = 0; j < n; j++) {
            if (state->choices[i].bindings)
                state->choices[i].bindings[j] =
                    update(state->choices[i].bindings[j]);
        }
        unsigned total = n * state->max_depth;
        for (unsigned j = 0; j < total; j++) {
            if (state->choices[i].level_lists)
                state->choices[i].level_lists[j] =
                    update(state->choices[i].level_lists[j]);
            if (state->choices[i].level_tails)
                state->choices[i].level_tails[j] =
                    update(state->choices[i].level_tails[j]);
        }
    }

    unsigned n = state->pattern ? state->pattern->var_count : 0;
    for (unsigned i = 0; i < n; i++) {
        if (state->bindings)
            state->bindings[i] = update(state->bindings[i]);
    }
    unsigned total = n * state->max_depth;
    for (unsigned i = 0; i < total; i++) {
        if (state->level_lists)
            state->level_lists[i] = update(state->level_lists[i]);
        if (state->level_tails)
            state->level_tails[i] = update(state->level_tails[i]);
    }
}

void gc_update_active_pattern_state(void)
{
    update_match_state_roots(active_match_state, collect);
}

void minor_gc_update_active_pattern_state(void)
{
    update_match_state_roots(active_match_state, collect_to_old);
}

bool compiled_pattern_is_registered(const compiled_pattern *needle)
{
    if (!needle)
        return false;
    if (!pattern_set_failed) {
        if (!pattern_set_cap)
            return false;
        size_t i = pattern_set_home(needle, pattern_set_cap);
        for (; pattern_set[i]; i = (i + 1) & (pattern_set_cap - 1))
            if (pattern_set[i] == needle)
                return true;
        return false;
    }
    for (compiled_pattern *pat = compiled_pattern_registry; pat;
         pat = pat->gc_next) {
        if (pat == needle)
            return true;
    }
    return false;
}

bool is_compiled_pattern_object(unsigned value)
{
    return IS_CELL(value) && CELL_TYPE(value) == BT_COMPILED_PATTERN &&
           compiled_pattern_is_registered(
               (const compiled_pattern *)CELL_PTR(value));
}

// Mark a registered pattern as reachable.
void gc_mark_pattern(compiled_pattern *pat)
{
    if (!compiled_pattern_is_registered(pat) || pat->gc_marked)
        return;
    pat->gc_marked = true;
}

// Sweep unreachable patterns after GC
void gc_sweep_patterns(void)
{
    // First, clear all marks
    for (compiled_pattern *pat = compiled_pattern_registry; pat;
         pat = pat->gc_next) {
        pat->gc_marked = false;
    }

    // Walk the heap and mark patterns referenced by BT_COMPILED_PATTERN cells
    // Scan old generation: [mmin, hptr)
    for (unsigned i = ctx.mmin; i < ctx.hptr; i++) {
        if (CELL_TYPE(i) == BT_COMPILED_PATTERN) {
            compiled_pattern *pat = (compiled_pattern *)CELL_PTR(i);
            gc_mark_pattern(pat);
        }
    }
    // Scan nursery if generational GC is enabled
    if (ctx.card_table) {
        for (unsigned i = ctx.nursery_start; i < ctx.nursery_ptr; i++) {
            if (CELL_TYPE(i) == BT_COMPILED_PATTERN) {
                compiled_pattern *pat = (compiled_pattern *)CELL_PTR(i);
                gc_mark_pattern(pat);
            }
        }
    }
    if (active_match_state) {
        gc_mark_pattern(active_match_state->pattern);
    }

    // Sweep: remove unreachable patterns from registry
    size_t live = 0;
    compiled_pattern **prev = &compiled_pattern_registry;
    while (*prev) {
        compiled_pattern *pat = *prev;
        if (!pat->gc_marked) {
            // Unlink from registry
            *prev = pat->gc_next;
            pattern_set_remove(pat);
            // Free the pattern
            compiled_pattern_destroy_unregistered(pat);
        } else {
            live++;
            prev = &pat->gc_next;
        }
    }
    patterns_since_sweep = 0;
    patterns_live_after_sweep = live;
    major_collections_at_last_pattern_sweep = ctx.major_gc_count;
}

// Sweep only when it can pay for the scan of the whole heap it needs: a full
// collection has run since the last sweep (only then can cells holding
// patterns have been freed), or enough patterns have been registered to
// amortise it. Sweeping after every top-level form made loading a file cost
// O(forms x heap).
void gc_sweep_patterns_if_due(void)
{
    size_t threshold = patterns_live_after_sweep;
    if (threshold < 4096)
        threshold = 4096;
    if (ctx.major_gc_count != major_collections_at_last_pattern_sweep ||
        patterns_since_sweep >= threshold)
        gc_sweep_patterns();
}

// ============================================================================
// Debug: Disassembler
// ============================================================================

static const char *opcode_names[] = {
    [PAT_INPUT_CAR] = "INPUT_CAR",
    [PAT_INPUT_CDR] = "INPUT_CDR",
    [PAT_INPUT_POP] = "INPUT_POP",
    [PAT_INPUT_ADVANCE] = "INPUT_ADVANCE",
    [PAT_INPUT_VECREF] = "INPUT_VECREF",
    [PAT_CHECK_PAIR] = "CHECK_PAIR",
    [PAT_CHECK_NULL] = "CHECK_NULL",
    [PAT_CHECK_ATOM] = "CHECK_ATOM",
    [PAT_CHECK_VECTOR] = "CHECK_VECTOR",
    [PAT_CHECK_VECLEN] = "CHECK_VECLEN",
    [PAT_CHECK_VECLEN_MIN] = "CHECK_VECLEN_MIN",
    [PAT_VEC_ELLIPSIS_INIT] = "VEC_ELLIPSIS_INIT",
    [PAT_VEC_ELLIPSIS_NEXT] = "VEC_ELLIPSIS_NEXT",
    [PAT_VEC_ELLIPSIS_DONE] = "VEC_ELLIPSIS_DONE",
    [PAT_INPUT_VEC_ITER] = "INPUT_VEC_ITER",
    [PAT_INPUT_VECREF_END] = "INPUT_VECREF_END",
    [PAT_MATCH_ATOM_ID] = "MATCH_ATOM_ID",
    [PAT_CHECK_TAIL_PAIRS] = "CHECK_TAIL_PAIRS",
    [PAT_MATCH_LITERAL] = "MATCH_LITERAL",
    [PAT_BIND_VAR] = "BIND_VAR",
    [PAT_BIND_UNDERSCORE] = "BIND_UNDERSCORE",
    [PAT_CHOICE_POINT] = "CHOICE_POINT",
    [PAT_COMMIT] = "COMMIT",
    [PAT_ELLIPSIS_SAVE] = "ELLIPSIS_SAVE",
    [PAT_ELLIPSIS_ACCUM] = "ELLIPSIS_ACCUM",
    [PAT_ELLIPSIS_LIST] = "ELLIPSIS_LIST",
    [PAT_JUMP] = "JUMP",
    [PAT_SUCCESS] = "SUCCESS",
};

const char *pattern_opcode_name(unsigned op)
{
    if (op >= PAT_OPCODE_COUNT || !opcode_names[op])
        return "???";
    return opcode_names[op];
}

static bool pattern_jump_target_is_valid(compiled_pattern *pat,
                                         unsigned target)
{
    return target <= pat->code_len;
}

static bool pattern_bytecode_is_well_formed(compiled_pattern *pat)
{
    // Patterns are registry-managed.  Validate their backing-array metadata
    // before following instruction operands or allocating match-state arrays.
    if (!pat || !compiled_pattern_is_registered(pat) ||
        !pattern_arrays_well_formed(pat) || pat->code_len == 0)
        return false;

    for (unsigned i = 0; i < pat->code_len; i++) {
        pat_instruction *instr = &pat->code[i];

        if (instr->opcode >= PAT_OPCODE_COUNT)
            return false;

        switch (instr->opcode) {
        case PAT_MATCH_LITERAL:
            if (instr->operand >= pat->const_len)
                return false;
            break;

        case PAT_BIND_VAR:
            if (instr->operand >= pat->var_count)
                return false;
            break;

        case PAT_CHOICE_POINT:
        case PAT_VEC_ELLIPSIS_NEXT:
        case PAT_JUMP:
            if (!pattern_jump_target_is_valid(pat, instr->operand))
                return false;
            break;

        default:
            break;
        }
    }

    return true;
}

void pattern_disassemble(compiled_pattern *pat)
{
    if (!pat) {
        printf("=== Compiled Pattern: <null> ===\n");
        return;
    }
    if (!pattern_arrays_well_formed(pat)) {
        printf("=== Compiled Pattern: <invalid> ===\n");
        return;
    }

    printf("=== Compiled Pattern ===\n");
    printf("Variables (%u):\n", pat->var_count);
    for (unsigned i = 0; i < pat->var_count; i++) {
        printf("  [%u] atom=%u ellipsis=%d depth=%u\n", i,
               pat->var_slots[i].atom, pat->var_slots[i].is_ellipsis,
               pat->var_slots[i].depth);
    }
    printf("Constants (%u):\n", pat->const_len);
    for (unsigned i = 0; i < pat->const_len; i++) {
        printf("  [%u] %u\n", i, pat->constants[i]);
    }
    printf("Code (%u instructions):\n", pat->code_len);
    for (unsigned i = 0; i < pat->code_len; i++) {
        unsigned op = pat->code[i].opcode;
        unsigned operand = pat->code[i].operand;
        printf("  %3u: %-16s %u\n", i, pattern_opcode_name(op), operand);
    }
    printf("========================\n");
}

// ============================================================================
// Pattern Compilation (Phase 2)
// ============================================================================

// Forward declarations for compiler
typedef struct {
    compiled_pattern *pattern;
    unsigned literals;
    int64_t ellipsis_id;
    unsigned ellipsis_depth;
} pattern_compile_ctx;

// Forward declaration
static void compile_pattern_node(unsigned pattern, pattern_compile_ctx *pctx);

// Compile ellipsis pattern: (elem ... rest)
static void compile_ellipsis(unsigned pattern, pattern_compile_ctx *pctx)
{
    unsigned elem = car(pattern);
    unsigned rest = cddr(pattern);  // Skip the ellipsis symbol

    // Strategy: greedy with backtracking. Consume as many elements as
    // possible; each iteration leaves a choice point that falls back to
    // matching rest with the elements consumed so far. R7RS requires the
    // greedy split: (x ... . r) on (1 2 3) binds x=(1 2 3), r=(), not
    // x=() r=(1 2 3) as a lazy (rest-first) strategy would produce.

    // Element loop: vars inside are ellipsis-bound at depth+1
    pctx->ellipsis_depth++;

    unsigned loop_start = pattern_current_pos(pctx->pattern);

    // Choice point: when consuming another element fails, match rest
    pattern_emit(pctx->pattern, PAT_CHOICE_POINT, 0); // Placeholder
    unsigned choice_patch = pattern_current_pos(pctx->pattern) - 1;

    // Check that we have more input
    pattern_emit(pctx->pattern, PAT_CHECK_PAIR, 0);

    // Save bindings before matching element
    pattern_emit(pctx->pattern, PAT_ELLIPSIS_SAVE, 0);

    // Match car(input) against element pattern
    pattern_emit(pctx->pattern, PAT_INPUT_CAR, 0);
    compile_pattern_node(elem, pctx);
    pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);

    // Accumulate the matched bindings (pass current depth as operand)
    pattern_emit(pctx->pattern, PAT_ELLIPSIS_ACCUM, pctx->ellipsis_depth);

    // Advance to cdr(input)
    pattern_emit(pctx->pattern, PAT_INPUT_ADVANCE, 0);

    pattern_emit(pctx->pattern, PAT_JUMP, loop_start);

    // Rest path (reached by backtracking out of the loop) — compiled at the
    // enclosing depth, so post-ellipsis trailing patterns are NOT registered
    // as ellipsis-bound variables.
    unsigned rest_path = pattern_current_pos(pctx->pattern);
    pattern_patch(pctx->pattern, choice_patch, rest_path);

    // R7RS 4.3.2: in (P ... Pe <ellipsis> Pm+1 ... Pn . Px) the ellipsis
    // takes every element but the n - m the fixed patterns after it need;
    // Px matches only the final cdr. Without this check, backtracking past
    // an element Pe rejects - a literal bound differently at the use site,
    // say - let a dotted Px absorb the rest of the list instead of failing.
    // (A second ellipsis in the rest - not R7RS, but accepted - leaves the
    // split to backtracking as before.)
    unsigned tail_pairs = 0;
    bool fixed_tail = true;
    for (unsigned t = rest; IS_PAIR(t); t = cdr(t)) {
        if (syntax_is_ellipsis(car(t), pctx->ellipsis_id))
            fixed_tail = false;
        tail_pairs++;
    }
    if (fixed_tail)
        pattern_emit(pctx->pattern, PAT_CHECK_TAIL_PAIRS, tail_pairs);

    pctx->ellipsis_depth--;
    compile_pattern_node(rest, pctx);
    pctx->ellipsis_depth++;

    // Finalize all vars accumulated at this depth
    pattern_emit(pctx->pattern, PAT_ELLIPSIS_LIST, pctx->ellipsis_depth);

    pctx->ellipsis_depth--;
}

// Compile a pattern node
static void compile_pattern_node(unsigned pattern, pattern_compile_ctx *pctx)
{
    // Null: must match empty
    if (!pattern) {
        pattern_emit(pctx->pattern, PAT_CHECK_NULL, 0);
        return;
    }

    // Underscore: wildcard - unless listed among the literals, where R7RS
    // has it match as a literal like any other (by binding, now that the
    // matcher checks literal bindings itself; see PAT_MATCH_ATOM_ID)
    if (syntax_is_underscore(pattern) &&
        !atom_list_contains_id(pctx->literals, CELL_ID(pattern))) {
        pattern_emit(pctx->pattern, PAT_BIND_UNDERSCORE, 0);
        return;
    }

    // Atom: literal or variable
    if (IS_ATOM(pattern)) {
        int64_t sym = CELL_ID(pattern);

        if (atom_list_contains_id(pctx->literals, sym)) {
            // Must match exact symbol
            pattern_emit(pctx->pattern, PAT_MATCH_ATOM_ID, (unsigned)sym);
        } else if (!identifier_valid(pattern)) {
            // Self-evaluating atom literal, such as #t or #f.
            pattern_emit(pctx->pattern, PAT_MATCH_ATOM_ID, (unsigned)sym);
        } else {
            // Pattern variable: bind it
            unsigned slot = pattern_add_var(pctx->pattern, pattern,
                                            pctx->ellipsis_depth > 0,
                                            pctx->ellipsis_depth);
            pattern_emit(pctx->pattern, PAT_BIND_VAR, slot);
        }
        return;
    }

    // Vector: check type and match elements
    if (IS_VECTOR(pattern)) {
        unsigned len = vector_len(pattern);
        unsigned *data = vector_data_ptr(pattern);

        // Check for ellipsis in vector
        unsigned ellipsis_pos = len;
        for (unsigned i = 0; i < len; i++) {
            if (syntax_is_ellipsis(data[i], pctx->ellipsis_id)) {
                ellipsis_pos = i;
                break;
            }
        }

        pattern_emit(pctx->pattern, PAT_CHECK_VECTOR, 0);

        if (ellipsis_pos < len) {
            // Vector has ellipsis at ellipsis_pos
            // Element before ellipsis is the repeated pattern
            if (ellipsis_pos == 0) {
                // No pattern before ellipsis - error
                pattern_emit(pctx->pattern, PAT_CHECK_NULL, 0);  // Force fail
                return;
            }

            unsigned elem_pattern = data[ellipsis_pos - 1];
            unsigned pre_count = ellipsis_pos - 1;
            unsigned post_count = len - ellipsis_pos - 1;
            if (pre_count > UINT16_MAX || post_count > UINT16_MAX) {
                pattern_emit(pctx->pattern, PAT_CHECK_NULL, 0);  // Force fail
                return;
            }

            // Check minimum length
            pattern_emit(pctx->pattern, PAT_CHECK_VECLEN_MIN,
                         pre_count + post_count);

            // Match pre-ellipsis elements (before the repeated pattern)
            for (unsigned i = 0; i < pre_count; i++) {
                pattern_emit(pctx->pattern, PAT_INPUT_VECREF, i);
                compile_pattern_node(data[i], pctx);
                pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);
            }

            // Setup ellipsis iteration
            pctx->ellipsis_depth++;

            // Encode pre_count and post_count in single operand
            unsigned init_operand = pre_count | (post_count << 16);
            pattern_emit(pctx->pattern, PAT_VEC_ELLIPSIS_INIT, init_operand);

            // Loop start
            unsigned loop_start = pattern_current_pos(pctx->pattern);

            // Check if done, jump to done_label
            pattern_emit(pctx->pattern, PAT_VEC_ELLIPSIS_NEXT, 0);  // Placeholder
            unsigned done_patch = pattern_current_pos(pctx->pattern) - 1;

            // Save and match element
            pattern_emit(pctx->pattern, PAT_ELLIPSIS_SAVE, 0);
            pattern_emit(pctx->pattern, PAT_INPUT_VEC_ITER, 0);
            compile_pattern_node(elem_pattern, pctx);
            pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);

            // Accumulate
            pattern_emit(pctx->pattern, PAT_ELLIPSIS_ACCUM, pctx->ellipsis_depth);

            // Jump back to loop start
            pattern_emit(pctx->pattern, PAT_JUMP, loop_start);

            // Done label
            unsigned done_label = pattern_current_pos(pctx->pattern);
            pattern_patch(pctx->pattern, done_patch, done_label);

            // Restore the enclosing vector iterator saved by INIT
            pattern_emit(pctx->pattern, PAT_VEC_ELLIPSIS_DONE, 0);

            // Emit depth-based ELLIPSIS_LIST for all vars at this depth
            pattern_emit(pctx->pattern, PAT_ELLIPSIS_LIST, pctx->ellipsis_depth);

            pctx->ellipsis_depth--;

            // Match post-ellipsis elements (from end of vector)
            for (unsigned i = 0; i < post_count; i++) {
                pattern_emit(pctx->pattern, PAT_INPUT_VECREF_END, post_count - 1 - i);
                compile_pattern_node(data[ellipsis_pos + 1 + i], pctx);
                pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);
            }
        } else {
            // No ellipsis - exact length match
            pattern_emit(pctx->pattern, PAT_CHECK_VECLEN, len);

            for (unsigned i = 0; i < len; i++) {
                pattern_emit(pctx->pattern, PAT_INPUT_VECREF, i);
                compile_pattern_node(data[i], pctx);
                pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);
            }
        }
        return;
    }

    // Pair: compile an ordinary list spine iteratively.  A fixed-arity macro
    // pattern may have many arguments while remaining structurally shallow;
    // recursive cdr compilation would otherwise overflow the C stack.
    if (IS_PAIR(pattern)) {
        unsigned cdr_depth = 0;
        for (;;) {
            if (!IS_PAIR(pattern)) {
                compile_pattern_node(pattern, pctx);
                break;
            }
            if (IS_PAIR(cdr(pattern)) &&
                syntax_is_ellipsis(cadr(pattern), pctx->ellipsis_id)) {
                compile_ellipsis(pattern, pctx);
                break;
            }

            pattern_emit(pctx->pattern, PAT_CHECK_PAIR, 0);
            pattern_emit(pctx->pattern, PAT_INPUT_CAR, 0);
            compile_pattern_node(car(pattern), pctx);
            pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);
            pattern_emit(pctx->pattern, PAT_INPUT_CDR, 0);
            cdr_depth++;
            pattern = cdr(pattern);
        }
        while (cdr_depth > 0) {
            pattern_emit(pctx->pattern, PAT_INPUT_POP, 0);
            cdr_depth--;
        }
        return;
    }

    // Other values (numbers, strings): match exactly
    unsigned const_idx = pattern_add_constant(pctx->pattern, pattern);
    pattern_emit(pctx->pattern, PAT_MATCH_LITERAL, const_idx);
}

compiled_pattern *compile_pattern(unsigned pattern, unsigned literals,
                                  int64_t ellipsis_id)
{
    pattern_compile_ctx pctx = {
        .pattern = compiled_pattern_new(),
        .literals = literals,
        .ellipsis_id = ellipsis_id,
        .ellipsis_depth = 0,
    };
    if (!pctx.pattern)
        return NULL;

    compile_pattern_node(pattern, &pctx);
    pattern_emit(pctx.pattern, PAT_SUCCESS, 0);

    return pctx.pattern;
}

// ============================================================================
// Pattern Execution (Phase 3)
// ============================================================================

static void free_match_arrays(pat_match_state *state)
{
    free(state->input_stack);
    free(state->bindings);
    free(state->bound);
    free(state->level_lists);
    free(state->level_tails);
    free(state->vec_stack);
    state->input_stack = NULL;
    state->bindings = NULL;
    state->bound = NULL;
    state->level_lists = NULL;
    state->level_tails = NULL;
    state->vec_stack = NULL;
    state->vec_sp = 0;
    state->vec_cap = 0;
}

// Save the current vector iterator before a nested INIT replaces it
static void push_vec_iter(pat_match_state *state)
{
    if (state->vec_sp == state->vec_cap) {
        unsigned new_cap = state->vec_cap ? state->vec_cap * 2 : 8;
        pat_vec_iter *grown = checked_realloc_array(
            state->vec_stack, new_cap, sizeof(pat_vec_iter));
        if (!grown)
            lisp_panic("pattern vector iterator stack: realloc failed");
        state->vec_stack = grown;
        state->vec_cap = new_cap;
    }
    pat_vec_iter *slot = &state->vec_stack[state->vec_sp++];
    slot->vec = state->vec_iter_vec;
    slot->idx = state->vec_iter_idx;
    slot->count = state->vec_iter_count;
    slot->pre = state->vec_iter_pre;
}

static void pop_vec_iter(pat_match_state *state)
{
    if (state->vec_sp == 0)
        return; // Unbalanced DONE: leave the iterator unchanged
    pat_vec_iter *slot = &state->vec_stack[--state->vec_sp];
    state->vec_iter_vec = slot->vec;
    state->vec_iter_idx = slot->idx;
    state->vec_iter_count = slot->count;
    state->vec_iter_pre = slot->pre;
}

static void free_choice_snapshot(pat_choice_point *cp)
{
    free(cp->bindings);
    free(cp->bound);
    free(cp->level_lists);
    free(cp->level_tails);
    free(cp->vec_stack);
    cp->bindings = NULL;
    cp->bound = NULL;
    cp->level_lists = NULL;
    cp->level_tails = NULL;
    cp->vec_stack = NULL;
    cp->vec_sp = 0;
}

// Initialize match state - returns false on allocation failure
static bool init_match_state(pat_match_state *state, compiled_pattern *pat,
                             unsigned input)
{
    memset(state, 0, sizeof(*state));

    state->input = input;
    state->pattern = pat;
    state->ip = 0;

    // Input stack
    state->input_cap = 32;
    state->input_stack =
        checked_malloc_array(state->input_cap, sizeof(unsigned));
    if (!state->input_stack)
        return false;
    state->input_sp = 0;

    // Bindings and per-depth ellipsis accumulators. One accumulator row
    // per nesting depth: sharing rows across depths corrupts bindings when
    // ellipses nest three or more deep.
    state->max_depth = 1;
    for (unsigned i = 0; i < pat->var_count; i++) {
        if (pat->var_slots[i].depth > state->max_depth)
            state->max_depth = pat->var_slots[i].depth;
    }
    if (pat->var_count > 0) {
        unsigned total = pat->var_count * state->max_depth;
        state->bindings =
            checked_calloc_array(pat->var_count, sizeof(unsigned));
        state->bound =
            checked_calloc_array(pat->var_count, sizeof(unsigned));
        state->level_lists = checked_calloc_array(total, sizeof(unsigned));
        state->level_tails = checked_calloc_array(total, sizeof(unsigned));
        if (!state->bindings || !state->bound || !state->level_lists ||
            !state->level_tails) {
            free_match_arrays(state);
            return false;
        }
    }

    // Choice points
    state->choice_cap = 16;
    state->choices =
        checked_malloc_array(state->choice_cap, sizeof(pat_choice_point));
    if (!state->choices) {
        free_match_arrays(state);
        return false;
    }
    state->choice_sp = 0;
    return true;
}

// Cleanup match state
static void cleanup_match_state(pat_match_state *state)
{
    for (unsigned i = 0; i < state->choice_sp; i++) {
        free_choice_snapshot(&state->choices[i]);
    }
    free_match_arrays(state);
    free(state->choices);
    state->choices = NULL;
}

// Push input onto stack
static void push_input(pat_match_state *state, unsigned input)
{
    if (state->input_sp >= state->input_cap) {
        unsigned new_cap = checked_grow_capacity(
            state->input_cap, sizeof(unsigned),
            "pattern input stack: capacity overflow");
        unsigned *new_stack =
            checked_realloc_array(state->input_stack, new_cap,
                                  sizeof(unsigned));
        if (!new_stack)
            lisp_panic("pattern input stack: realloc failed");
        state->input_stack = new_stack;
        state->input_cap = new_cap;
    }
    state->input_stack[state->input_sp++] = input;
}

// Pop input from stack
static bool pop_input(pat_match_state *state, unsigned *input_out)
{
    if (state->input_sp == 0)
        return false;
    *input_out = state->input_stack[--state->input_sp];
    return true;
}

static unsigned *copy_choice_array(unsigned *src, unsigned len)
{
    if (!src || len == 0)
        return NULL;
    unsigned *copy = checked_malloc_array(len, sizeof(unsigned));
    if (!copy)
        lisp_panic("pattern choice snapshot: allocation failed");
    memcpy(copy, src, len * sizeof(unsigned));
    return copy;
}

// Push choice point
static void push_choice(pat_match_state *state, unsigned retry_ip)
{
    if (state->choice_sp >= state->choice_cap) {
        unsigned new_cap = checked_grow_capacity(
            state->choice_cap, sizeof(pat_choice_point),
            "pattern choice stack: capacity overflow");
        pat_choice_point *new_choices = checked_realloc_array(
            state->choices, new_cap, sizeof(pat_choice_point));
        if (!new_choices)
            lisp_panic("pattern choice stack: realloc failed");
        state->choices = new_choices;
        state->choice_cap = new_cap;
    }
    pat_choice_point *cp = &state->choices[state->choice_sp++];
    cp->input = state->input;
    cp->ip = retry_ip;
    cp->input_sp = state->input_sp;
    cp->vec_iter_vec = state->vec_iter_vec;
    cp->vec_iter_idx = state->vec_iter_idx;
    cp->vec_iter_count = state->vec_iter_count;
    cp->vec_iter_pre = state->vec_iter_pre;

    unsigned n = state->pattern ? state->pattern->var_count : 0;
    cp->bindings = copy_choice_array(state->bindings, n);
    cp->bound = copy_choice_array(state->bound, n);
    cp->level_lists =
        copy_choice_array(state->level_lists, n * state->max_depth);
    cp->level_tails =
        copy_choice_array(state->level_tails, n * state->max_depth);
    cp->vec_sp = state->vec_sp;
    cp->vec_stack = NULL;
    if (state->vec_sp) {
        cp->vec_stack = checked_malloc_array(state->vec_sp,
                                             sizeof(pat_vec_iter));
        if (!cp->vec_stack)
            lisp_panic("pattern choice stack: snapshot alloc failed");
        memcpy(cp->vec_stack, state->vec_stack,
               state->vec_sp * sizeof(pat_vec_iter));
    }
}

// Backtrack to previous choice point
static bool backtrack(pat_match_state *state)
{
    if (state->choice_sp == 0) {
        return false;
    }

    pat_choice_point *cp = &state->choices[--state->choice_sp];
    state->input = cp->input;
    state->ip = cp->ip;
    state->input_sp = cp->input_sp;
    state->vec_iter_vec = cp->vec_iter_vec;
    state->vec_iter_idx = cp->vec_iter_idx;
    state->vec_iter_count = cp->vec_iter_count;
    state->vec_iter_pre = cp->vec_iter_pre;
    state->vec_sp = cp->vec_sp;
    if (cp->vec_sp)
        memcpy(state->vec_stack, cp->vec_stack,
               cp->vec_sp * sizeof(pat_vec_iter));

    unsigned n = state->pattern ? state->pattern->var_count : 0;
    if (n) {
        unsigned total = n * state->max_depth;
        memcpy(state->bindings, cp->bindings, n * sizeof(unsigned));
        memcpy(state->bound, cp->bound, n * sizeof(unsigned));
        memcpy(state->level_lists, cp->level_lists,
               total * sizeof(unsigned));
        memcpy(state->level_tails, cp->level_tails,
               total * sizeof(unsigned));
        // ELLIPSIS_ACCUM appends by mutating the shared tail cells in
        // place, so restoring the head/tail pointers alone would leave
        // elements accumulated after this snapshot spliced into the lists.
        // Sever the restored tails to drop them.
        for (unsigned i = 0; i < total; i++) {
            if (IS_PAIR(state->level_tails[i]))
                cell_set_cdr(state->level_tails[i], 0);
        }
    }
    free_choice_snapshot(cp);

    return true;
}

// Build bindings alist from match state
static unsigned build_bindings_alist(pat_match_state *state)
{
    unsigned result = 0;
    gc_protect(&result);

    for (unsigned i = 0; i < state->pattern->var_count; i++) {
        unsigned atom = state->pattern->var_slots[i].atom;
        unsigned value;

        if (state->pattern->var_slots[i].is_ellipsis) {
            value = state->level_lists[i]; // Row 0 = depth 1 (final result)
        } else {
            value = state->bindings[i];
        }

        gc_protect(&atom);
        gc_protect(&value);
        unsigned binding = alloc_cons(atom, value);
        gc_protect(&binding);
        result = alloc_cons(binding, result);
        gc_unprotect(3);
    }

    gc_unprotect(1);
    return result;
}

// Does input match the literal identifier literal? It must also mean the
// same thing at the use site as in the macro's definition environment - an
// else the user bound locally is not the literal else. A core alias means
// its keyword's core form wherever it is, so where one side is the alias
// of the other they match when both mean the core keyword: a template's
// else, renamed past a use site that binds else, is still case's else, and
// the stdlib's literals are aliases (macros_freeze_core_keywords).
static bool literal_matches(const pat_match_state *state, unsigned input,
                            int64_t literal)
{
    if (!IS_ATOM(input))
        return false;
    int64_t id = CELL_ID(input);
    if (id == literal)
        return !state->check_literal_bindings || !IS_SYMBOL(input) ||
               macros_same_binding(id, state->literal_closure_env,
                                   state->literal_use_env);
    if (state->check_literal_bindings && IS_SYMBOL(input) &&
        macros_same_bound_identifiers(literal, state->literal_closure_env,
                                     id, state->literal_use_env))
        return true;
    if (kw_canon(id) != kw_canon(literal) ||
        !(atom_is_core_alias(id) || atom_is_core_alias(literal)))
        return false;
    if (!state->check_literal_bindings)
        return true;
    // A frozen stdlib literal (an alias) against the plain keyword at the use
    // site: compare bindings as for any literal, so a top-level
    // (define else #f) still lets stdlib case match its else clause, as in
    // MIT, while (let ((else #f)) ...) does not.
    if (atom_is_core_alias(literal) && !atom_is_core_alias(id))
        return macros_same_binding(id, state->literal_closure_env,
                                   state->literal_use_env);
    return macros_binding_is_core(literal, state->literal_closure_env) &&
           macros_binding_is_core(id, state->literal_use_env);
}

static unsigned execute_pattern_impl(compiled_pattern *pat, unsigned input,
                                     bool check_literal_bindings,
                                     unsigned closure_env, unsigned use_env)
{
    if (!pattern_bytecode_is_well_formed(pat)) {
        show_error("pattern match: invalid compiled pattern");
        return TOK_ERROR;
    }

    pat_match_state state;
    if (!init_match_state(&state, pat, input)) {
        show_error("pattern match: out of memory");
        return TOK_ERROR;
    }
    state.check_literal_bindings = check_literal_bindings;
    state.literal_closure_env = closure_env;
    state.literal_use_env = use_env;

    // Protect input and state bindings from GC
    gc_protect(&input);
    gc_protect(&state.input);
    pat_match_state *prev_active_match_state = active_match_state;
    active_match_state = &state;

    bool matched = false;
    bool failed = false;

    while (!matched && !failed && state.ip < pat->code_len) {
        pat_instruction *instr = &pat->code[state.ip++];

        switch (instr->opcode) {
        case PAT_INPUT_CAR:
            if (!IS_PAIR(state.input)) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            push_input(&state, state.input);
            state.input = car(state.input);
            break;

        case PAT_INPUT_CDR:
            if (!IS_PAIR(state.input)) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            push_input(&state, state.input);
            state.input = cdr(state.input);
            break;

        case PAT_INPUT_POP:
            if (!pop_input(&state, &state.input)) {
                show_error("pattern match: invalid input stack state");
                failed = true;
            }
            break;

        case PAT_INPUT_ADVANCE:
            // Advance to cdr without pushing (for ellipsis consumption)
            if (!IS_PAIR(state.input)) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            state.input = cdr(state.input);
            break;

        case PAT_INPUT_VECREF:
        {
            vector_data *vd = pattern_vector_data(state.input);
            if (!vd || instr->operand >= vd->len) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            push_input(&state, state.input);
            state.input = vd->data[instr->operand];
            break;
        }

        case PAT_CHECK_PAIR:
            if (!IS_PAIR(state.input)) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;

        case PAT_CHECK_NULL:
            if (state.input != 0) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;

        case PAT_CHECK_ATOM:
            if (!IS_ATOM(state.input)) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;

        case PAT_CHECK_VECTOR:
            if (!pattern_vector_data(state.input)) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;

        case PAT_CHECK_VECLEN:
        {
            vector_data *vd = pattern_vector_data(state.input);
            if (!vd || vd->len != instr->operand) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;
        }

        case PAT_MATCH_ATOM_ID:
            // An identifier here is a literal (other identifiers are pattern
            // variables); it must also mean the same thing at the use site as
            // in the macro's definition environment - an else the user bound
            // locally is not the literal else. Checking it here rather than
            // after the match keeps backtracking consistent: a split of an
            // ellipsis the binding check rejects is never the one chosen.
            if (!literal_matches(&state, state.input,
                                 (int64_t)instr->operand)) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;

        case PAT_MATCH_LITERAL: {
            unsigned expected = pat->constants[instr->operand];
            if (!deep_equal(state.input, expected)) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;
        }

        case PAT_BIND_VAR:
            state.bindings[instr->operand] = state.input;
            state.bound[instr->operand] = 1;
            break;

        case PAT_BIND_UNDERSCORE:
            // Accept anything, don't bind
            break;

        case PAT_CHOICE_POINT:
            push_choice(&state, instr->operand);
            break;

        case PAT_COMMIT:
            if (state.choice_sp > 0) {
                free_choice_snapshot(&state.choices[state.choice_sp - 1]);
                state.choice_sp--;
            }
            break;

        case PAT_ELLIPSIS_SAVE:
            // No-op: we use current bindings directly in ELLIPSIS_ACCUM
            break;

        case PAT_ELLIPSIS_ACCUM: {
            // Append current bindings to ellipsis lists at the given depth.
            // Accumulate vars with depth >= operand so nested ellipsis
            // variables (e.g., step in ((var init step ...) ...)) are
            // captured by the outer ellipsis too.
            unsigned depth = instr->operand;
            // Select the accumulator row for this depth. A depth beyond
            // max_depth means no variable can be bound at it (an ellipsis
            // whose element pattern has no deep vars); nothing to do.
            if (depth < 1 || depth > state.max_depth)
                break;
            unsigned *lists =
                &state.level_lists[(depth - 1) * pat->var_count];
            unsigned *tails =
                &state.level_tails[(depth - 1) * pat->var_count];
            for (unsigned i = 0; i < pat->var_count; i++) {
                // The bound flag (not a nonzero binding) decides whether this
                // iteration produced a value: a variable matching the empty
                // list binds 0 and must still be accumulated
                if (pat->var_slots[i].is_ellipsis &&
                    pat->var_slots[i].depth >= depth && state.bound[i]) {
                    unsigned val = state.bindings[i];
                    gc_protect(&val);
                    unsigned new_cell = alloc_cons(val, 0);
                    gc_unprotect(1);

                    if (tails[i]) {
                        cell_set_cdr(tails[i], new_cell);
                    } else {
                        lists[i] = new_cell;
                    }
                    tails[i] = new_cell;
                    // Consume the binding: the next iteration must set it
                    // again before it is accumulated
                    state.bound[i] = 0;
                }
            }
            break;
        }

        case PAT_ELLIPSIS_LIST: {
            // Finalize ellipsis accumulation at given depth.
            // operand = depth level being finalized.
            unsigned depth = instr->operand;
            if (depth >= 2) {
                // Inner ellipsis: finalize this depth's row into bindings so
                // the enclosing ACCUM can pick the groups up. An empty group
                // binds () with the bound flag set, so no sentinel value is
                // needed.
                if (depth > state.max_depth)
                    break; // No variable can be bound this deep
                unsigned *lists =
                    &state.level_lists[(depth - 1) * pat->var_count];
                unsigned *tails =
                    &state.level_tails[(depth - 1) * pat->var_count];
                for (unsigned i = 0; i < pat->var_count; i++) {
                    if (pat->var_slots[i].is_ellipsis &&
                        pat->var_slots[i].depth >= depth) {
                        state.bindings[i] = lists[i];
                        state.bound[i] = 1;
                        lists[i] = 0;
                        tails[i] = 0;
                    }
                }
            } else {
                // Outermost ellipsis: clear bindings for all ellipsis vars
                // (row 0 already has the final result for
                //  build_bindings_alist to read)
                for (unsigned i = 0; i < pat->var_count; i++) {
                    if (pat->var_slots[i].is_ellipsis &&
                        pat->var_slots[i].depth >= 1) {
                        state.bindings[i] = 0;
                        state.bound[i] = 0;
                    }
                }
            }
            break;
        }

        case PAT_JUMP:
            state.ip = instr->operand;
            break;

        case PAT_SUCCESS:
            matched = true;
            break;

        case PAT_CHECK_TAIL_PAIRS: {
            // Count at most operand + 1 pairs: enough to tell
            unsigned pairs = 0;
            for (unsigned t = state.input; IS_PAIR(t) && pairs <= instr->operand;
                 t = cdr(t))
                pairs++;
            if (pairs != instr->operand) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;
        }

        case PAT_CHECK_VECLEN_MIN:
        {
            vector_data *vd = pattern_vector_data(state.input);
            if (!vd || vd->len < instr->operand) {
                if (!backtrack(&state))
                    failed = true;
            }
            break;
        }

        case PAT_VEC_ELLIPSIS_INIT: {
            // Setup vector ellipsis iteration
            // operand = pre_count | (post_count << 16)
            vector_data *vd = pattern_vector_data(state.input);
            if (!vd) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            unsigned pre_count = instr->operand & 0xFFFF;
            unsigned post_count = instr->operand >> 16;
            unsigned len = vd->len;
            // Validate bounds to prevent underflow
            if (pre_count + post_count > len) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            // Save the enclosing iterator: an inner vector ellipsis would
            // otherwise clobber the outer iteration and silently drop
            // elements
            push_vec_iter(&state);
            state.vec_iter_vec = state.input;
            state.vec_iter_pre = pre_count;
            state.vec_iter_count = len - pre_count - post_count;
            state.vec_iter_idx = 0;
            break;
        }

        case PAT_VEC_ELLIPSIS_NEXT:
            // Check if iteration is done
            if (state.vec_iter_idx >= state.vec_iter_count) {
                state.ip = instr->operand;  // Jump to done label
            } else {
                state.vec_iter_idx++;
            }
            break;

        case PAT_VEC_ELLIPSIS_DONE:
            pop_vec_iter(&state);
            break;

        case PAT_INPUT_VEC_ITER: {
            // Access current ellipsis iteration element
            // idx is incremented before access, so ranges from 1 to vec_iter_count
            vector_data *vd = pattern_vector_data(state.vec_iter_vec);
            if (!vd || state.vec_iter_idx == 0) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            unsigned idx = state.vec_iter_pre + state.vec_iter_idx - 1;
            if (idx >= vd->len) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            push_input(&state, state.input);
            state.input = vd->data[idx];
            break;
        }

        case PAT_INPUT_VECREF_END: {
            // Access element from end of vector (operand = offset from end)
            vector_data *vd = pattern_vector_data(state.input);
            if (!vd) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            unsigned len = vd->len;
            if (instr->operand >= len) {
                if (!backtrack(&state))
                    failed = true;
                break;
            }
            push_input(&state, state.input);
            state.input = vd->data[len - 1 - instr->operand];
            break;
        }

        default:
            failed = true;
            break;
        }
    }

    gc_unprotect(2);

    if (matched) {
        unsigned result = build_bindings_alist(&state);
        active_match_state = prev_active_match_state;
        cleanup_match_state(&state);
        return result;
    }

    active_match_state = prev_active_match_state;
    cleanup_match_state(&state);
    return TOK_ERROR;
}

unsigned execute_pattern(compiled_pattern *pat, unsigned input)
{
    return execute_pattern_impl(pat, input, false, 0, 0);
}

unsigned execute_pattern_in_envs(compiled_pattern *pat, unsigned input,
                                 unsigned closure_env, unsigned use_env)
{
    return execute_pattern_impl(pat, input, true, closure_env, use_env);
}
