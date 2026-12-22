/**
 * @file compiled_pattern.h
 * @brief Compiled pattern matching for syntax-rules macros
 *
 * This file defines the bytecode instruction set and data structures for
 * compiled pattern matching. Patterns are compiled at macro definition time
 * and executed during macro expansion, replacing recursive tree-walking.
 *
 * ## Design Overview
 * - Patterns compile to linear bytecode with explicit backtracking
 * - Choice points enable greedy ellipsis matching with backtracking
 * - Bindings stored in dense array indexed by variable slot
 * - Integrates with existing GC via registry (like code_object)
 */

#ifndef COMPILED_PATTERN_H
#define COMPILED_PATTERN_H

#include "types.h"
#include <stdbool.h>

// ============================================================================
// Pattern Bytecode Opcodes
// ============================================================================

/**
 * Pattern matching instruction opcodes.
 *
 * Instructions are 2 words: opcode + operand (operand may be unused).
 * The matcher uses an input stack for navigation and a choice stack for
 * backtracking.
 */
enum pat_opcode {
    // Navigation - manipulate current input position
    PAT_INPUT_CAR,       // Push input, set input = car(input)
    PAT_INPUT_CDR,       // Push input, set input = cdr(input)
    PAT_INPUT_POP,       // Pop and restore previous input
    PAT_INPUT_ADVANCE,   // Set input = cdr(input) without push (for ellipsis)
    PAT_INPUT_VECREF,    // Push input, set input = vector_data_ptr(input)[operand]

    // Type checks - fail (backtrack) if check fails
    PAT_CHECK_PAIR,      // Fail if !IS_PAIR(input)
    PAT_CHECK_NULL,      // Fail if input != 0
    PAT_CHECK_ATOM,      // Fail if !IS_ATOM(input)
    PAT_CHECK_VECTOR,    // Fail if !IS_VECTOR(input)
    PAT_CHECK_VECLEN,    // Fail if vector_len(input) != operand
    PAT_CHECK_VECLEN_MIN,// Fail if vector_len(input) < operand

    // Vector ellipsis iteration
    PAT_VEC_ELLIPSIS_INIT,  // Setup iteration: pre | (post << 16); saves the
                            // enclosing iterator so vector ellipses can nest
    PAT_VEC_ELLIPSIS_NEXT,  // If done, jump to operand; else advance
    PAT_VEC_ELLIPSIS_DONE,  // Restore the enclosing iterator saved by INIT
    PAT_INPUT_VEC_ITER,     // Push input, set input = vec[iter.pre + iter.idx - 1]
    PAT_INPUT_VECREF_END,   // Push input, set input = vec[len - 1 - operand]

    // Matching - compare input against expected value
    PAT_MATCH_ATOM_ID,   // Fail if !IS_ATOM(input) || CELL_ID(input) != operand
    PAT_MATCH_LITERAL,   // Fail if input != constants[operand]

    // Variable binding
    PAT_BIND_VAR,        // bindings[operand] = input
    PAT_BIND_UNDERSCORE, // Accept any input, no binding (wildcard)

    // Ellipsis - choice points and accumulation
    PAT_CHOICE_POINT,    // Push (input, operand) onto choice stack
    PAT_COMMIT,          // Pop choice point without backtracking (success path)
    PAT_ELLIPSIS_ACCUM,  // Append the bindings to the lists of depth operand
    PAT_ELLIPSIS_LIST,   // Finalize the lists accumulated at depth operand

    // Control flow
    PAT_JUMP,            // ip = operand
    PAT_SUCCESS,         // Pattern matched successfully

    // Fail unless input is a chain of exactly operand pairs (ending in any
    // non-pair). Starts the rest path of a list ellipsis.
    PAT_CHECK_TAIL_PAIRS,
    PAT_OPCODE_COUNT,
};

// ============================================================================
// Compiled Pattern Structure
// ============================================================================

/**
 * Instruction format: opcode + operand
 * Some opcodes ignore the operand.
 */
typedef struct {
    unsigned opcode;
    unsigned operand;
} pat_instruction;

/**
 * Variable slot metadata.
 * Tracks which pattern variables exist and their ellipsis status.
 */
typedef struct {
    unsigned atom;       // Variable atom (cell index for symbol)
    bool is_ellipsis;    // True if this variable is under ellipsis
    unsigned depth;      // Ellipsis nesting depth (0 = not under ellipsis)
} pat_var_slot;

/**
 * Compiled pattern object.
 * Created at macro definition time, executed during expansion.
 */
typedef struct compiled_pattern {
    // Bytecode
    pat_instruction *code;
    unsigned code_len;
    unsigned code_cap;
    bool code_checked; // found well formed as it is now

    // Constant pool - literals to match (cell indices, updated by GC)
    unsigned *constants;
    unsigned const_len;
    unsigned const_cap;

    // Variable slots
    pat_var_slot *var_slots;
    unsigned var_count;
    unsigned var_cap;

    // What macros.c remembers about the rule's template (template_free_ids):
    // its free identifiers, updated by GC, and the special forms, as bits,
    // that must be unbound at the definition for them to be so.
    bool free_ids_known;
    unsigned free_ids;
    uint32_t free_ids_forms;
    // hygienize_template found no binding in the template to rename.
    bool template_binds_nothing;

    // GC registry (linked list of all patterns)
    struct compiled_pattern *gc_next;
    bool gc_marked;
} compiled_pattern;

// ============================================================================
// Compiled Pattern API
// ============================================================================

// Allocation and cleanup
compiled_pattern *compiled_pattern_new(void);
void compiled_pattern_free(compiled_pattern *pat);
bool compiled_pattern_is_registered(const compiled_pattern *needle);
bool is_compiled_pattern_object(unsigned value);

// Bytecode emission
void pattern_emit(compiled_pattern *pat, unsigned opcode, unsigned operand);
unsigned pattern_current_pos(compiled_pattern *pat);
void pattern_patch(compiled_pattern *pat, unsigned pos, unsigned value);

// Constant pool
unsigned pattern_add_constant(compiled_pattern *pat, unsigned value);

// Variable slots
unsigned pattern_add_var(compiled_pattern *pat, unsigned atom, bool is_ellipsis,
                         unsigned depth);

// Pattern compilation
compiled_pattern *compile_pattern(unsigned pattern, unsigned literals,
                                  int64_t ellipsis_id);

// Pattern execution. execute_pattern matches literal identifiers by name
// only; execute_pattern_in_envs also requires each literal to denote the same
// binding in closure_env (where the macro was defined) as the input
// identifier does in use_env, as syntax-rules does.
unsigned execute_pattern(compiled_pattern *pat, unsigned input);
unsigned execute_pattern_in_envs(compiled_pattern *pat, unsigned input,
                                 unsigned closure_env, unsigned use_env);

// GC integration
void pattern_register(compiled_pattern *pat);
void gc_update_all_patterns(void);
void minor_gc_update_all_patterns(void);
void gc_update_active_pattern_state(void);
void minor_gc_update_active_pattern_state(void);
void gc_sweep_patterns(void);
void gc_sweep_patterns_if_due(void);
void gc_mark_pattern(compiled_pattern *pat);

// Debug
void pattern_disassemble(compiled_pattern *pat);

// Mnemonic for a pattern opcode, or "???" if out of range or unnamed.
// Exposed so tests can assert every opcode in the enum has a name.
const char *pattern_opcode_name(unsigned op);

// Global registry
extern compiled_pattern *compiled_pattern_registry;

#endif // COMPILED_PATTERN_H
