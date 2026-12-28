/**
 * @file bytecode.h
 * @brief Bytecode definitions for the compiled Scheme VM
 *
 * This file defines the bytecode instruction set and associated data structures
 * for a stack-based virtual machine. The compiler translates S-expressions into
 * bytecode, which the VM then executes.
 *
 * ## Design Overview
 * - Stack-based execution model
 * - Separate compilation phase produces code_object structures
 * - Closures capture their defining environment
 * - First-class continuations via stack copying
 * - Tail calls optimized via dedicated TAILCALL instruction
 *
 * ## Memory Model
 * Bytecode instructions use cell indices (unsigned) for all Scheme values,
 * integrating with the existing GC infrastructure.
 */

#ifndef BYTECODE_H
#define BYTECODE_H

#include "types.h"

// ============================================================================
// Bytecode Opcodes
// ============================================================================

/**
 * VM instruction opcodes.
 *
 * Instructions are variable-length: opcode byte followed by operands.
 * Operands are unsigned integers (cell indices or counts).
 */
enum opcode {
    // Stack manipulation
    OP_CONST, // Push constant: CONST idx -> push constants[idx]
    OP_POP,   // Discard top of stack
    OP_DUP,   // Duplicate top of stack
    OP_SWAP,  // Swap top two stack elements

    // Variables
    OP_LOOKUP, // Variable lookup: LOOKUP sym_id cache cache -> push
               // lookup(sym_id, env); the cache words are vm.c's (ic_lookup)
    OP_DEFINE, // Define variable: DEFINE sym_id -> pop val, defvar(sym_id, val)
    OP_SET,    // Set variable: SET sym_id cache cache -> pop val,
               // setvar(sym_id, val), push the old value (vm.c, ic_set)
    OP_DEFINE_ALIAS, // Define alias: DEFINE_ALIAS alias_id target_id
                     // (target resolved in the runtime env at execution)
    OP_DEFINE_ALIAS_REF, // Define alias to a binding resolved at compile
                         // time: DEFINE_ALIAS_REF alias_id const_idx where
                         // constants[const_idx] is a BT_BINDING_REF. Used
                         // for hygiene gensyms so a macro's reference to a
                         // definition-site global cannot be captured by a
                         // use-site local of the same name.

    // Closures and functions
    OP_CLOSURE,  // Create closure: CLOSURE code_idx -> push closure(code[idx],
                 // env)
    OP_CALL,     // Call function: CALL argc -> pop fn, pop argc args, apply
    OP_TAILCALL, // Tail call: TAILCALL argc -> like CALL but reuse frame
    OP_RETURN,   // Return from function: RETURN -> pop val, restore frame

    // Control flow
    OP_JUMP,      // Unconditional jump: JUMP offset -> ip = offset
    OP_JUMPIF,    // Jump if true: JUMPIF offset -> pop, if truthy: ip = offset
    OP_JUMPIFNOT, // Jump if false: JUMPIFNOT offset -> pop, if falsy: ip =
                  // offset

    // Primitives (inline for common operations)
    OP_PRIM, // Call primitive: PRIM prim_id argc -> apply primitive

    // Special operations
    OP_PUSHCONT, // Capture continuation: push reified continuation
    OP_CALLCC,   // call/cc: CALLCC -> pop proc, call with captured continuation

    // Environment
    OP_PUSHENV, // Push new empty frame onto environment
    OP_BINDENV, // Push a frame that is complete: BINDENV names n -> pop n
                // values, bind them to the names, a constant list
    OP_INIT,    // Give a variable of the innermost frame its first value:
                // INIT sym_id -> pop val
    OP_POPENV,  // Pop frame from environment (for let scope exit)

    // Multiple values
    OP_CALLWITHVALUES, // Reserved (unused): call-with-values uses OP_PRIM
    OP_CWV_FINISH, // call-with-values finisher: stack is [consumer, result];
                   // unpack result (multival or single) and apply consumer.
                   // Lives in a pinned singleton code object that producer
                   // frames return into, so the producer runs in the same
                   // VM and continuations captured inside it can restore
                   // the whole computation.

    // Macros (compile-time only, but needed for dynamic define-syntax)
    OP_DEFSYNTAX, // Define syntax: DEFSYNTAX sym_id -> pop transformer

    // Halt
    OP_HALT, // Stop execution: HALT -> vm returns top of stack

    // Specialized opcodes for common operations (fast paths)
    OP_CAR,   // Inline car: pop pair, push car
    OP_CDR,   // Inline cdr: pop pair, push cdr
    OP_CONS,  // Inline cons: pop cdr, pop car, push cons(car, cdr)
    OP_NULLP, // Inline null?: pop val, push (val == nil)
    OP_PAIRP, // Inline pair?: pop val, push (type == BT_CONS)
    OP_ADD1,  // Increment: pop n, push n+1
    OP_SUB1,  // Decrement: pop n, push n-1
    OP_ZEROP, // Zero check: pop n, push (n == 0)
    OP_NOT,   // Boolean not: pop val, push (val == #f)
    OP_EQ,    // Pointer equality: pop b, pop a, push (a eq? b)

    // Specialized arithmetic opcodes (2 operands)
    OP_ADD, // Add: pop b, pop a, push a+b
    OP_SUB, // Subtract: pop b, pop a, push a-b
    OP_MUL, // Multiply: pop b, pop a, push a*b
    OP_DIV, // Divide: pop b, pop a, push a/b
    OP_MOD, // Modulo: pop b, pop a, push a%b

    // Specialized comparison opcodes (2 operands)
    OP_LT,    // Less than: pop b, pop a, push a<b
    OP_GT,    // Greater than: pop b, pop a, push a>b
    OP_LE,    // Less or equal: pop b, pop a, push a<=b
    OP_GE,    // Greater or equal: pop b, pop a, push a>=b
    OP_NUMEQ, // Numeric equal: pop b, pop a, push a=b

    // More list operations
    OP_CADR,   // Inline cadr: pop pair, push cadr
    OP_CDDR,   // Inline cddr: pop pair, push cddr
    OP_SETCAR, // Set car: pop val, pop pair, set-car!
    OP_SETCDR, // Set cdr: pop val, pop pair, set-cdr!
    OP_LIST1,  // Make 1-element list: pop a, push (a)
    OP_LIST2,  // Make 2-element list: pop b, pop a, push (a b)
    OP_LIST3,  // Make 3-element list: pop c, pop b, pop a, push (a b c)
    OP_LISTN,  // Build a proper list from the next operand's count of values

    // Fused compare-and-jump opcodes (common loop patterns)
    OP_JUMPIFNULL,    // Jump if top is null: pop, if null jump to offset
    OP_JUMPIFNOTNULL, // Jump if top is not null: pop, if not null jump
    OP_JUMPIFZERO,    // Jump if top is zero: pop, if zero jump
    OP_JUMPIFNOTZERO, // Jump if top is not zero: pop, if not zero jump

    // Letrec support for proper continuation behavior
    OP_LETREC_MARK, // Mark letrec frame: LETREC_MARK n -> push env frame with
                    // n bindings onto the active initialization stack
    OP_LETREC_DONE, // End letrec init: pop the active letrec mark

    // Additional list accessors
    OP_CAAR,  // Inline caar: pop pair, push caar
    OP_CDAR,  // Inline cdar: pop pair, push cdar

    // Type predicates
    OP_SYMBOLP,  // Symbol predicate: pop val, push (symbol? val)
    OP_NUMBERP,  // Number predicate: pop val, push (number? val)
    OP_STRINGP,  // String predicate: pop val, push (string? val)
    OP_VECTORP,  // Vector predicate: pop val, push (vector? val)
    OP_BOOLEANP, // Boolean predicate: pop val, push (boolean? val)
    OP_LISTP,    // List predicate: pop val, push (list? val)
    OP_INTEGERP, // Integer predicate: pop val, push (integer? val)

    // List operations
    OP_LENGTH,  // List length: pop list, push (length list)
    OP_APPEND,  // Append lists: pop b, pop a, push (append a b)
    OP_REVERSE, // Reverse list: pop list, push (reverse list)

    // Vector operations
    OP_VECTORREF, // Vector ref: pop idx, pop vec, push (vector-ref vec idx)
    OP_VECTORSET, // Vector set: pop val, pop idx, pop vec, vector-set!
    OP_VECTORLEN, // Vector length: pop vec, push (vector-length vec)

    // Record operations: the record predicates and accessors that
    // define-record-type generates, inlined (see prim_record.c)
    OP_RECORDOF,  // pop rtd, pop obj, push (%record-of? obj rtd)
    OP_RECORDREF, // pop who, idx, rtd, rec; push (%record-ref rec rtd idx who)

    // Numeric operations
    OP_ABS,     // Absolute value: pop n, push (abs n)

    // Fused opcodes for reduced dispatch
    OP_SET_VOID,          // SET without the push: SET_VOID sym_id cache cache
    OP_NUMEQ_JUMPIFNOT,  // pop b,a, jump if a!=b
    OP_LT_JUMPIFNOT,     // pop b,a, jump if !(a<b)
    OP_GT_JUMPIFNOT,     // pop b,a, jump if !(a>b)
    OP_LE_JUMPIFNOT,     // pop b,a, jump if !(a<=b)
    OP_GE_JUMPIFNOT,     // pop b,a, jump if !(a>=b)

    // Return from function with stack locals (cleans up N local slots)
    OP_RETURN_LOCALS, // RETURN_LOCALS n: pop val, remove n locals, push val

    // Stack locals — direct access to function parameters on the stack
    OP_LOCAL_GET,    // Push stack[bp + operand]: LOCAL_GET n
    OP_LOCAL_SET,    // stack[bp + operand] = pop, push assigned value
    OP_LOCAL_SET_VOID, // stack[bp + operand] = pop: LOCAL_SET_VOID n
    // Fast register-like access to first 4 locals (single-word opcodes)
    OP_LOCAL_GET0,   // Push stack[bp + 0]
    OP_LOCAL_GET1,   // Push stack[bp + 1]
    OP_LOCAL_GET2,   // Push stack[bp + 2]
    OP_LOCAL_GET3,   // Push stack[bp + 3]
    // RESERVE_LOCALS n: push n empty slots for let-bound stack locals. Sits
    // at a stack-local body's loop entry point, after the parameters and any
    // TRMC accumulator, so each iteration starts from cleared slots.
    OP_RESERVE_LOCALS,

    // Tail recursion modulo a constructor. A function whose recursive call
    // sits inside one - (cons E (self ...)), (append E (self ...)) - needs a
    // frame per level to hold the pending operation. Both modes below turn it
    // into a loop; TRMC_INIT reserves the accumulator and RETURN_LOCALS
    // finishes it, under code->trmc_mode.
    //
    // HOLE mode builds the result forwards in one pass, mutating the last
    // cell's cdr, which is what map in stdlib.scm does by hand. It is the
    // cheaper mode and the restricted one: the half-built structure must stay
    // unobservable, so the body has to be capture-free.
    //
    // FOLD mode stacks the pending operands functionally and replays them at
    // the return. Entries retain operands, operator symbols and environments; in
    // exchange it is unrestricted: prepending never mutates, so a re-entered
    // continuation just rebuilds from its own accumulator value, and for a
    // pure operator nothing about the evaluation order changes at all.
    OP_TRMC_INIT,   // reserve the accumulator (2 slots for HOLE, 1 for FOLD)
    OP_TRMC_APPEND, // HOLE: pop v; cell = (v . ()); link it in; tail = cell
    OP_TRMC_SPLICE, // HOLE: pop list; copy its spine onto the accumulator
    OP_TRMC_PUSH,   // FOLD: symbol constant index; save operand and lexical env
    // A tail call from inside a TRMC body. Tail calls for real while the
    // accumulator is still empty, since the return would then pass the value
    // through untouched; keeps the frame once something is pending, which is
    // exactly when the untransformed program was not tail-calling either.
    OP_TAILCALL_TRMC, // TAILCALL_TRMC argc

    // Guarded loop call: RECURSE target argc depth. Pop the actual callee;
    // reuse locals and jump only when its code and captured environment match
    // this activation. Otherwise perform a normal (TRMC-aware) tail call.
    OP_RECURSE,

    // target, symbol, expected primitive, argc, tail, two lookup-cache words.
    // Arguments remain intact until the binding is checked.
    OP_GUARD_PRIMITIVE,

    // Marker for exception-handler return frames (never emitted by the
    // compiler; see vm_signal_error). Firing it signals the R7RS
    // "handler returned from a non-continuable exception" error.
    OP_ERROR_RETURN,

    // load driver (never emitted by the compiler; lives in a pinned code
    // object, see vm_handle_load). Stack: [.. remaining-forms last-value].
    // Compiles the next form and runs it in this VM with a frame returning
    // here, or returns last-value to load's caller when no forms remain.
    OP_LOAD_STEP,

    OP_COUNT // Number of opcodes (must be last)
};

// TRMC accumulator strategies; see the OP_TRMC_* opcodes for the trade-off.
#define TRMC_MODE_NONE 0
#define TRMC_MODE_HOLE 1 // one pass, mutates an open cdr, capture-free bodies
#define TRMC_MODE_FOLD 2 // two passes, purely functional, any body

// ============================================================================
// Code Object
// ============================================================================

/**
 * Compiled code object.
 *
 * Contains bytecode instructions and a constant pool. Code objects are
 * immutable after compilation. Multiple closures can share the same
 * code object (with different captured environments).
 */
typedef struct code_object {
    unsigned *code;    // Bytecode instruction array
    unsigned code_len; // Number of words (opcodes and operands)
    unsigned code_cap; // Allocated capacity

    unsigned *constants; // Constant pool (cell indices)
    unsigned const_len;  // Number of constants
    unsigned const_cap;  // Allocated capacity
    unsigned *const_slots; // Temporary index of constant pool offsets
    unsigned const_slot_cap;
    bool const_slots_stale; // Collection changed the indexed cell values

    struct code_object **children; // Nested code objects (for lambdas)
    unsigned children_len;
    unsigned children_cap;

    unsigned params;   // Parameter list (cell index to list of symbols)
    unsigned arity;    // Number of required parameters
    // The translation the fast loop runs (vm_internal.h), or NULL if there is
    // none, and the stack slots it needs. While there is one: the argument
    // count to call it with, if it is always the same, otherwise
    // CODE_NO_FAST_CALL; and whether it can be called with arity arguments or
    // more, the rest of them becoming a list.
    unsigned *fast;
    unsigned max_stack;
    unsigned fast_argc;
    bool fast_rest;
    // Whether it runs in the environment of its closure all through (known
    // once there is a translation), and how many closures of it have been
    // made, two standing for more: while there is one, that environment is
    // always the same.
    bool fixed_env;
    unsigned char closures;
    bool has_rest;     // True if has rest parameter
    unsigned optional_max_plus_one; // 0 if unbounded or no optional formals
    bool use_locals;   // True if params are stack locals (not in env)
    // Prefix of the activation occupied by ordinary compiler-assigned slots
    // (parameters and let bindings). Zero if it cannot be pruned at GC.
    unsigned char local_count;

    // Tail recursion modulo a constructor. Read by RETURN_LOCALS, which has
    // to finish the accumulator - a flag on the existing return rather than
    // a separate return opcode, so no other site that ends a tail position
    // has to know this exists.
    unsigned char trmc_mode; // TRMC_MODE_*, 0 when the body has no accumulator
    unsigned trmc_slot;      // First accumulator slot (HOLE also uses +1)

    // Source info for backtraces and procedure printing, recorded at compile
    // time. The rest of it is out of line (see code_source): code_object is
    // two cache lines, and growing it slowed every call measurably.
    struct code_source *source; // NULL when nothing is known
    unsigned source_line;       // Line of its lambda/define, 0 if unknown

    // GC integration: linked list of all code objects
    struct code_object *gc_next;
    // Verification caches one bit per word so continuation restores can
    // check saved instruction pointers without decoding the code again.
    // Runtime specialization and inline-cache writes preserve word widths.
    unsigned char *instruction_boundaries;
    // Inline variable caches (vm.c, ic_lookup and ic_set): the first cache
    // word of a lookup or assignment instruction indexes this array once the
    // instruction has run.
    struct vm_ic_entry *ic_entries;
    unsigned ic_len;
    unsigned ic_cap;
    unsigned heat; // Runs so far without a translation (vm_warm)
    bool verified;
    bool scoped_receiver; // Parameter zero is only called directly
    bool gc_marked; // True if reachable during current GC
    bool gc_pinned; // Never swept (internal singletons like the
                    // call-with-values finisher)
    bool gc_updating; // True while recursively updating GC references
    bool optimizing;  // True while recursively optimizing this code graph
    bool disassembling; // True while recursively printing this code graph
    bool toplevel; // a compiled top-level form or eval unit, not a lambda
    bool postponed; // Not compiled yet: see compile_postponed
} code_object;

#define CODE_NO_FAST_CALL UINT32_MAX

// The code or its metadata is about to change: verify it again before it
// next runs.
void code_unverify(code_object *code);
// Give code the contents of another code object, except for what is known of
// its source.
void code_become(code_object *code, code_object *other);
// Forget the translations of every code object.
void code_drop_all_translations(void);

// Where a code object came from. The strings are permanent and not owned:
// name is an atom-table entry, file the reader's interned copy.
typedef struct code_source {
    const char *name; // Procedure name, NULL if anonymous
    const char *file; // File it was read from, NULL if unknown
    // (ip, line) pairs, ascending by ip: where each top-level form of a
    // batch starts, so a frame in top-level code reports its own form.
    unsigned *line_table;
    unsigned line_table_len; // number of unsigned words (twice the pairs)
    unsigned line_table_cap;
} code_source;

static inline const char *code_name(const code_object *code)
{
    return code->source ? code->source->name : NULL;
}

static inline const char *code_file(const code_object *code)
{
    return code->source ? code->source->file : NULL;
}

// Global registry of all code objects (for GC)
extern code_object *code_object_registry;
bool code_object_is_registered(const code_object *needle);

// ============================================================================
// VM Closure
// ============================================================================

/**
 * Runtime closure representation.
 *
 * A closure pairs a code object with a captured environment.
 * Stored as a BT_VMCLOSURE cell laid out like a pair: car = BT_CLOSURE
 * marker cell, cdr = env
 * The marker cell's id holds the code_object pointer.
 */
// BT_CLOSURE and BT_VMCONT are defined in enum lisp_type (types.h)

// Accessor macros for closures - code_object* stored in separate cell's ptr
#define GET_CLOSURE_CODE(c) ((code_object *)CELL_PTR(CELL_CAR(c)))
#define GET_CLOSURE_ENV(c) (CELL_CDR(c))

static inline bool is_bytecode_closure_object(unsigned c)
{
    return IS_CELL(c) && CELL_TYPE(c) == BT_VMCLOSURE && IS_CELL(CELL_CAR(c)) &&
           CELL_TYPE(CELL_CAR(c)) == BT_CLOSURE &&
           code_object_is_registered((const code_object *)CELL_PTR(CELL_CAR(c)));
}

// ============================================================================
// VM Call Frame
// ============================================================================

/**
 * Call frame for the VM stack.
 *
 * Each function call pushes a frame. Frames track return state.
 */
typedef struct {
    code_object *code; // Code being executed
    unsigned ip;       // Return address (instruction pointer)
    unsigned bp;       // Base pointer for stack locals
    unsigned sp;       // Stack pointer to restore on return
    unsigned env;      // Environment to restore
} vm_frame;

// ============================================================================
// VM Continuation (for call/cc)
// ============================================================================

typedef struct {
    unsigned frame; // Environment node whose CAR is the letrec binding frame
    unsigned count; // Number of binding values to snapshot
} vm_letrec_state;

/**
 * Captured continuation structure.
 * Stored as a cell with type BT_VMCONT, id = pointer to this struct.
 * The stack and frames arrays contain cell indices that must be updated by GC.
 */
typedef struct {
    unsigned *stack;   // Saved value stack (cell indices)
    unsigned sp;       // Stack pointer
    vm_frame *frames;  // Saved call frames
    unsigned fp;       // Frame pointer
    code_object *code; // Current code object
    unsigned ip;       // Instruction pointer
    unsigned env;      // Current environment (cell index)
    unsigned bp;       // Base pointer for stack locals
    unsigned signal_handler; // Exception handler active at capture time
    unsigned winds; // Dynamic-wind stack at capture time

    // Letrec support. Several initializations can be dynamically active when
    // an initializer calls a procedure containing another letrec.
    vm_letrec_state *letrecs;  // Active letrec initialization stack
    unsigned letrec_depth;     // Number of active letrec states
    unsigned *letrec_saved;    // Flattened saved binding values
    unsigned letrec_saved_len; // Total number of saved binding values
} vm_continuation;

void vm_continuation_register(vm_continuation *cont);
void vm_continuation_unregister(vm_continuation *cont);
bool vm_continuation_is_registered(const vm_continuation *cont);
bool is_vm_continuation_object(unsigned value);

typedef enum {
    VM_CONT_CALL_ERROR,
    VM_CONT_CALL_RETURNED,
    VM_CONT_CALL_TRANSFERRED,
} vm_cont_call_status;

// ============================================================================
// VM State
// ============================================================================

// Ceilings, not preallocations: both arrays start small and grow on demand,
// so these only bound runaway recursion. 64K frames used to cut off ordinary
// non-tail recursion well before the value stack ran out - (build 100000) for
// a plain recursive list builder already failed, while the CPS interpreter
// and MIT both handle it - so the frame ceiling now matches the value stack's
// and the two run out at roughly the same depth. At 24 bytes per frame the
// frame array tops out around 24 MB.
#define VM_MAX_STACK_SIZE (1024 * 1024)

// Set in OP_PRIM's argc operand when the call is in tail position. Only the
// primitives that call back into Scheme (apply, call-with-values) act on it;
// R7RS requires them to call their procedure argument as a tail call.
#define PRIM_TAIL_FLAG 0x80000000u
#define VM_MAX_FRAMES_SIZE (1024 * 1024)

/**
 * Virtual machine execution state.
 */
typedef struct vm_state {
    // Value stack
    unsigned *stack;    // Value stack (cell indices)
    unsigned sp;        // Stack pointer (next free slot)
    unsigned stack_cap; // Stack capacity

    // Call stack
    vm_frame *frames;    // Call frame stack
    unsigned fp;         // Frame pointer (current frame index)
    unsigned frames_cap; // Frames capacity

    // Current execution state
    code_object *code; // Current code object
    unsigned ip;       // Instruction pointer
    unsigned env;      // Current environment
    unsigned bp;       // Base pointer for stack locals

    // Letrec initialization tracking
    vm_letrec_state *letrecs; // Dynamically active initialization stack
    unsigned letrec_depth;    // Number of active entries
    unsigned letrec_cap;      // Allocated entries

    // Status
    bool running;          // True while VM is executing
    bool error;            // True if error occurred
    bool cps_continuation_transfer; // CPS call restored this VM continuation
    const char *error_msg; // Error message (if error)

    // The exception handler dispatched by the most recent vm_signal_error
    // (cell index). When a handler returns normally and lands on the
    // OP_ERROR_RETURN marker, this identifies whether the default handler
    // returned (designed unhandled-error path - propagate silently) or a
    // user handler returned (R7RS error - "handler returned from a
    // non-continuable exception").
    unsigned signal_handler;

    // Enclosing suspended VM when this VM was entered via a nested vm_run
    // (e.g. a closure called from C). GC must trace the whole chain, not
    // just the innermost VM.
    struct vm_state *parent;
} vm_state;

// ============================================================================
// Compilation Context
// ============================================================================

/**
 * Compiler state during code generation.
 */
typedef struct compile_ctx {
    code_object *code;          // Code object being built
    struct compile_ctx *parent; // Parent context (for nested lambdas)
    unsigned env;               // Compile-time environment (for macros)
    // What the expression being compiled is in tail position of: this many of
    // the loops compiled in place around it, innermost first, then the
    // procedure itself. 0 if it is not a tail position; all of them and the
    // procedure is open_loop_count + 1.
    unsigned tail_levels;
    struct open_loop *open_loop; // innermost loop being compiled in place
    unsigned open_loop_count;
    bool immutable_base;       // All externally supplied frames are immutable
    // Stack locals: map param symbol IDs to stack slots
    int num_locals;                // Number of stack locals (-1 = not using locals)
    int64_t local_ids[8];          // Symbol IDs for locals[0..num_locals-1]

    // Loop optimization: when inside a letrec-bound lambda, track the loop
    // variable so recursive tail calls can be compiled as SET+JUMP
    int64_t loop_var_id;        // Symbol ID of loop variable (-1 if none)
    unsigned loop_params;       // Parameter list (cell index) for SET generation
    unsigned loop_arity;        // Number of fixed parameters
    bool loop_pending;          // Loop info set by letrec, awaiting pickup by
                                // the binding's own lambda (not nested ones)
    unsigned loop_start;        // ip the self-call JUMP targets. Not always 0:
                                // TRMC_INIT sits before the body and must not
                                // be re-run on each iteration.

    // Tail recursion modulo a constructor, decided for the whole body before
    // it is compiled (see trmc_body_qualifies) so TRMC_INIT can be emitted
    // ahead of the loop entry point.
    unsigned char trmc_mode;    // TRMC_MODE_*, 0 when not transforming
    unsigned trmc_slot;         // First accumulator slot

    unsigned env_depth;         // Number of frames pushed since lambda entry
    unsigned body_names;        // Names the body being compiled defines, in a
    unsigned body_depth;        // frame of their own, at this env_depth
    unsigned body_frame_end;    // Where the instruction to push the frame of
                                // the body compiled last ends, 0 if none
    unsigned macro_expansion_depth; // Guard against recursive expansion
    // Compile-env frame count at which the stack-local parameter frame sits
    // (the frame count of the lambda's own environment). A name bound in any
    // frame pushed above it shadows the parameter, so it is not a stack local.
    unsigned locals_env_len;
    // A set! reached a parameter slot that the source scan did not predict
    // (a macro's expansion, say). compile_lambda then recompiles with the
    // parameters in an environment frame: see compile_set.
    bool locals_assigned;

    // Let-bound stack locals: an inlined ((lambda ...) ...) - what let, let*
    // and named let expand to - inside a stack-local body keeps its
    // uncaptured, unassigned bindings in slots above the parameters instead
    // of a fresh environment frame. See compile_call.
    bool let_slots;              // this compile attempt may use them
    unsigned let_slot_base;      // first let slot (after params and TRMC)
    unsigned let_slot_next;      // next free slot
    unsigned let_slot_max;       // high-water mark; RESERVE_LOCALS pushes it
    struct let_slot_binding *let_bindings; // open slot bindings, innermost last
    unsigned let_binding_count;
    unsigned let_binding_cap;
    uint64_t let_scope;          // path of the current scope (let_scope_enter)
    unsigned let_scope_children; // scopes seen so far directly inside it
    uint64_t *let_scope_bans;    // scopes a previous attempt found unsafe
    unsigned let_scope_ban_count;
    unsigned let_scope_ban_cap;
    bool let_slot_retry;         // this attempt banned a scope: recompile
} compile_ctx;

// ============================================================================
// API Functions
// ============================================================================

// Code object management
code_object *code_new(void);
void code_free(code_object *code);
void code_emit(code_object *code, unsigned instr);
unsigned code_add_const(code_object *code, unsigned val);
void code_release_const_index(code_object *code);
unsigned code_add_child(code_object *code, code_object *child);
unsigned code_current_pos(code_object *code);
void code_patch(code_object *code, unsigned pos, unsigned val);
// Discard instructions from code_len onward (and nested code objects from
// children_len onward), e.g. to recompile a body. Clears the verified flag.
void code_truncate(code_object *code, unsigned code_len,
                   unsigned children_len);
// A code object's source record, created on first use; NULL only when it
// cannot be allocated.
code_source *code_source_of(code_object *code);
// Note that the code from the current position on came from source line
// `line` (see code_source.line_table), and the line a saved ip maps to.
void code_note_line(code_object *code, unsigned line);
unsigned code_line_at(const code_object *code, unsigned ip);

// Compiler
code_object *compile_toplevel(unsigned expr, unsigned env);
// Same, ending in RETURN instead of HALT; see compile.c.
code_object *compile_for_eval(unsigned expr, unsigned env);

// The standard library defines far more procedures than a program calls. While
// compile_postponing is set, those defined at top level get a code object
// that has their formals and source but no instructions, and is marked
// postponed. It is compiled when first called, or before the environment the
// library was compiled in changes. Fails if there is no memory for it.
extern bool compile_postponing;
bool compile_postponed(code_object *code);
void compile_all_postponed(void);

// VM
void vm_init(vm_state *vm);
void vm_free(vm_state *vm);
unsigned vm_run(vm_state *vm, code_object *code, unsigned env);
unsigned vm_call_closure(unsigned closure, unsigned args); // CPS interop
vm_cont_call_status vm_call_continuation(unsigned continuation, unsigned args,
                                         unsigned *result_out);
void vm_push(vm_state *vm, unsigned val);
unsigned vm_pop(vm_state *vm);

// GC integration
unsigned gc_collect_code(code_object *code);
void gc_update_vm_roots(vm_state *vm);
void gc_update_vm_roots_minor(vm_state *vm, unsigned (*collector)(unsigned));
void gc_update_all_code_objects(
    void); // Update all code object constants during GC
void minor_gc_update_all_code_objects(void);
void code_register(code_object *code); // Add code object to GC registry
void gc_sweep_code_objects(void);      // Free unreachable code objects after GC
void gc_sweep_code_objects_if_due(void); // Rate-limited sweep at a safe point
// Bracket Scheme code run while compiling (see code_object.c).
void code_sweep_inhibit(void);
void code_sweep_allow(void);
void code_sweep_inhibit_reset(void);
vm_state *get_active_vm(void);         // Get currently running VM (for GC)

// Disassembler
void disassemble(code_object *code, const char *name);

// Backtraces of unhandled errors (vm.c). When an error is about to reach the
// default exception handler, the engine walks its frames into a pending
// backtrace - innermost first, runs of one procedure collapsed, at most
// BACKTRACE_MAX_LINES lines - and prints it after the handler's report, when
// the handler returns into the engine's error-return marker. Nothing is
// captured for an error some other handler will see.
#define BACKTRACE_MAX_LINES 20
void backtrace_start(void);
// Stop the backtrace being built and keep the pending one. An error raised
// inside the default handler's own report abandons its backtrace this way:
// the pending one still belongs to the error being reported.
void backtrace_abandon(void);
// Drop the pending backtrace: the default handler could not report its
// error, so there is nothing for the frames to follow.
void backtrace_discard_pending(void);
// Whether a frame starts a new line; false when it repeats the previous
// frame (same key and line) or the line budget is spent. Call
// backtrace_describe for a true result.
bool backtrace_next(const void *key, unsigned line);
void backtrace_describe(const char *label, const char *file, unsigned line);
void backtrace_end(void);
void backtrace_print_pending(void);
// A frame of the stdlib's exception and control machinery (raise, error,
// with-exception-handler, ...), which a backtrace leaves out.
bool backtrace_hides(const char *name, const char *file);
// The argument counts procedure proc accepts (builtin, bytecode or
// interpreted closure, or continuation): at least *min and, when *bounded, at
// most *max. Returns false with ctx.last_error set if proc is not a
// procedure. procedure_accepts is false for a non-procedure too.
bool procedure_arity_bounds(unsigned proc, unsigned *min, unsigned *max,
                            bool *bounded);
bool procedure_accepts(unsigned proc, unsigned argc);
// MIT's message for calling proc with argc arguments it does not accept:
// "The procedure #[compound-procedure 12 f] has been called with 1 argument;
// it requires exactly 2 arguments."
void format_arity_error(char *buf, size_t size, unsigned proc, unsigned argc);
// The same sentence for the procedure written as repr, which takes at least
// min arguments and, when bounded, at most max ("exactly", "between ... and",
// "at least"). primitive_arity_error uses it for a builtin it has no cell for.
void format_arity_text(char *buf, size_t size, const char *repr,
                       unsigned argc, unsigned min, unsigned max, bool bounded);
// Append a procedure's lambda list, (name a b . rest) or (lambda (a b)), to
// buf.
void backtrace_lambda_label(char *buf, size_t size, const char *name,
                            unsigned params);

#endif // BYTECODE_H
