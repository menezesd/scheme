/**
 * @file types.h
 * @brief Core type definitions for the Scheme interpreter
 *
 * This file defines the fundamental data structures used throughout the
 * interpreter:
 *
 * ## Memory Model
 * The interpreter uses a tagged union cell structure (cons_cell) where each
 * cell contains a type tag and either:
 * - A car/cdr pair (for pairs, functions, continuations, etc.)
 * - A 64-bit integer ID (for atoms, numbers, pointers to external data)
 *
 * Cells are stored in a heap managed by a semispace copying garbage collector.
 * See context.c for the GC implementation.
 *
 * ## Evaluation Model
 * The evaluator uses trampolined continuation-passing style (CPS) to achieve
 * proper tail call optimization. The tramp_state structure holds the current
 * evaluation state, and the evaluator loops until completion rather than
 * using recursive C calls.
 *
 * ## Numeric Tower
 * Supports the full Scheme numeric tower:
 * - BT_NUM: Exact integers that fit in int64_t
 * - BT_BIGNUM: Arbitrary precision integers
 * - BT_RATIONAL: Exact rationals (numerator/denominator)
 * - BT_INEXACT: IEEE 754 doubles
 * - BT_COMPLEX: Complex numbers with any numeric parts
 */

#ifndef TYPES_H
#define TYPES_H

#define _POSIX_C_SOURCE 200809L
#include <setjmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

// ============================================================================
// Core Type Definitions
// ============================================================================

/**
 * Cell type tags - stored in cons_cell.type
 *
 * The type tag determines how to interpret the cell's car/cdr or id field.
 * Types fall into several categories:
 * - Immediate: Value stored directly in id field (atoms, numbers, chars)
 * - Pointer: id field contains pointer to external data (strings, vectors)
 * - Compound: car/cdr point to other cells (pairs, functions, continuations)
 */
enum lisp_type {
    BT_FREE,     // Unused cell (on free list)
    BT_ATOM,     // Symbol: id = index into atom table
    BT_NUM,      // Exact integer: id = int64_t value
    BT_BIGNUM,   // Arbitrary precision integer: id = bignum* pointer
    BT_INEXACT,  // Floating point: id reinterpreted as double
    BT_RATIONAL, // Exact rational: car = numerator cell, cdr = denominator cell
    BT_COMPLEX,  // Complex number: car = real part cell, cdr = imag part cell
    BT_STRING,   // Mutable string: id = char* pointer
    BT_CHAR,     // Character: id = Unicode code point
    BT_VECTOR,   // Vector: id = vector_data* pointer
    BT_CONS,     // Pair: car = first element, cdr = rest
    BT_FUNCTION, // Lambda closure: car = params, cdr = (body . env)
    BT_MACRO,    // Legacy macro (not hygienic)
    BT_SYNTAX,   // Hygienic macro: syntax-rules transformer object
    BT_CONT,     // First-class continuation (captured by call/cc)
    BT_INPORT,   // Input file port: id = file_port* pointer
    BT_OUTPORT,  // Output file port: id = file_port* pointer
    BT_STRINPORT,       // String input port: id = string_port* pointer
    BT_STROUTPORT,      // String output port: id = string_port* pointer
    BT_MULTIVAL,        // Multiple return values: car = list of values
    BT_BUILTIN,         // Built-in primitive: id = primitive_id enum value
    BT_EOF,             // End-of-file object (distinct singleton type)
    BT_UNASSIGNED,      // The unassigned marker (CELL_UNASSIGNED); never a
                        // value: reading a variable that holds it is an error
    BT_UNSPECIFIC,      // MIT's unspecific object (CELL_UNSPECIFIC)
    BT_DEFAULT_OBJECT,  // MIT's default object (CELL_DEFAULT_OBJECT)
    BT_LAMBDA_MARKER,   // #!optional or #!rest (CELL_OPTIONAL_MARKER,
                        // CELL_REST_MARKER)
    BT_CLOSURE = 100,   // VM closure (bytecode)
    BT_VMCONT = 101,    // VM continuation (distinct from CPS BT_CONT)
    BT_COMPILED_PATTERN = 102, // Compiled pattern: ptr = compiled_pattern*
    BT_BYTEVEC = 103,          // Bytevector: ptr = bytevec_data*
    BT_BINDING_REF = 104,      // Alias to an environment value cell
    BT_HASHTABLE = 105,        // Hash table: ptr = hash_table_data*
    BT_VMCLOSURE = 106, // VM closure: car = BT_CLOSURE code cell, cdr = env.
                        // A distinct type so pair operations reject it.
    BT_RECORD = 107,      // Record instance: ptr = vector_data* [rtd, field...]
    BT_RECORD_TYPE = 108, // Record type: ptr = vector_data*
                          // [name, flags, field-name...]
    BT_BROKENHEART = -1 // GC forwarding pointer: car = new location
};

// Continuation frame types for full CPS evaluator
enum cont_type {
    CONT_HALT,      // Top level - return final value
    CONT_IF,        // Evaluated condition; data = (then . else), env, next
    CONT_BEGIN,     // Evaluated one expr; data = remaining-exprs, env, next
    CONT_SET,       // Evaluated value; data = var-atom, env, next
    CONT_DEFINE,    // Evaluated value; data = var-atom, env, next
    CONT_EVAL_FN,   // Evaluated function; data = arg-exprs, env, next
    CONT_EVAL_ARGS, // Evaluating args; data = (fn . (evaled-rev . remaining)),
                    // env, next
    CONT_AND,       // Evaluated one; data = remaining, env, next
    CONT_OR,        // Evaluated one; data = remaining, env, next
    CONT_COND_TEST, // Evaluated condition; data = (conseq . rest-clauses), env,
                    // next
    CONT_COND_ARROW, // Evaluated receiver expr; data = test-value, env, next
    CONT_LET_VALS, // Evaluating let values; data = (vars . (reversed-values . (bindings .
                   // body))), env, next
    CONT_LET_BODY, // Evaluating let body; data = remaining-body, new-env, next
    CONT_LETSTAR_VALS, // Evaluating let* values; data = (bindings . body), env,
                       // next
    CONT_LETREC_INIT,  // Initializing letrec; data = (bindings . (vals-ptr .
                       // (saved . body))), env, next
    CONT_APPLY_FUNC,   // Apply user function; data = body, env, next
    CONT_MACRO_EXPAND, // Macro expansion done; data = 0, env, next
    CONT_CALLWITHVALUES, // call-with-values producer done; data = consumer,
                         // env, next
    CONT_ERR_RETURN,     // Exception handler dispatched by cps_signal_error
                         // returned normally (R7RS: a non-continuable
                         // exception whose handler returns is itself an
                         // error). Terminal - data unused.
    CONT_COUNT           // Number of continuation types (must be last)
};

enum token {
    TOK_RESERVED_ZERO, // Keep TOK_ERROR != 0 (0 is empty list)
    TOK_ERROR,
    TOK_OPEN,
    TOK_CLOSE,
    TOK_QUOTE,
    TOK_DOT,
    TOK_QUASIQUOTE,
    TOK_UNQUOTE,
    TOK_UNQUOTE_SPLICING,
    TOK_VECTOR_OPEN
};

#define TOK_EOF ((unsigned)-1)

// CPS trampoline state
enum tramp_mode {
    TRAMP_EVAL,  // Evaluate expression
    TRAMP_APPLY, // Apply continuation to value
    TRAMP_DONE,  // Finished
    TRAMP_ERROR  // Error occurred
};

// ============================================================================
// Data Structures
// ============================================================================

/**
 * Fundamental cell structure - all Scheme values are represented as cells.
 *
 * Each cell is 12 bytes (packed) containing:
 * - type: 4-byte enum identifying the cell type
 * - Either a car/cdr pair (two 4-byte cell indices) or an 8-byte id value
 *
 * The car/cdr fields are cell indices into cons_cells[], not pointers.
 * The id field shares storage with car/cdr and is used for:
 * - Atoms: index into the atom table
 * - Numbers: the actual int64_t value
 * - Pointers: cast to intptr_t for strings, vectors, bignums, ports
 */
typedef struct __attribute__((packed)) {
    enum lisp_type type;
    union {
        struct {
            unsigned car; // First element / head
            unsigned cdr; // Rest / tail
        };
        int64_t id;  // Immediate value (atoms, numbers, chars)
        void *ptr;   // External data pointer (strings, vectors, bignums, ports)
    };
} cons_cell;
_Static_assert(sizeof(cons_cell) == 12, "cells are documented as 12 bytes");

/**
 * Trampoline state for the CPS evaluator.
 *
 * Instead of recursive C function calls, evaluation proceeds by updating
 * this global state and looping. This achieves proper tail call optimization
 * regardless of how deeply tail calls are nested.
 *
 * The evaluator alternates between two modes:
 * - TRAMP_EVAL: Evaluate expr in env, then apply result to cont
 * - TRAMP_APPLY: Apply value to continuation cont
 *
 * The loop terminates when mode becomes TRAMP_DONE or TRAMP_ERROR.
 */
typedef struct {
    enum tramp_mode mode;
    unsigned expr;  // Expression to evaluate (TRAMP_EVAL mode)
    unsigned env;   // Current environment
    unsigned cont;  // Current continuation (stack of pending operations)
    unsigned value; // Value to apply to continuation (TRAMP_APPLY mode)
} tramp_state;

// Vector data structure (stored in id pointer)
typedef struct {
    unsigned len;
    unsigned data[]; // Flexible array member
} vector_data;

// Records and record types share vector_data, the vector registry and the
// vector GC paths; only the cell type differs, which is what keeps them out of
// vector?, vector-ref and every other vector operation. A record type's
// payload is [name-symbol, flags, field-name...] (flags is a cached small
// integer cell, so it never needs collecting); an instance's payload is
// [record-type, field...].
#define RECORD_TYPE_NAME_SLOT 0
#define RECORD_TYPE_FLAGS_SLOT 1
#define RECORD_TYPE_FIELDS_START 2
#define RECORD_TYPE_SLOT 0
#define RECORD_FIELDS_START 1

// Record type flags.
enum {
    // record? is #f for instances, as MIT's is for promises, and
    // record-type-descriptor rejects them.
    RECORD_TYPE_OPAQUE = 1,
    // An implementation type (promise, condition, char-set, binary port):
    // record-constructor and record-modifier refuse it, so the procedural
    // record API cannot forge or corrupt one.
    RECORD_TYPE_SEALED = 2,
};

// Record types the C runtime needs to recognize. The stdlib creates them and
// registers each with %register-builtin-record-type!; until then (the C test
// harnesses run without the stdlib) the slot is 0.
enum builtin_record_type {
    BRT_CONDITION,
    BRT_PROMISE,
    BRT_BINARY_INPUT_PORT,
    BRT_BINARY_OUTPUT_PORT,
    BRT_CHAR_SET,
    BRT_COUNT
};

// Bytevector data structure (stored in ptr field)
typedef struct {
    unsigned len;
    uint8_t data[]; // Flexible array member
} bytevec_data;

typedef struct {
    FILE *file;
    bool binary;
    bool input;
    bool owns_file;
    char *filename; // malloc'd name it was opened with; NULL for the console
    // False for a regular file or a device with no live reader (/dev/null):
    // writes stay in the stdio buffer until a flush, close or exit, as on
    // MIT's buffered file ports. True for ttys, pipes, sockets and FIFOs,
    // which get each write at once.
    bool flush_each_write;
} file_port;

typedef enum {
    HASH_EQ,
    HASH_EQV,
    HASH_EQUAL,
    HASH_STRING,    // string=? on string keys
    HASH_STRING_CI, // string-ci=? on string keys; the original key is kept
} hash_equiv;

// Hash table bucket entry. Keys and values are Scheme cell IDs.
typedef struct hash_entry {
    unsigned key;
    unsigned value;
    struct hash_entry *next;
} hash_entry;

typedef struct hash_table_data {
    unsigned size;
    unsigned capacity;
    hash_equiv equiv;
    hash_entry **buckets;
    struct hash_table_data *rehash_next;
    bool rehash_pending;
} hash_table_data;

// String port structure (for string I/O with fast appending)
typedef struct {
    char *data; // Buffer data
    size_t len; // Current length
    size_t cap; // Allocated capacity
    size_t pos; // Read position (for input ports)
    size_t last_read_pos;
    size_t last_read_len;
    size_t last_read_source_pos; // character position after the last read-char
    int last_read_char;
    bool last_read_valid;
    bool closed;
    bool reader_no_fold_case;
    // For input ports opened on a Scheme string, retain the source cell so
    // mutations and GC relocation are visible to the port.  Owned buffers
    // use ctx.atom_false as the sentinel and are freed with the port.
    unsigned source_string;
    size_t source_start;
    size_t source_end;
    size_t source_pos_chars;
    bool borrowed_data;
    bool source_ascii;
    // Identify the last synchronized buffer even when an unrelated string
    // release changes the global epoch.
    const char *synced_source;
    uint64_t synced_epoch;
    uint64_t synced_generation;
} string_port;

// ============================================================================
// Constants
// ============================================================================

#define TABLE_SIZE 999983             // Size of atom table (prime for hashing)
#define SEMISPACE_SIZE (16384 * 1024) // Size of each GC semispace (16M cells)
#define INITIAL_STRING_CAP 32         // Initial capacity for string buffers

// Generational GC settings
#define NURSERY_SIZE (256 * 1024) // Size of nursery (young generation)
#define CARD_SIZE 512             // Cells per card (2KB on 64-bit)

// Card table bitfield macros (8x memory savings over byte-per-card)
// card = cell_index / CARD_SIZE
#define CARD_BYTE(card) ((card) >> 3)
#define CARD_BIT(card) (1u << ((card) & 7))
#define CARD_MARK(tbl, card) ((tbl)[CARD_BYTE(card)] |= CARD_BIT(card))
#define CARD_CLEAR(tbl, card) ((tbl)[CARD_BYTE(card)] &= ~CARD_BIT(card))
#define CARD_IS_DIRTY(tbl, card) ((tbl)[CARD_BYTE(card)] & CARD_BIT(card))

// Reserved cell IDs for permanent atoms (never garbage collected)
// Note: These must be >= 10 to avoid conflicts with the token enum (0-9)
#define CELL_ATOM_FALSE 10
#define CELL_ATOM_TRUE 11
#define CELL_ATOM_QUOTE 12
#define CELL_ATOM_QUASIQUOTE 13
#define CELL_ATOM_UNQUOTE 14
#define CELL_ATOM_UNQUOTE_SPLICING 15

// Core special-form keywords. Besides its interned name, each has one
// permanent "core alias" atom (cell CELL_CORE_ALIAS_BASE + form) that prints
// as the name but is never interned. A core alias always means the core form,
// whatever its name is bound to where it appears: macro expansion puts one in
// place of a template keyword that the use site has rebound (apply_syntax).
enum core_form {
    CF_NONE,
    CF_QUOTE,
    CF_QUASIQUOTE,
    CF_UNQUOTE,
    CF_UNQUOTE_SPLICING,
    CF_LAMBDA,
    CF_IF,
    CF_DEFINE,
    CF_SET,
    CF_BEGIN,
    CF_LET,
    CF_LETSTAR,
    CF_LETREC,
    CF_COND,
    CF_AND,
    CF_OR,
    CF_COND_EXPAND,
    CF_DEFINE_SYNTAX,
    CF_LET_SYNTAX,
    CF_LETREC_SYNTAX,
    CF_SYNTAX_RULES,
    CF_DEFINE_MACRO,
    CF_ELSE,
    CF_ARROW,
    CF_COUNT
};

// Small integer cache: cells 16-271 hold integers 0-255
#define INT_CACHE_MIN 0
#define INT_CACHE_MAX 255
#define INT_CACHE_START 16    // First cell for cached integers
#define CELL_EOF_OBJECT 272   // The unique end-of-file object
#define CELL_CORE_ALIAS_BASE 273 // Core aliases: 273 + enum core_form
// A second core alias of lambda, heading a lambda whose body the expander
// has already expanded (see expand_procedure in macros.c).
#define CELL_EXPANDED_LAMBDA (CELL_CORE_ALIAS_BASE + CF_COUNT)
// The value of a variable that is bound but not yet assigned: a letrec or
// named-let variable, or an internal definition, before its initializer
// has run. Reading such a variable reports "Unassigned variable" (env.c's
// lookup, the VM's inline-cached lookup); set! and define overwrite it. It
// is never a Scheme value: no read path hands it out.
#define CELL_UNASSIGNED (CELL_EXPANDED_LAMBDA + 1)
// The value of an expression whose value is unspecified: a one-armed if
// whose test fails, an assignment, a side-effecting primitive. It reads and
// writes as #!unspecific, as in MIT Scheme.
#define CELL_UNSPECIFIC (CELL_UNASSIGNED + 1)
// The value of an #!optional parameter whose argument was not supplied. It
// reads and writes as #!default and evaluates to itself, so a caller can
// pass it explicitly; default-object? tests for it.
#define CELL_DEFAULT_OBJECT (CELL_UNSPECIFIC + 1)
// MIT's lambda-list markers #!optional and #!rest. They are distinct objects,
// not symbols, so no symbol a program builds can act as one, and macro
// hygiene never renames them. Procedure creation lowers lambda lists that
// contain them (see lower_optional_formals in reader.c).
#define CELL_OPTIONAL_MARKER (CELL_DEFAULT_OBJECT + 1)
#define CELL_REST_MARKER (CELL_OPTIONAL_MARKER + 1)
#define HEAP_RESERVED (CELL_REST_MARKER + 1) // Reserved cells
#define NUMBER_BUF_SIZE 128   // Buffer size for number->string conversion
#define CHAR_NAME_BUF_SIZE 16 // Buffer size for character name parsing

// Every cell there can be. The system provides the pages as they are touched,
// so its size costs nothing by itself; and being an array rather than memory
// from malloc makes its address a constant in all the code that uses it.
extern cons_cell cons_cells[2 * SEMISPACE_SIZE];

// Global context structure
typedef struct {
    unsigned hptr;
    unsigned mmin;
    unsigned nmin;
    const char **atom_table; // Dynamically allocated atom table
    bool *atom_uninterned;   // Slots excluded from name-based interning
    unsigned atom_count;     // Number of atoms in table (for load factor)
    unsigned atom_table_cap; // Current capacity of atom table
    unsigned atom_quote;
    unsigned atom_true;
    unsigned atom_false;
    // Generational GC state
    unsigned nursery_start; // Start of nursery region
    unsigned nursery_ptr;   // Next free cell in nursery (bump pointer)
    // Inline allocation (context.h) may bump nursery_ptr up to here: the end
    // of the nursery, or 0 while every allocation has to go through alloc()
    // - before the heap exists, during a collection, under GC stress.
    unsigned nursery_limit;
    uint8_t *
        card_table; // Card table for write barrier (1 byte per CARD_SIZE cells)
    unsigned minor_gc_count; // Statistics: number of minor GCs
    unsigned major_gc_count; // Statistics: number of major GCs
    // Cached keyword IDs
    int kw_quote;
    int kw_lambda;
    int kw_begin;
    int kw_and;
    int kw_or;
    int kw_cond;
    int kw_cond_expand;
    int kw_set;
    int kw_define;
    int kw_if;
    int kw_let;
    int kw_letstar;
    int kw_letrec;
    int kw_quasiquote;
    int kw_unquote;
    int kw_unquote_splicing;
    int kw_define_macro;
    int kw_define_syntax;
    int kw_syntax_rules;
    int kw_ellipsis;
    int kw_underscore;
    int kw_else;
    int kw_and_feature;
    int kw_or_feature;
    int kw_not_feature;
    int kw_arrow; // => for cond receiver syntax
    int kw_let_syntax;
    int kw_letrec_syntax;
    int kw_protected; // Marker for protected identifiers in hygiene
    unsigned atom_quasiquote;
    unsigned atom_unquote;
    unsigned atom_unquote_splicing;
    // Current ports for dynamic I/O
    FILE *current_input;
    FILE *current_output;
    FILE *current_error;
    unsigned current_input_cell;  // Current input port cell (0 = use FILE*)
    unsigned current_output_cell; // Current output port cell (0 = use FILE*)
    unsigned current_error_cell;  // Current error port cell (0 = use FILE*)
    // Immutable template used to construct isolated R7RS import environments.
    unsigned r7rs_environment;
    // The system global environment (MIT's system-global-environment): where
    // the standard library was loaded and therefore where its dynamic state
    // lives. with-exception-handler is a stdlib closure, so its set! of
    // *current-exception-handler* always lands here, whatever environment
    // the code that raised was evaluated in. Zero until main.c has one (the C
    // test harnesses never set it).
    unsigned global_environment;
    // The user environment (MIT's user-initial-environment): a child of
    // global_environment, made by main.c once the stdlib has loaded, that
    // the REPL, script files and interaction-environment use. A user define
    // binds here, so it shadows a stdlib name for user code only. It reaches
    // the system frame through a link of its own, not global_environment,
    // so that the stdlib's integrated primitives (env.h) are not user code's.
    // Zero while the stdlib loads and in the C test harnesses.
    unsigned user_environment;
    // The integrated primitives (env.h, env_integrate_primitives): an
    // environment binding each one to the primitive the system frame held
    // when the stdlib began to load. Zero until then.
    unsigned integrated_environment;
    FILE *transcript;             // NULL if not recording
    // Last error message for better error reporting
    char last_error[256];
    // Registered builtin record types (see enum builtin_record_type); GC roots.
    unsigned builtin_record_types[BRT_COUNT];
    // The irritants (a list; a GC root) noted for the error last reported,
    // or 0. See note_error_irritants.
    unsigned pending_error_irritants;
    // When true, show_error/show_warning record the message in last_error but
    // print nothing. Used for speculative work whose failure is not a user
    // error, such as compile-time constant folding. Must be saved and
    // restored around the speculative region by the code that sets it.
    bool suppress_error_output;
    // The located diagnostic ("file:line:col: error: msg") of the latest
    // show_error, held until it is known whether a Scheme handler takes the
    // error (see report_error).
    bool error_diagnostic_pending;
    char error_diagnostic[512];
} lisp_context;

// ============================================================================
// Primitive Operation IDs
// ============================================================================

enum primitive_id {
    PPLUS,
    PMINUS,
    PTIMES,
    PDIV,
    PMOD,
    PREMAINDER,
    PTRUNCATEDIVREM,
    PFLOORDIVREM,
    PCONS,
    PCAR,
    PCDR,
    PEQUAL,
    PNOT,
    PEQ,
    PEQV,
    PEQUALP,
    PSETCAR,
    PSETCDR,
    PAPPLY,
    PLIST,
    PREAD,
    PDISPLAY,
    PWRITE,
    PNEWLINE,
    PLOAD,
    PLT,
    PGT,
    PGEQ,
    PLEQ,
    PNUMP,
    PPROCP,
    PSYMP,
    PCONSP,
    PNULLP,
    PSTRINGP,
    PCHARP,
    PVECTORP,
    PLENGTH,
    PAPPEND,
    PREVERSE,
    PSORTFIXNUMS,
    PIOTAFIXNUMS,
    // String operations
    PSTRLEN,
    PSTRREF,
    PSTRAPP,
    PSUBSTR,
    PSTRSLICE,
    PSTR2SYM,
    PSTR2UNINTSYM,
    PSYM2STR,
    PNUM2STR,
    PSTR2NUM,
    // Character operations
    PCHARCODE,
    PCODECHAR,
    // Vector operations
    PMAKEVEC,
    PVECREF,
    PVECSET,
    PVECLEN,
    PLIST2VEC,
    PVEC2LIST,
    // I/O
    PREADCHAR,
    PREADCHARNOHANG,
    PUNREADCHAR,
    PPEEKCHAR,
    PEOF,
    PEOFOBJECT,
    PWRITECHAR,
    // Misc
    PERROR,
    PGENSYM,
    PSYNTAXTRANSFORMERP,
    PGCFLIP,
    PGCSTATS,
    PCALLCC,
    // R3RS additions
    PQUOTIENT,
    PABS,
    PBOOLP,
    PLISTP,
    // Character comparisons
    PCHAREQ,
    PCHARLT,
    PCHARGT,
    PCHARLE,
    PCHARGE,
    PCHAREQI,
    PCHARLTI,
    PCHARGTI,
    PCHARLEI,
    PCHARGEI,
    // Character predicates
    PCHARALPHA,
    PCHARNUMERIC,
    PCHARWHITE,
    PCHARUPPER,
    PCHARLOWER,
    // Character case
    PCHARUP,
    PCHARDOWN,
    PCHARFOLD,
    // String operations
    PMAKESTR,
    PSTRSET,
    PSTREQ,
    PSTRLT,
    PSTRGT,
    PSTRLE,
    PSTRGE,
    PSTREQI,
    PSTRLTI,
    PSTRGTI,
    PSTRLEI,
    PSTRGEI,
    PSTR2LIST,
    PLIST2STR,
    PSTRCOPY,
    PSTRNFD,
    PSTRNFC,
    PSTRNFKD,
    PSTRNFKC,
    PSTRFOLD,
    PSTRUP,
    PSTRDOWN,
    PSTRTITLE,
    // Vector
    PVECTOR,
    PVECFILL,
    // Additional R3RS
    PINTEGERP,
    PREALP,
    PEXACTP,
    PINEXACTP,
    PLASTPAIR,
    PSTRFILL,
    PCHARREADY,
    PREADLINE,
    PSQRT,
    PEXPT,
    PSIN,
    PCOS,
    PTAN,
    PASIN,
    PACOS,
    PATAN,
    PLOG,
    PEXP,
    PLOG1P,
    PEXPM1,
    PSQRT1PM1,
    PLOG1PEXP,
    PFLOOR,
    PCEILING,
    PTRUNCATE,
    PROUND,
    // Port I/O
    POPENINPUT,
    POPENOUTPUT,
    PCLOSEINPUT,
    PCLOSEOUTPUT,
    PINPUTPORTP,
    POUTPUTPORTP,
    PCURRENTINPUT,
    PCURRENTOUTPUT,
    // R3RS numeric tower
    PCOMPLEXP,
    PRATIONALP,
    PNUMERATOR,
    PDENOMINATOR,
    PMAKERECT,
    PMAKEPOLAR,
    PREALPART,
    PIMAGPART,
    PMAGNITUDE,
    PANGLE,
    PEXACT2INEXACT,
    PINEXACT2EXACT,
    PRATIONALIZE,
    PFINITE,
    PINFINITE,
    PNAN,
    // String constructor
    PSTRING,
    // Dynamic ports
    PSETCURRENTINPUT,
    PSETCURRENTOUTPUT,
    PFLUSHOUTPUT,
    PCURRENTSECOND,
    // Transcript
    PTRANSCRIPTON,
    PTRANSCRIPTOFF,
    // R5RS multiple values
    PVALUES,
    PCALLWITHVALUES,
    // R5RS eval and environments
    PEVAL,
    PSCHEMEENV,
    PNULLENV,
    PR7RSENV,
    PR7RSEXPORTS,
    PIMPORTBINDINGREF,
    PINTERACTIONENV,
    // String ports
    POPENOUTPUTSTRING,
    PGETOUTPUTSTRING,
    POPENINPUTSTRING,
    PSTRINGPORTP,
    // Random numbers (SRFI-27 style)
    PRANDOMINTEGER,
    PRANDOMREAL,
    PRANDOMSEED,
    // Process control
    PEXIT,
    // Bitwise operations
    PBITWISEAND,
    PBITWISEIOR,
    PBITWISENOT,
    PBITWISEXOR,
    PARITHSHIFT,
    // Bytevector operations
    PMAKEBYTEVEC,
    PBYTEVECREF,
    PBYTEVECSET,
    PBYTEVECLEN,
    PBYTEVECCOPY,
    PBYTEVECCOPYTO,
    PBYTEVECAPPEND,
    PBYTEVEC,
    PBYTEVECUP,
    // Command line
    PCOMMANDLINE,
    // write-to-string
    PWRITETOSTRING,
    // list-ref
    PLISTREF,
    // Binary I/O
    POPENBINARYINPUT,
    PREADBYTEVEC,
    // File system
    PFILEEXISTS,
    PFILEREGULARP,
    PFILEDIRECTORYP,
    PDELETEFILE,
    PMAKEDIRECTORY,
    PDELETEDIRECTORY,
    PRENAMEFILE,
    PCURRENTDIRECTORY,
    PDIRECTORYFILES,
    PTEMPFILEPATH,
    PGETENV,
    POPENBINARYOUTPUT,
    PWRITEBYTEVEC,
    PREADBYTEVECINTO,
    PREADSTRING,
    PWRITESTRING,
    PU8READY,
    PPEEKU8,
    PCURRENTERROR,
    PSETCURRENTERROR,
    PPORTOPENP,
    PINPUTPORTOPENP,
    POUTPUTPORTOPENP,
    PTEXTUALPORTP,
    PBINARYPORTP,
    PFEATURES,
    PMAKEHASHTABLE,
    PMAKESTRONGEQHASHTABLE,
    PMAKEEQHASHTABLE,
    PMAKESTRONGEQVHASHTABLE,
    PMAKEEQVHASHTABLE,
    PMAKEEQUALHASHTABLE,
    PHASHTABLEP,
    PHASHTABLEREF,
    PHASHTABLESET,
    PHASHTABLEDELETE,
    PHASHTABLEEXISTS,
    PHASHTABLESIZE,
    PHASHTABLECLEAR,
    PHASHTABLEKEYS,
    PHASHTABLEVALUES,
    PHASHTABLEALIST,
    PHASHTABLECOPY,
    PHASHTABLEEQUIV,
    PHASHTABLEHASH,
    PHASH,
    PSTRINGHASH,
    PHASHBYIDENTITY,
    PCURRENTJIFFY,
    PJIFFIESPERSECOND,
    PGETENVS,
    PEMERGENCYEXIT,
    PWRITESHARED,
    PWRITESIMPLE,
    PSTRINGTOUTF8,
    PUTF8TOSTRING,
    PRAISENOW, // raise dispatcher (handled specially by vm.c / eval.c)
    PCHARCOMBINING,
    PCHARGRAPHEME,
    PUNICODEASSIGNED,
    PUNICODEPUNCTUATION,
    PUNICODESYMBOL,
    // Records (prim_record.c)
    PMAKERECORDTYPE,
    PRECORDTYPEP,
    PRECORDTYPENAME,
    PRECORDTYPEFIELDNAMES,
    PRECORDTYPEFIELDINDEX,
    PRECORDTYPESEALEDP,
    PRECORDLAYOUT,
    PMAKERECORD,
    PRECORDP,
    PRECORDOFP,
    PRECORDTYPEDESCRIPTOR,
    PRECORDREF,
    PRECORDSET,
    PREGISTERBUILTINRECORDTYPE,
    // c[ad]{2,4}r compositions (prim_list.c). Keep each level contiguous and
    // in this order: the offset from the level's first entry spells the
    // accessor path in binary, a = 0 and d = 1, most significant letter first
    // (see cxr_apply).
    PCAAR,
    PCADR,
    PCDAR,
    PCDDR,
    PCAAAR,
    PCAADR,
    PCADAR,
    PCADDR,
    PCDAAR,
    PCDADR,
    PCDDAR,
    PCDDDR,
    PCAAAAR,
    PCAAADR,
    PCAADAR,
    PCAADDR,
    PCADAAR,
    PCADADR,
    PCADDAR,
    PCADDDR,
    PCDAAAR,
    PCDAADR,
    PCDADAR,
    PCDADDR,
    PCDDAAR,
    PCDDADR,
    PCDDDAR,
    PCDDDDR,
    // Membership, association and list indexing (prim_list.c). member and
    // assoc are the equal? versions; the stdlib procedures of those names
    // call them when no comparison procedure is given.
    PMEMQ,
    PMEMV,
    PMEMBER,
    PASSQ,
    PASSV,
    PASSOC,
    PLISTTAIL,
    // Introspection
    PPROCARITY,
    // MIT library support (stdlib.scm "MIT library procedures")
    PRUNTIME,          // runtime: CPU seconds as a flonum
    PCOMPOUNDPROCP,    // compound-procedure?: a closure in either engine
    PCONTINUATIONP,    // continuation?: call/cc's procedure, or a raw one
    PSAMEPROCCODEP,    // %same-procedure-code?: closures of one lambda
    // Procedural macro transformers (macros.c)
    PMACRORENAME,
    PMACROCOMPARE,
    PMACROERRORHANDLER,
    PMACRORETURN,
    PCLOSESYNTAX,
    PMAKESYNCLOSURE,
    PIDENTIFIERP,
    PIDENTIFIEREQ,
    PSTRCOPYRANGE,
    PSTRRANGETOVEC,
    PSTRSEARCHRANGE,
    PSTRAFFIX,
    PVECRANGETOSTR,
    PVECAPPEND,
    PVECCOPYRANGE,
    PVECSLICE,
    PBYTEVECCOLLECTCHUNKS,
    PWRITEU8FILE,
    PREADU8FILE,
    PINTEGERLENGTH,
    PLISTCOPY,
    PVECSPLICE,
    PBYTEVECPREPENDCHUNKS,
    PCONCATENATE,
    PSTRINGCONCATENATE,
    PFRESHLINE,
    PSORTSTRINGS,
    PMAXMIN,
    PMAKESTRINGHASHTABLE,
    PMAKESTRINGCIHASHTABLE,
    PDISCARDBACKTRACE, // %discard-backtrace: drop the pending backtrace
    PRIM_COUNT // Total number of primitives
};

// ============================================================================
// Global Context and Trampoline State
// ============================================================================

extern lisp_context ctx;
extern tramp_state tramp;
extern unsigned gensym_counter;

// Error recovery jump buffer (for fatal errors like heap exhaustion)
extern jmp_buf panic_jmp;
extern bool panic_jmp_set;

// Panic function - longjmps back to REPL on fatal errors
void lisp_panic(const char *msg) __attribute__((noreturn));

// ============================================================================
// Error/Warning Macros
// ============================================================================

// Reader position accessors (defined in reader.c)
int reader_get_line(void);
int reader_get_col(void);
const char *reader_get_filename(void);

// Error with location info (file:line:col format)
// Also stores message in ctx.last_error for programmatic access
// ctx.suppress_error_output silences the printed diagnostic while still
// recording it in ctx.last_error. Compile-time constant folding uses it: a
// fold that fails is not a user-visible error, the compiler just declines to
// fold. It replaces an earlier approach that assigned devnull to `stderr` and
// restored it afterwards - a lisp_panic inside the fold longjmps to the REPL
// recovery point, skipping the restore and silencing every diagnostic for the
// rest of the session. (Assigning to `stderr` is also not portable C11; it
// need not be a modifiable lvalue.)
//
// The message is formatted into a local buffer before ctx.last_error is
// replaced: callers routinely pass ctx.last_error itself as an argument (to
// prefix or re-report the previous error), and an snprintf whose argument
// overlaps its destination is undefined behavior.
#define show_error(...)                                                        \
    do {                                                                       \
        char show_error_message_[sizeof(ctx.last_error)];                      \
        snprintf(show_error_message_, sizeof(show_error_message_),             \
                 __VA_ARGS__);                                                 \
        report_error(show_error_message_);                                     \
    } while (0)

// show_error's body: records msg in ctx.last_error and holds its located
// diagnostic for stderr. Raising the error to a Scheme handler drops the
// diagnostic (discard_error_diagnostic) - the handler decides what the user
// sees, and an unhandled one is reported as "Unhandled exception: ..." - so
// an error a guard catches prints nothing, as in MIT. Anything still held
// when control is back at the top level is printed there
// (flush_error_diagnostic), as is a held one when a newer error replaces it.
void report_error(const char *msg);
// Holds text as the diagnostic, for an error reported without show_error.
void hold_error_diagnostic(const char *text);
void discard_error_diagnostic(void);
void flush_error_diagnostic(void);

#define show_warning(...)                                                      \
    do {                                                                       \
        if (!ctx.suppress_error_output) {                                      \
            fprintf(stderr, "%s:%d:%d: warning: ", reader_get_filename(),      \
                    reader_get_line(), reader_get_col());                      \
            fprintf(stderr, __VA_ARGS__);                                      \
            fprintf(stderr, "\n");                                             \
        }                                                                      \
    } while (0)

// ============================================================================
// List Iteration Macros
// ============================================================================

// Iterate over a list: FORLIST(node, list) { use car(node); }
#define FORLIST(node, list) for (unsigned node = (list); node; node = cdr(node))

// ============================================================================
// Fixnum Tagging (for unboxed integers on the VM stack)
// ============================================================================
//
// Bit 31 of an unsigned value is used as a fixnum tag. Since the maximum
// cell index is 2*SEMISPACE_SIZE (~33M, 25 bits), bit 31 is always zero
// for valid cell indices. This lets us store small integers directly on
// the VM stack without allocating heap cells.
//
// Encoding: MAKE_FIXNUM(v) = (v & 0x7FFFFFFF) | 0x80000000
// Range: -2^30 to 2^30-1 (±1,073,741,824)

#define FIXNUM_TAG     0x80000000u
#define FIXNUM_MIN     (-1073741824)     // -(1 << 30)
#define FIXNUM_MAX     1073741823        // (1 << 30) - 1
#define IS_FIXNUM(v)   ((v) & FIXNUM_TAG)
#define MAKE_FIXNUM(v) ((unsigned)((int32_t)(v) & 0x7FFFFFFF) | FIXNUM_TAG)
#define FITS_FIXNUM(v) ((v) >= FIXNUM_MIN && (v) <= FIXNUM_MAX)

// Extract signed integer from fixnum (portable sign extension from bit 30)
static inline int32_t FIXNUM_VALUE(unsigned v)
{
    int32_t raw = (int32_t)(v & 0x7FFFFFFF);
    return (raw ^ 0x40000000) - 0x40000000;
}

// ============================================================================
// Cell Accessor Macros
// ============================================================================

#define CELL(c) (cons_cells[c])
#define CELL_TYPE(c) (cons_cells[c].type)
#define CELL_CAR(c) (cons_cells[c].car)
#define CELL_CDR(c) (cons_cells[c].cdr)
#define CELL_ID(c) (cons_cells[c].id)

// Type checking macros
// Values are either tagged fixnums or indexes into the two semispaces.  Keep
// this range check in the common type predicate so malformed external values
// cannot turn into out-of-bounds heap dereferences through IS_PAIR/IS_ATOM.
// A fixnum's tag bit puts it above every index.
#define IS_CELL(c) ((c) != 0 && (c) < 2u * SEMISPACE_SIZE)
#define IS_PAIR(c) (IS_CELL(c) && CELL_TYPE(c) == BT_CONS)
#define IS_ATOM(c) (IS_CELL(c) && CELL_TYPE(c) == BT_ATOM)
// Booleans are reserved atoms with private atom-table slots. They are never
// symbols, even though IS_ATOM accepts them.
#define IS_BOOLEAN(c) ((c) == CELL_ATOM_TRUE || (c) == CELL_ATOM_FALSE)
#define IS_SYMBOL(c) (IS_ATOM(c) && !IS_BOOLEAN(c))
#define IS_NUM(c) (IS_CELL(c) && CELL_TYPE(c) == BT_NUM)
#define IS_BIGNUM(c) (IS_CELL(c) && CELL_TYPE(c) == BT_BIGNUM)
#define IS_EXACT_INT(c)                                                        \
    (IS_FIXNUM(c) ||                                                           \
     (IS_CELL(c) && (CELL_TYPE(c) == BT_NUM || CELL_TYPE(c) == BT_BIGNUM)))
// True if c is the exact integer v. Bignums are normalized, so a value that
// fits a small integer is never a bignum.
static inline bool exact_integer_equals(unsigned c, int64_t v)
{
    if (IS_FIXNUM(c))
        return FIXNUM_VALUE(c) == v;
    return IS_CELL(c) && CELL_TYPE(c) == BT_NUM && CELL_ID(c) == v;
}
#define IS_STRING(c) (IS_CELL(c) && CELL_TYPE(c) == BT_STRING)
#define IS_CHAR(c) (IS_CELL(c) && CELL_TYPE(c) == BT_CHAR)
#define IS_VECTOR(c) (IS_CELL(c) && CELL_TYPE(c) == BT_VECTOR)
#define IS_BYTEVEC(c) (IS_CELL(c) && CELL_TYPE(c) == BT_BYTEVEC)
#define IS_BINDING_REF(c) (IS_CELL(c) && CELL_TYPE(c) == BT_BINDING_REF)
#define IS_HASHTABLE(c) (IS_CELL(c) && CELL_TYPE(c) == BT_HASHTABLE)
#define IS_RECORD(c) (IS_CELL(c) && CELL_TYPE(c) == BT_RECORD)
#define IS_RECORD_TYPE(c) (IS_CELL(c) && CELL_TYPE(c) == BT_RECORD_TYPE)

// Types whose car and cdr fields hold cell references the collector traces.
static inline bool cell_type_has_children(int t)
{
    return t == BT_CONS || t == BT_FUNCTION || t == BT_MACRO ||
           t == BT_SYNTAX || t == BT_CONT || t == BT_RATIONAL ||
           t == BT_COMPLEX || t == BT_BINDING_REF || t == BT_MULTIVAL ||
           t == BT_VMCLOSURE;
}
#define IS_NIL(c) ((c) == 0)
#define IS_FALSE(c) ((c) == CELL_ATOM_FALSE)
#define IS_TRUTHY(c) ((c) != CELL_ATOM_FALSE)
#define IS_INEXACT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_INEXACT)
#define IS_RATIONAL(c) (IS_CELL(c) && CELL_TYPE(c) == BT_RATIONAL)
#define IS_COMPLEX(c) (IS_CELL(c) && CELL_TYPE(c) == BT_COMPLEX)
#define IS_FUNCTION(c) (IS_CELL(c) && CELL_TYPE(c) == BT_FUNCTION)
#define IS_BUILTIN(c) (IS_CELL(c) && CELL_TYPE(c) == BT_BUILTIN)
#define IS_MACRO(c) (IS_CELL(c) && CELL_TYPE(c) == BT_MACRO)
#define IS_SYNTAX(c) (IS_CELL(c) && CELL_TYPE(c) == BT_SYNTAX)
#define IS_CONT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_CONT)
#define IS_INPORT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_INPORT)
#define IS_OUTPORT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_OUTPORT)
#define IS_STRINPORT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_STRINPORT)
#define IS_STROUTPORT(c) (IS_CELL(c) && CELL_TYPE(c) == BT_STROUTPORT)
#define IS_INPUT_PORT(c) (IS_INPORT(c) || IS_STRINPORT(c))
#define IS_OUTPUT_PORT(c) (IS_OUTPORT(c) || IS_STROUTPORT(c))
#define IS_MULTIVAL(c) (IS_CELL(c) && CELL_TYPE(c) == BT_MULTIVAL)

// Keyword checking macro (for special forms). True for kw's core alias too
// (see enum core_form); a caller that goes on to ask whether the keyword is
// shadowed must look up CELL_ID(c), which a core alias never is, not kw.
#define IS_KEYWORD(c, kw) (IS_ATOM(c) && kw_canon(CELL_ID(c)) == (kw))

// ============================================================================
// Pointer Accessor Macros (for type-safe access to pointer-based cells)
// ============================================================================

#define CELL_PTR(c) (cons_cells[(c)].ptr)
#define GET_STRING_PTR(c) string_cell_data(c)
#define GET_VECTOR_PTR(c) ((vector_data *)CELL_PTR(c))
#define GET_FILE_PORT_PTR(c) ((file_port *)CELL_PTR(c))
#define GET_PORT_PTR(c)                                                        \
    (GET_FILE_PORT_PTR(c) ? GET_FILE_PORT_PTR(c)->file : NULL)
#define GET_STRPORT_PTR(c) ((string_port *)CELL_PTR(c))
#define GET_HASHTABLE_PTR(c) ((hash_table_data *)CELL_PTR(c))
#define GET_CHAR_CODE(c) ((int)CELL_ID(c))

// ============================================================================
// Argument Checking Macros
// ============================================================================

#define REQUIRE_TYPE(val, expected_type, name)                                 \
    do {                                                                       \
        if (CELL_TYPE(val) != expected_type) {                                 \
            show_error("%s: wrong type", name);                                \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

// ============================================================================
// Error Handling Macros
// ============================================================================

#define ERROR_RETURN(msg)                                                      \
    do {                                                                       \
        show_error(msg);                                                       \
        return TOK_ERROR;                                                      \
    } while (0)

#define ERROR_RETURNF(fmt, ...)                                                \
    do {                                                                       \
        show_error(fmt, __VA_ARGS__);                                          \
        return TOK_ERROR;                                                      \
    } while (0)

#define CHECK_CONDITION(cond, msg)                                             \
    do {                                                                       \
        if (!(cond))                                                           \
            ERROR_RETURN(msg);                                                 \
    } while (0)

#define CHECK_ZERO_DIVISOR(divisor)                                            \
    do {                                                                       \
        if ((divisor) == 0)                                                    \
            ERROR_RETURN("division by zero");                                  \
    } while (0)

#define CHECK_NUMERIC(val, name)                                               \
    do {                                                                       \
        if (!is_numeric(val)) {                                                \
            error_wrong_type(val, 0, name);                                    \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

#define CHECK_STRING(val, name)                                                \
    do {                                                                       \
        if (!IS_STRING(val)) {                                                \
            error_wrong_type(val, 0, name);                                    \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

#define CHECK_SYMBOL(val, name)                                                \
    do {                                                                       \
        if (!IS_ATOM(val))                                                     \
            ERROR_RETURNF("%s: not a symbol", name);                           \
    } while (0)

#define CHECK_DIV_ZERO(val, name)                                              \
    do {                                                                       \
        if ((val) == 0) {                                                      \
            error_division_by_zero(name);                                      \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

// Check if either of two values is a bignum (requiring bignum arithmetic)
#define EITHER_BIGNUM(a, b)                                                    \
    (IS_BIGNUM(a) || IS_BIGNUM(b))

#define CHECK_DIV_ZERO_DBL(val, name)                                          \
    do {                                                                       \
        if ((val) == 0.0)                                                      \
        {                                                                      \
            error_division_by_zero(name);                                      \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

#define CHECK_INDEX_BOUNDS(idx, limit, name)                                   \
    do {                                                                       \
        if ((idx) < 0 || (idx) >= (int64_t)(limit))                            \
            ERROR_RETURNF("%s: index out of bounds", name);                    \
    } while (0)

#define CHECK_VECTOR_BOUNDS(idx, vec, name)                                    \
    CHECK_INDEX_BOUNDS(idx, vector_len(vec), name)

#define CHECK_CHAR(val, name)                                                  \
    do {                                                                       \
        if (!IS_CHAR(val)) {                                                \
            error_wrong_type(val, 0, name);                                    \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

#define CHECK_VECTOR(val, name)                                                \
    do {                                                                       \
        if (!IS_VECTOR(val)) {                                                \
            error_wrong_type(val, 0, name);                                    \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

// The pair is the procedure's first argument (car, cdr, set-car!, set-cdr!).
#define CHECK_PAIR(val, name)                                                  \
    do {                                                                       \
        if (!IS_PAIR(val)) {                                                   \
            error_wrong_type(val, 1, name);                                    \
            return TOK_ERROR;                                                  \
        }                                                                      \
    } while (0)

#define CHECK_INPUT_PORT(val, name)                                            \
    do {                                                                       \
        if (!IS_INPUT_PORT(val))                                               \
            ERROR_RETURNF("%s: not an input port", name);                      \
    } while (0)

#define CHECK_OUTPUT_PORT(val, name)                                           \
    do {                                                                       \
        if (!IS_OUTPUT_PORT(val))                                              \
            ERROR_RETURNF("%s: not an output port", name);                     \
    } while (0)

// ============================================================================
// Debug Assertions
// ============================================================================
//
// These macros provide runtime invariant checking in debug builds.
// They are compiled out in release builds (when NDEBUG is defined).
//
// Usage:
//   LISP_ASSERT(condition) - panics with condition text if false
//   LISP_ASSERT_MSG(condition, msg) - panics with custom message if false
//   LISP_ASSERT_FMT(condition, fmt, ...) - panics with formatted message
//
// Unlike ERROR_RETURN, these indicate internal bugs, not user errors.

#ifdef NDEBUG
#define LISP_ASSERT(cond) ((void)0)
#define LISP_ASSERT_MSG(cond, msg) ((void)0)
#define LISP_ASSERT_FMT(cond, fmt, ...) ((void)0)
#else
#define LISP_ASSERT(cond)                                                      \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "Assertion failed at %s:%d: %s\n", __FILE__,       \
                    __LINE__, #cond);                                          \
            lisp_panic("assertion failed");                                    \
        }                                                                      \
    } while (0)

#define LISP_ASSERT_MSG(cond, msg)                                             \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "Assertion failed at %s:%d: %s\n", __FILE__,       \
                    __LINE__, (msg));                                          \
            lisp_panic("assertion failed");                                    \
        }                                                                      \
    } while (0)

#define LISP_ASSERT_FMT(cond, fmt, ...)                                        \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "Assertion failed at %s:%d: " fmt "\n", __FILE__,  \
                    __LINE__, __VA_ARGS__);                                    \
            lisp_panic("assertion failed");                                    \
        }                                                                      \
    } while (0)
#endif

// Convenience macros for common invariants
#define LISP_ASSERT_VALID_CELL(c)                                              \
    LISP_ASSERT_FMT((c) < SEMISPACE_SIZE * 2, "invalid cell index: %u", (c))

#define LISP_ASSERT_TYPE(c, expected)                                          \
    LISP_ASSERT_FMT(CELL_TYPE(c) == (expected), "expected type %d, got %d",    \
                    (expected), CELL_TYPE(c))

#endif // TYPES_H
