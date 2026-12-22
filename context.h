/**
 * @file context.h
 * @brief Memory management, allocation, and garbage collection interface
 *
 * This module provides the core memory infrastructure for the interpreter:
 *
 * ## Memory Layout
 * The heap consists of two semispaces of SEMISPACE_SIZE cells each:
 * - Active semispace: Where new allocations occur (bump pointer at ctx.hptr)
 * - Inactive semispace: Target for copying during GC
 *
 * Cells 0 through HEAP_RESERVED-1 are permanent and never collected.
 * These hold critical atoms like #t, quote, quasiquote, etc.
 *
 * ## Garbage Collection
 * Uses Cheney's copying collector algorithm:
 * 1. Copy root objects to inactive semispace
 * 2. Scan copied objects, copying their children
 * 3. Swap semispaces when done
 *
 * GC is triggered automatically when heap usage exceeds 90%, or manually
 * via gc-flip primitive or :g escape command.
 *
 * ## Numeric Storage
 * Numbers use the numeric tower with automatic promotion:
 * - Small integers (int64_t range): BT_NUM with value in id field
 * - Large integers: BT_BIGNUM with pointer to bignum struct
 * - Rationals: BT_RATIONAL with car/cdr pointing to num/denom cells
 * - Floats: BT_INEXACT with id reinterpreted as double
 * - Complex: BT_COMPLEX with car/cdr pointing to real/imag parts
 */

#ifndef CONTEXT_H
#define CONTEXT_H

#include "bignum.h"
#include "types.h"

typedef struct string_view_data {
    char *data;
    unsigned parent;
    size_t start;
    size_t end;
    bool immutable;
} string_view_data;


// ============================================================================
// Cell Accessors
// ============================================================================

// Build with -DVESPER_GC_TRAP_FREE_CELLS to abort the moment a reclaimed cell
// is dereferenced. minor_gc marks every unreachable nursery cell BT_FREE, so
// reading car/cdr of one means something held a cell index across a collection
// without rooting it; trapping here reports the stale read rather than the
// corruption it causes several steps later. Pair it with VESPER_GC_STRESS.
// Compile-time rather than a runtime flag because car/cdr are the hottest
// functions in the interpreter and this must cost nothing in a normal build.
// Note it only catches dereferences - a stale value read as an atom id or a
// vector handle slips past it. Reserved cells are exempt: cell 0 is the empty
// list, typed BT_FREE, and car/cdr of it are ordinary reads.
#ifdef VESPER_GC_TRAP_FREE_CELLS
void gc_report_free_cell_access(unsigned id, const char *accessor);
#define VESPER_CHECK_FREE_CELL(id, what)                                       \
    do {                                                                       \
        if ((id) >= HEAP_RESERVED && CELL_TYPE(id) == BT_FREE)                 \
            gc_report_free_cell_access((id), (what));                          \
    } while (0)
#else
#define VESPER_CHECK_FREE_CELL(id, what) ((void)0)
#endif

static inline unsigned car(unsigned id)
{
    VESPER_CHECK_FREE_CELL(id, "car");
    return cons_cells[id].car;
}

static inline unsigned cdr(unsigned id)
{
    VESPER_CHECK_FREE_CELL(id, "cdr");
    return cons_cells[id].cdr;
}

static inline unsigned caar(unsigned id)
{
    return car(car(id));
}

static inline unsigned cdar(unsigned id)
{
    return cdr(car(id));
}

static inline unsigned cadr(unsigned id)
{
    return car(cdr(id));
}

static inline unsigned cddr(unsigned id)
{
    return cdr(cdr(id));
}

static inline unsigned caddr(unsigned id)
{
    return car(cdr(cdr(id)));
}

static inline unsigned cdddr(unsigned id)
{
    return cdr(cdr(cdr(id)));
}

static inline unsigned cadddr(unsigned id)
{
    return car(cdr(cdr(cdr(id))));
}

// ============================================================================
// Memory Allocation
// ============================================================================

// Allocate a new cell. A nursery cell comes back typed BT_FREE; the caller
// sets its type and contents (and calls gc_note_external for a payload).
unsigned alloc(void);

// Can count cells be taken from the nursery without a collection, straight
// off ctx.nursery_ptr? (Never while ctx.nursery_limit is 0.)
static inline bool nursery_has_room(unsigned count)
{
    return __builtin_expect(ctx.nursery_ptr <= ctx.nursery_limit &&
                                count <= ctx.nursery_limit - ctx.nursery_ptr,
                            1);
}

static inline unsigned init_cons(unsigned p, unsigned car_val, unsigned cdr_val)
{
    cons_cell *cell = &cons_cells[p];
    cell->type = BT_CONS;
    cell->car = car_val;
    cell->cdr = cdr_val;
    return p;
}

static inline unsigned init_inexact(unsigned p, double val)
{
    // Store double bits in id field
    union {
        double d;
        int64_t i;
    } u = {.d = val};
    cons_cell *cell = &cons_cells[p];
    cell->type = BT_INEXACT;
    cell->id = u.i;
    return p;
}

// Allocate a cons cell with given car and cdr
unsigned alloc_cons_slow(unsigned car_val, unsigned cdr_val);
static inline unsigned alloc_cons(unsigned car_val, unsigned cdr_val)
{
    if (__builtin_expect(ctx.nursery_ptr < ctx.nursery_limit, 1))
        return init_cons(ctx.nursery_ptr++, car_val, cdr_val);
    return alloc_cons_slow(car_val, cdr_val);
}
// The caller keeps argv entries rooted across allocation.
unsigned make_list_from_argv(unsigned argc, const unsigned *argv);
unsigned list_from_fixnums(const int32_t *keys, unsigned count);
// The caller ensures step and every generated value fit the fixnum range.
unsigned list_from_fixnum_progression(int64_t last, int64_t step, unsigned count);
unsigned list_reverse_copy(unsigned list);
// Record whether output to file has just left it mid-line (prim_io.c), for
// fresh-line. Output written outside the port primitives - the REPL's
// reports - calls this to keep the record true.
void port_note_line_position(FILE *file, bool mid_line);
bool port_mid_line(FILE *file);
// The length of the proper list lst, an argument (at argpos, 0 if unknown) of
// the procedure name; reports anything else as MIT's wrong-type error.
bool list_argument_length(unsigned lst, unsigned *len_out, unsigned argpos,
                          const char *name);

// Shadow stack of GC roots: addresses of C variables holding cell indices,
// which every collection updates in place. gc_protect pushes one, and
// gc_unprotect/gc_release pop back down. They run on nearly every allocation
// path, so they are inline; only growing the stack is out of line. Use them
// through the functions below, never directly.
extern unsigned **gc_shadow_stack;
extern int gc_shadow_stack_top;
extern int gc_shadow_stack_size;
void gc_shadow_stack_grow(void);
void gc_shadow_stack_underflow(void) __attribute__((noreturn));
void gc_shadow_stack_bad_mark(void) __attribute__((noreturn));

static inline void gc_protect(unsigned *ptr)
{
    LISP_ASSERT_MSG(ptr != NULL, "gc_protect: null pointer");
    if (__builtin_expect(gc_shadow_stack_top >= gc_shadow_stack_size, 0))
        gc_shadow_stack_grow();
    gc_shadow_stack[gc_shadow_stack_top++] = ptr;
}

static inline void gc_unprotect(int count)
{
    LISP_ASSERT_FMT(count >= 0, "gc_unprotect: negative count %d", count);
    int top = gc_shadow_stack_top - count;
    if (__builtin_expect(top < 0, 0))
        gc_shadow_stack_underflow();
    gc_shadow_stack_top = top;
}

// gc_mark() returns the current stack position and gc_release() restores it,
// which avoids counting protects by hand (see GC_GUARD below).
static inline int gc_mark(void)
{
    return gc_shadow_stack_top;
}

static inline void gc_release(int mark)
{
    if (__builtin_expect(mark < 0 || mark > gc_shadow_stack_top, 0))
        gc_shadow_stack_bad_mark();
    gc_shadow_stack_top = mark;
}

static inline int get_shadow_stack_top(void)
{
    return gc_shadow_stack_top;
}

// Reset GC roots, collector mode and the active-VM chain after recovering from
// lisp_panic. Empties the shadow stack and clears the allocation root; the
// caller must re-register any roots it still holds.
void gc_recover_after_panic(void);

// Forget the active-VM chain, whose vm_state frames a lisp_panic longjmp has
// unwound (defined in vm.c; called by gc_recover_after_panic).
void vm_reset_after_panic(void);

// Forget the in-progress pattern match state for the same reason (defined in
// compiled_pattern.c).
void pattern_reset_after_panic(void);

// Allocate a typed cell with given car and cdr
static inline unsigned make_typed_cell(enum lisp_type type, unsigned car_val,
                                       unsigned cdr_val)
{
    gc_protect(&car_val);
    gc_protect(&cdr_val);
    unsigned p = alloc();
    gc_unprotect(2);
    cons_cells[p].type = type;
    cons_cells[p].car = car_val;
    cons_cells[p].cdr = cdr_val;
    return p;
}

// Store a numeric value (exact integer)
unsigned store_slow(int64_t val);
static inline unsigned store(int64_t val)
{
    // Small integers have permanent cells.
    if (val >= INT_CACHE_MIN && val <= INT_CACHE_MAX)
        return INT_CACHE_START + (unsigned)(val - INT_CACHE_MIN);
    if (__builtin_expect(ctx.nursery_ptr >= ctx.nursery_limit, 0))
        return store_slow(val);
    unsigned p = ctx.nursery_ptr++;
    cons_cells[p].type = BT_NUM;
    cons_cells[p].id = val;
    return p;
}

// Store an inexact (floating-point) value
unsigned store_inexact_slow(double val);
static inline unsigned store_inexact(double val)
{
    if (__builtin_expect(ctx.nursery_ptr < ctx.nursery_limit, 1))
        return init_inexact(ctx.nursery_ptr++, val);
    return store_inexact_slow(val);
}

// Store a rational value (numerator/denominator)
unsigned store_rational(int64_t num, int64_t denom);

// Store a complex value (real/imaginary parts)
unsigned store_complex(unsigned real_part, unsigned imag_part);

// Get numeric value as double (works for all numeric types)
double to_double(unsigned x);

// Approximate an exact integer as TOP * 2^(OMITTED_LIMBS * LIMB_BITS),
// keeping its sign separate. Useful when scaling must precede conversion.
bool exact_integer_top_double(unsigned value, double *top,
                              size_t *omitted_limbs, bool *negative);

// Check if a value is numeric
bool is_numeric(unsigned x);

// Check if a value is exact
bool is_exact(unsigned x);

// Normalize a rational (reduce to lowest terms, handle signs)
unsigned normalize_rational(int64_t num, int64_t denom);

// Normalize a rational from cell references (supports bignum
// numerator/denominator)
unsigned normalize_rational_cells(unsigned num_cell, unsigned denom_cell);

// Check if a numeric cell is negative
bool is_negative_number(unsigned x);

// Negate a numeric cell (returns new cell)
unsigned negate_number(unsigned x);

// Store a bignum (takes ownership of the bignum pointer)
unsigned store_bignum(bignum *bn);

// Get bignum pointer from a BT_BIGNUM cell
bignum *get_bignum(unsigned x);

// Convert any exact integer (BT_NUM or BT_BIGNUM) to bignum
bignum *to_bignum(unsigned x);

// Store an integer, using BT_NUM if it fits, BT_BIGNUM otherwise
unsigned store_integer(bignum *bn);

// Free bignums during GC
void free_bignum_cell(unsigned x);

// Validate the malloc-backed hash table payload before walking buckets.
bool hash_table_data_well_formed(const hash_table_data *ht);
// Free entries in a validated table while retaining its bucket storage.
void hash_table_clear_entries(hash_table_data *table);

// ============================================================================
// Fixnum Boxing
// ============================================================================

// Convert a fixnum-tagged value back to a heap cell. If already a cell index,
// returns it unchanged. Used at VM boundaries where cell indices are required.
static inline unsigned ensure_boxed(unsigned val)
{
    if (IS_FIXNUM(val))
        return store((int64_t)FIXNUM_VALUE(val));
    return val;
}

// ============================================================================
// Type Constructors
// ============================================================================

// Create a character cell
unsigned make_char(int c);

static inline bool is_valid_unicode_scalar(int64_t code)
{
    return code >= 0 && code <= 0x10FFFF &&
           !(code >= 0xD800 && code <= 0xDFFF);
}

// Create a vector with given length and fill value
unsigned make_vector(unsigned len, unsigned fill);
// Initialize every element before another Scheme allocation.
unsigned alloc_vector(unsigned len);
// The caller keeps the argument slots rooted across allocation.
unsigned make_vector_from_rooted_argv(unsigned len, const unsigned *argv);
unsigned make_vector_from_argv(unsigned len, unsigned *argv);
unsigned make_vector_from_list(unsigned list, const char *name);
unsigned make_vector_from_vectors(unsigned argc, unsigned *argv);
// The caller keeps the vector slots rooted across allocation.
unsigned make_vector_from_rooted_vectors(unsigned argc, unsigned *argv);
// The caller validates the source vector and the half-open range.
unsigned make_vector_slice(unsigned source, unsigned start, unsigned end);

// Get vector length
unsigned vector_len(unsigned vec);

// Get pointer to vector data
unsigned *vector_data_ptr(unsigned vec);

// Validate malloc-backed vector and bytevector payloads before walking them.
// A vector payload is looked up in the registry of live ones; those found
// lately are kept in a direct-mapped table, which vector_unregister clears
// them from, so that most accesses cost one compare.
#define VECTOR_RECENT_SLOTS 1024
extern const vector_data *vector_recent[VECTOR_RECENT_SLOTS];
static inline const vector_data **vector_recent_slot(const vector_data *vd)
{
    // malloc aligns to 16 bytes; folding in higher bits keeps payloads a
    // power of two apart from sharing a slot.
    uintptr_t v = (uintptr_t)vd >> 4;
    return &vector_recent[(v ^ (v >> 10)) & (VECTOR_RECENT_SLOTS - 1)];
}
bool vector_data_check(const vector_data *vd);
static inline bool vector_data_well_formed(const vector_data *vd)
{
    return __builtin_expect(vd && *vector_recent_slot(vd) == vd, 1) ||
           vector_data_check(vd);
}
bool bytevec_data_well_formed(const bytevec_data *bv);
bool atom_is_valid(unsigned atom);

// Records (layout in types.h). make_record_type takes a name symbol and a
// proper list of field-name symbols (validated by the caller); make_record
// returns an instance of rtd with every field #f. Both may trigger GC; the
// result is in the nursery, so set fields with vector_set_elem after any
// further allocation.
unsigned make_record_type(unsigned name, unsigned field_names, unsigned flags);
unsigned make_record(unsigned rtd);
bool record_type_well_formed(unsigned rtd);
// These three require record_type_well_formed(rtd).
unsigned record_type_field_count(unsigned rtd);
unsigned record_type_flags(unsigned rtd);
const char *record_type_name_string(unsigned rtd);
// The type of a well-formed record instance, else 0.
unsigned record_rtd(unsigned rec);
bool record_is_builtin(unsigned rec, enum builtin_record_type which);
// The kind and payload fields of a char-set (stdlib.scm's %char-set-type), or
// false if rec is not one. equal? and equal hash tables compare char-sets by
// them.
bool char_set_record_fields(unsigned rec, unsigned *kind, unsigned *payload);
// MIT-style object-hash number of a record, record type, procedure or
// continuation: assigned on first request from one global counter, stable for
// the object's lifetime. 0 for any other object.
unsigned object_hash_number(unsigned obj);
// The hash number of the builtin for primitive prim, as object_hash_number
// gives it for any of that primitive's cells.
unsigned primitive_hash_number(int64_t prim);

// A map from heap cells to 64-bit payloads that does not keep its keys alive.
// The collectors forward each key to its copy and drop the entries of keys
// that died (see weak_cell_maps_after_gc), so an entry lives exactly as long
// as its cell. Used for debugging metadata attached to cells that have no
// room for it: the reader's source positions and object-hash numbers of
// procedures. Maps must have static storage and be registered before use.
typedef struct weak_cell_map {
    unsigned *keys;
    uint64_t *vals;
    unsigned len, cap;
    unsigned *index; // open addressing over entry positions + 1; 0 = empty
    unsigned index_cap;
    unsigned added_since_gc; // entries a minor collection may need to move
    bool registered;
    struct weak_cell_map *next;
} weak_cell_map;
bool weak_cell_map_get(weak_cell_map *map, unsigned cell, uint64_t *val);
void weak_cell_map_put(weak_cell_map *map, unsigned cell, uint64_t val);
// Called by gc() and minor_gc() after tracing, while the reclaimed space
// still holds its forwarding pointers.
void weak_cell_maps_after_gc(bool major);

// ============================================================================
// Continuation Helpers
// ============================================================================

// Create a continuation frame
unsigned make_cont(enum cont_type type, unsigned data, unsigned env,
                   unsigned next);

// GC-safe version: takes pointers to caller's protected variables
// Caller must have already gc_protect'd these variables
unsigned make_cont_from_protected(enum cont_type type, unsigned *data_ptr,
                                  unsigned *env_ptr, unsigned *next_ptr);

// Continuation accessors
static inline enum cont_type cont_type(unsigned k)
{
    return (enum cont_type)caar(k);
}
static inline unsigned cont_data(unsigned k)
{
    return cdar(k);
}

static inline unsigned cont_env(unsigned k)
{
    return cadr(k);
}

static inline unsigned cont_next(unsigned k)
{
    return cddr(k);
}

// Create HALT continuation
unsigned make_halt_cont(void);

// ============================================================================
// Trampoline Helpers
// ============================================================================

static inline void tramp_eval(unsigned expr, unsigned env, unsigned cont)
{
    tramp.mode = TRAMP_EVAL;
    tramp.expr = expr;
    tramp.env = env;
    tramp.cont = cont;
}

static inline void tramp_apply(unsigned value, unsigned cont)
{
    tramp.mode = TRAMP_APPLY;
    tramp.value = value;
    tramp.cont = cont;
}

static inline void tramp_done(unsigned value)
{
    tramp.mode = TRAMP_DONE;
    tramp.value = value;
}

static inline void tramp_error(void)
{
    tramp.mode = TRAMP_ERROR;
}

// ============================================================================
// Atom/String Interning
// ============================================================================

// The id of the symbol with this name, made if there is none yet.
int intern(const char *s);

// The name of the atom with this id, or NULL if there is none.
static inline const char *atom_name(int64_t id)
{
    return (uint64_t)id < ctx.atom_count ? ctx.atom_table[id] : NULL;
}

// Make room for id in a table of a byte for each atom, of size *cap: with
// zeros, allocating it on first use. False if id is no atom's, or there is no
// memory; the table then is as it was.
bool atom_marks_fit(uint8_t **marks, size_t *cap, int64_t id);

// Create a fresh symbol whose name cannot be used to recover its identity.
unsigned make_uninterned_symbol(const char *name);
bool atom_is_uninterned(unsigned atom);

// What is known of each atom, by its id: in the low bits the core form
// (enum core_form) its name stands for if it is a core keyword's interned
// name, or, with CORE_ALIAS_FLAG, if it is that keyword's core alias; and
// ATOM_LOCAL_FLAG once it has been bound in a frame that is not top level.
#define CORE_ALIAS_FLAG 0x80
#define ATOM_LOCAL_FLAG 0x40
#define CORE_FORM_MASK 0x3F
extern uint8_t *atom_flags;
extern size_t atom_flags_cap;
extern int64_t core_form_keywords[CF_COUNT];
// Set once any core alias is bound - by a template that hands one to a
// binding form it does not know (a do, a user macro). Until then a core
// alias can be dispatched on without looking it up.
extern bool core_alias_bound;

static inline unsigned atom_flags_of(int64_t id)
{
    return (uint64_t)id < atom_flags_cap ? atom_flags[id] : 0;
}

static inline int atom_core_form(int64_t id)
{
    return (int)(atom_flags_of(id) & CORE_FORM_MASK);
}

static inline bool atom_is_core_alias(int64_t id)
{
    return (atom_flags_of(id) & CORE_ALIAS_FLAG) != 0;
}

// The interned keyword a core alias stands for; any other id unchanged.
static inline int64_t kw_canon(int64_t id)
{
    unsigned flags = atom_flags_of(id);
    return (flags & CORE_ALIAS_FLAG)
               ? core_form_keywords[flags & CORE_FORM_MASK]
               : id;
}

static inline unsigned core_alias_cell(int form)
{
    return CELL_CORE_ALIAS_BASE + (unsigned)form;
}

// For whatever binds a name at top level: record that a core alias became a
// binder.
static inline void note_toplevel_binder(unsigned var)
{
    if (IS_ATOM(var) && atom_is_core_alias(CELL_ID(var)))
        core_alias_bound = true;
}

// For every builder of any other frame: also record that lookups of the name
// have to look in such frames from now on (see find_first_frame, env.c).
void note_new_local_name(unsigned var);

static inline void note_binder(unsigned var)
{
    if (IS_ATOM(var) && !(atom_flags_of(CELL_ID(var)) & ATOM_LOCAL_FLAG))
        note_new_local_name(var);
}

// A core alias heading a form, for a dispatcher: true when it can be taken as
// its core form without an environment lookup.
static inline bool core_alias_unbound_fast(int64_t id)
{
    return !core_alias_bound && atom_is_core_alias(id);
}

// The interned symbol named s. Numeric spellings are symbols too ("42" names
// the symbol |42|); parse_number_string reads numbers.
unsigned atom_from_string(const char *s);

// ============================================================================
// List Utilities
// ============================================================================

// Count list length
unsigned list_length(unsigned lst);

// Count list length for proper lists; returns false and reports error on improper
bool list_length_checked(unsigned lst, unsigned *len_out, const char *name);
// apply's last argument, which must be a proper list: false if it is not,
// with *dotted set for a dotted one (rather than a circular one). The caller
// then reports every argument apply was spreading with
// show_apply_improper_list, as MIT does: a dotted list is "apply: Improper
// argument list" with the arguments as its irritant, a circular one a range
// error for them, e.g. "The object (1 . #0=(1 2 . #0#)), passed as the
// second argument to apply, is not in the correct range." May trigger GC.
bool apply_arg_list_checked(unsigned last, unsigned *len_out, bool *dotted);
void show_apply_improper_list(unsigned all_args, bool dotted);

// Check whether a value is a proper list without reporting an error.
bool proper_list_silent(unsigned x);

// Check whether following a pair's CDR chain would loop.
unsigned last_pair(unsigned list);
// Count pair cells and return the final tail. Returns false on a cycle.
bool pair_chain_length_and_tail(unsigned lst, unsigned *len, unsigned *tail);
bool pair_chain_is_circular(unsigned x);

// Validate proper-list arity for special forms.
bool syntax_arity_checked(unsigned form, unsigned min_args, unsigned max_args,
                          const char *name);

// Validate that a datum is an identifier usable as a binding name.
bool identifier_valid(unsigned x);

// Validate lambda formals and optionally return their fixed count and rest name.
bool lambda_params_validate(unsigned params, unsigned *fixed_count,
                            unsigned *rest_param);
// Validate lambda formal parameter syntax.
bool lambda_params_valid(unsigned params);

// Validate ((var expr) ...) binding syntax.
bool binding_list_valid(unsigned bindings, const char *name);

// Check whether a binding has exactly the shape (name value).
bool let_binding_has_value(unsigned binding);
// Split a valid let binding list ((var init) ...) into fresh lists of its
// variables and of its inits. The caller roots *vars and *inits.
unsigned let_bindings_split(unsigned bindings, unsigned *vars, unsigned *inits);

// Check whether binding/parameter lists bind the identifier with this atom ID.
bool binding_list_binds_id(unsigned binding_list, int64_t id);
bool lambda_params_bind_id(unsigned params, int64_t id);
bool atom_list_contains_id(unsigned list, int64_t id);
bool syntax_is_ellipsis(unsigned x, int64_t ellipsis_id);
bool syntax_is_underscore(unsigned x);
bool is_eof_object(unsigned expr);
bool syntax_rules_form_like(unsigned expr);
bool assoc_list_has_atom_key_id(unsigned assoc_list, int64_t id);
bool feature_id_available(int64_t id);
bool cond_expand_requirement_satisfied(unsigned requirement);

// Validate cond clause syntax.
bool cond_clauses_valid(unsigned clauses, const char *name, unsigned env);

// Find last cons cell in a proper list (returns 0 for empty list)
static inline unsigned list_last(unsigned lst)
{
    if (!lst)
        return 0;
    while (cdr(lst))
        lst = cdr(lst);
    return lst;
}

// Check argument count

// Append element to list being built (modifies head/tail pointers)
unsigned list_copy(unsigned list);
void list_append(unsigned *head, unsigned *tail, unsigned elem);
bool list_append_copy(unsigned *head, unsigned *tail, unsigned list,
                      const char *name);

// Overflow-checked array allocation helpers.
void *checked_malloc_array(unsigned count, size_t elem_size);
void *checked_calloc_array(unsigned count, size_t elem_size);
void *checked_realloc_array(void *ptr, unsigned count, size_t elem_size);
void *checked_malloc_size(size_t size);
void *checked_realloc_size(void *ptr, size_t size);
void *checked_malloc_flex(size_t base_size, size_t count, size_t elem_size);
char *checked_string_copy_len(const char *s, size_t len);
char *checked_string_copy(const char *s);
bool checked_array_size(unsigned count, size_t elem_size, size_t *size_out);
bool checked_add_size(size_t a, size_t b, size_t *out);
bool checked_flex_size(size_t base_size, size_t count, size_t elem_size,
                       size_t *size_out);

void file_port_register(file_port *port);
void file_port_unregister(file_port *port);
void file_port_detach(file_port *port);
bool file_port_is_registered(const file_port *port);
bool file_port_is_binary_file(FILE *file);
file_port *file_port_for_file(FILE *file);
bool file_port_stream_flushes_each_write(FILE *file);
bool file_output_flushes_each_write(FILE *file);
void flush_console_before_stderr(void);
void string_port_register(string_port *port);
void string_port_unregister(string_port *port);
bool string_port_is_registered(const string_port *port);
void hash_table_register(hash_table_data *table);
void hash_table_unregister(hash_table_data *table);
bool hash_table_is_registered(const hash_table_data *table);
void bignum_register(bignum *bn);
void bignum_unregister(bignum *bn);
bool bignum_is_registered(const bignum *bn);
extern uint64_t string_buffer_epoch;
bool string_buffer_generation(const char *string, uint64_t *generation);
void string_register(char *string);
void string_unregister(char *string);
bool string_is_registered(const char *string);
// Per-buffer cache slot used by utf8.c to remember a string's character count
// and whether it is all ASCII. NULL unless string is the start of a
// registered string buffer. Zero means nothing is cached yet.
unsigned *string_buffer_info_slot(const char *string, uint64_t *generation);
// Replace bytes [at, at + removed) of the registered, mutable string buffer
// string (byte_len bytes long) with inserted bytes, resizing it with realloc
// rather than copying it. Returns the buffer, which may have moved, or NULL
// (leaving string unchanged) if memory is exhausted. The buffer keeps its
// registry node, and so its info slot, which the caller must keep accurate,
// but gets a new generation.
char *string_buffer_splice(char *string, size_t byte_len, size_t at,
                           size_t removed, const char *bytes,
                           size_t inserted);
void string_view_register(string_view_data *view);
void string_view_unregister(string_view_data *view);
bool string_view_is_registered(const string_view_data *view);
bool string_cell_is_view(unsigned value);
char *string_cell_data(unsigned value);
bool string_cell_is_immutable(unsigned value);
void string_views_refresh(unsigned parent, size_t start, size_t end);
// Propagate an edit that preserves this character's UTF-8 width.
void string_views_replace_char(unsigned parent, size_t index,
                               const char *bytes, size_t width);
void string_mark_immutable(char *string);
bool string_is_immutable(const char *string);
void vector_register(vector_data *vector);
void vector_unregister(vector_data *vector);
bool vector_is_registered(const vector_data *vector);
void bytevec_register(bytevec_data *bytevec);
void bytevec_unregister(bytevec_data *bytevec);
bool bytevec_is_registered(const bytevec_data *bytevec);
unsigned checked_grow_capacity(unsigned cap, size_t elem_size,
                               const char *error_msg);
bool checked_grow_capacity_size(size_t cap, size_t elem_size,
                                size_t *new_cap_out);

// Pack zero, one, or many values using Scheme multiple-value convention.
unsigned values_from_list(unsigned args);
unsigned values_from_argv(unsigned argc, unsigned *argv);

// Deep equality comparison
bool deep_equal(unsigned a, unsigned b);

// ============================================================================
// Garbage Collection
// ============================================================================

// Collect a single cell
unsigned collect(unsigned x);

// Run garbage collection with given root (major GC)
unsigned gc(unsigned root);

// Run minor GC (nursery only) - returns new root
unsigned minor_gc(unsigned root);

// Get current heap usage as percentage (0-100)
int heap_usage_percent(void);

// Run GC only if heap usage exceeds threshold (default 75%)
unsigned maybe_gc(unsigned root, int threshold_percent);

// Set GC root for automatic collection during alloc
void set_alloc_gc_root(unsigned *root);

// Enable VESPER_GC_STRESS=N (collect every N allocations). Called by init_heap.
void init_gc_stress(void);

// Record that cell now owns a malloc'd payload: a bignum, string, vector,
// record, record type, bytevector, hash table, port or VM continuation (the
// types free_external_cell_data frees). Call it once the cell's type and
// payload are set, from every constructor of those types and wherever a cell
// takes over a payload. The collectors free dead cells' payloads from these
// records instead of visiting every dead cell, so a cell never noted leaks its
// payload; VESPER_GC_VERIFY=1 catches one at the next collection.
void gc_note_external(unsigned cell);

// VESPER_GC_VERIFY at run time, for tests.
void gc_set_verify_external(bool enabled);

// Behave as if a list had failed to grow: the collectors sweep every cell
// until a major collection rebuilds the lists. For tests.
void gc_lose_external_tracking(void);

// Entries on the young list (cells noted since the last collection) or the
// old list (old-generation cells owning a payload), for tests.
unsigned gc_tracked_external_count(bool young);

// Write barrier: call when setting car/cdr/vector element of an old-gen cell
// to a nursery value. This adds the cell to the remembered set. Only a
// pointer from the old generation (between mmin and nursery_start) into the
// nursery (between nursery_start and nursery_ptr) matters.
void write_barrier_mark(unsigned target);
static inline void write_barrier(unsigned target, unsigned value)
{
    if (value >= ctx.nursery_start && value < ctx.nursery_ptr &&
        target < ctx.nursery_start && target >= ctx.mmin)
        write_barrier_mark(target);
}

// Collect a nursery cell to old generation. Used by root providers during minor
// GC; callers outside the collector should normally use gc()/minor_gc().
unsigned collect_to_old(unsigned x);

static inline void cell_set_car(unsigned cell, unsigned value)
{
    write_barrier(cell, value);
    CELL_CAR(cell) = value;
}

static inline void cell_set_cdr(unsigned cell, unsigned value)
{
    write_barrier(cell, value);
    CELL_CDR(cell) = value;
}

static inline void vector_set_elem(unsigned vec, unsigned idx, unsigned value)
{
    write_barrier(vec, value);
    vector_data_ptr(vec)[idx] = value;
}

static inline void vector_fill_range(unsigned vec, unsigned start,
                                     unsigned end, unsigned value)
{
    if (start == end)
        return;
    unsigned *data = vector_data_ptr(vec);
    // The remembered set tracks the vector cell, not individual elements.
    write_barrier(vec, value);
    for (unsigned i = start; i < end; i++)
        data[i] = value; // lint-gc: ok the entire vector was marked above
}

// Check if a cell is in the nursery
static inline bool is_in_nursery(unsigned x)
{
    return x >= ctx.nursery_start && x < ctx.nursery_start + NURSERY_SIZE;
}

// Check if a cell is in old generation (current semispace, before nursery)
static inline bool is_in_old_gen(unsigned x)
{
    return x >= ctx.mmin && x < ctx.nursery_start;
}

// Shadow stack for protecting local C variables during nested allocations.
// Use gc_protect before a sequence of allocations that depend on local vars,
// then gc_unprotect when done. This ensures GC updates the variables in place.
// (gc_protect, gc_unprotect, gc_mark and gc_release are defined above.)

// Helper macro for scope-based GC protection:
//   GC_PROTECTED { gc_protect(&a); gc_protect(&b); ... allocations ... }
// Automatically releases all protected vars when scope exits.
#define GC_PROTECTED                                                           \
    for (int _gc_mark = gc_mark(), _gc_once = 1; _gc_once;                     \
         gc_release(_gc_mark), _gc_once = 0)

// ============================================================================
// RAII-style GC Protection Macros
// ============================================================================

// Cleanup function for __attribute__((cleanup))
static inline void gc_release_ptr(int *mark)
{
    gc_release(*mark);
}

// Helper macros for unique variable names
#define GC_CONCAT_(a, b) a##b
#define GC_CONCAT(a, b) GC_CONCAT_(a, b)
#define GC_UNIQUE_VAR GC_CONCAT(_gc_guard_, __LINE__)

// GC_GUARD: RAII-style protection using cleanup attribute
// Automatically releases all protected vars when the variable goes out of scope.
// Usage:
//   GC_GUARD;           // Place at start of scope
//   gc_protect(&a);
//   gc_protect(&b);
//   ... allocations ...
//   // Automatically released when scope exits (including early returns!)
#define GC_GUARD                                                               \
    __attribute__((cleanup(gc_release_ptr))) int GC_UNIQUE_VAR = gc_mark()

// Convenience macros for protecting multiple values at once
// Usage: GC_PROTECT2(&a, &b);  // Protects both, use GC_GUARD for auto-release

static inline void gc_protect2(unsigned *a, unsigned *b)
{
    gc_protect(a);
    gc_protect(b);
}

static inline void gc_protect3(unsigned *a, unsigned *b, unsigned *c)
{
    gc_protect(a);
    gc_protect(b);
    gc_protect(c);
}

static inline void gc_protect4(unsigned *a, unsigned *b, unsigned *c,
                               unsigned *d)
{
    gc_protect(a);
    gc_protect(b);
    gc_protect(c);
    gc_protect(d);
}

#define GC_PROTECT2(a, b) gc_protect2(a, b)
#define GC_PROTECT3(a, b, c) gc_protect3(a, b, c)
#define GC_PROTECT4(a, b, c, d) gc_protect4(a, b, c, d)

// Combined RAII + multi-protect: protect multiple values with automatic cleanup
// Usage:
//   {
//       GC_PROTECT_GUARD2(&a, &b);
//       ... allocations that may trigger GC ...
//   } // a and b automatically unprotected here
#define GC_PROTECT_GUARD GC_GUARD

#define GC_PROTECT_GUARD2(a, b)                                                \
    GC_GUARD;                                                                  \
    gc_protect2(a, b)

#define GC_PROTECT_GUARD3(a, b, c)                                             \
    GC_GUARD;                                                                  \
    gc_protect3(a, b, c)

#define GC_PROTECT_GUARD4(a, b, c, d)                                          \
    GC_GUARD;                                                                  \
    gc_protect4(a, b, c, d)

// ============================================================================
// Initialization
// ============================================================================

// Initialize the heap (must be called before any other context functions)
void init_heap(void);

// Initialize cached keyword IDs
void init_keywords(void);

// ============================================================================
// C Stack Headroom
// ============================================================================

// Record the extent of the calling thread's C stack. main calls this first
// thing; c_stack_exhausted calls it itself if nothing has yet.
void c_stack_guard_init(void);

// True once the C stack is so deep that a recursive walk over a program
// (the bytecode compiler, the reader) must stop and report "Aborting!:
// maximum recursion depth exceeded" rather than overflow it. A safety margin
// is kept below the limit for the work done between checks.
bool c_stack_exhausted(void);

#endif // CONTEXT_H
