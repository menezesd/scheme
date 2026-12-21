/**
 * @file writer.c
 * @brief S-expression printer with cycle detection
 *
 * This file implements the Scheme writer, converting internal cell
 * representations back to readable text. Features:
 *
 * ## Output Modes
 * - write: Machine-readable output (strings quoted, chars as #\x)
 * - display: Human-readable output (strings unquoted, chars as themselves)
 *
 * ## Cycle Detection
 * Handles cyclic data structures using datum labels (#n= and #n#):
 * 1. First pass: Traverse structure, mark cells visited multiple times
 * 2. Second pass: Print with labels for shared/cyclic references
 *
 * Uses hash table for O(1) average lookup instead of O(n) linear search.
 *
 * ## Numeric Formatting
 * - Integers: Decimal notation
 * - Bignums: Arbitrary precision decimal
 * - Rationals: n/d notation
 * - Inexact: Standard floating point
 * - Complex: a+bi or a-bi notation
 */

#include "writer.h"
#include "bignum.h"
#include "bytecode.h"
#include "context.h"
#include "primitive_table.h"
#include "reader.h"
#include "utf8.h"
#include <inttypes.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>

// ============================================================================
// Number Formatting
// ============================================================================

void format_double_repr(char *buf, size_t size, double d)
{
    if (isnan(d)) {
        snprintf(buf, size, "+nan.0");
        return;
    }
    if (isinf(d)) {
        snprintf(buf, size, d < 0 ? "-inf.0" : "+inf.0");
        return;
    }
    if (d == 0) {
        snprintf(buf, size, signbit(d) ? "-0.0" : "0.0");
        return;
    }
    // Shortest digit count that round-trips through the reader. Round-trip
    // is monotonic in the precision, so bisect rather than trying each.
    char sci[40];
    int lo = 1, hi = 17;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        snprintf(sci, sizeof(sci), "%.*e", mid - 1, d);
        if (strtod(sci, NULL) == d)
            hi = mid;
        else
            lo = mid + 1;
    }
    snprintf(sci, sizeof(sci), "%.*e", lo - 1, d);
    // sci is [-]D[.DDD]e[+-]XX: pull out the digits and the exponent.
    char digits[24];
    int n = 0;
    const char *p = sci;
    bool neg = *p == '-';
    if (neg)
        p++;
    for (; *p && *p != 'e'; p++)
        if (*p != '.')
            digits[n++] = *p;
    digits[n] = '\0';
    while (n > 1 && digits[n - 1] == '0')
        digits[--n] = '\0';
    int e = atoi(p + 1);
    // MIT's layout: positional while the result stays within 17 digits of
    // the point (and below 1e18), scientific otherwise.
    char out[96];
    size_t pos = 0;
    if (neg)
        out[pos++] = '-';
    if (e >= 0 && e <= 17) {
        if (n > e + 1) {
            memcpy(out + pos, digits, (size_t)e + 1);
            pos += (size_t)e + 1;
            out[pos++] = '.';
            memcpy(out + pos, digits + e + 1, (size_t)(n - e - 1));
            pos += (size_t)(n - e - 1);
        } else {
            memcpy(out + pos, digits, (size_t)n);
            pos += (size_t)n;
            for (int i = n; i < e + 1; i++)
                out[pos++] = '0';
            out[pos++] = '.';
            out[pos++] = '0';
        }
    } else if (e < 0 && n - e - 1 <= 17) {
        out[pos++] = '0';
        out[pos++] = '.';
        for (int i = 0; i < -e - 1; i++)
            out[pos++] = '0';
        memcpy(out + pos, digits, (size_t)n);
        pos += (size_t)n;
    } else {
        out[pos++] = digits[0];
        if (n > 1) {
            out[pos++] = '.';
            memcpy(out + pos, digits + 1, (size_t)n - 1);
            pos += (size_t)n - 1;
        }
        pos += (size_t)snprintf(out + pos, sizeof(out) - pos, "e%d", e);
    }
    out[pos] = '\0';
    snprintf(buf, size, "%s", out);
}

void format_object_repr(char *buf, size_t size, unsigned obj)
{
    char *mem_buf = NULL;
    size_t mem_len = 0;
    FILE *mem = open_memstream(&mem_buf, &mem_len);
    if (!mem) {
        snprintf(buf, size, "?");
        return;
    }
    // write labels cycles, so a circular list prints as #0=(1 2 . #0#).
    bool ok = write_obj_port_checked(obj, mem);
    fclose(mem);
    if (!ok || !mem_buf)
        snprintf(buf, size, "%s", "#[object]");
    else
        snprintf(buf, size, "%s", mem_buf);
    free(mem_buf);
}

static const char *ordinal_word(unsigned n)
{
    static const char *const words[] = {
        "an", "first", "second", "third", "fourth", "fifth",
        "sixth", "seventh", "eighth", "ninth", "tenth"};
    return n <= 10 ? words[n] : "an";
}

static void format_bad_argument_message(char *buf, size_t size, unsigned obj,
                                        unsigned argpos, const char *who,
                                        const char *complaint)
{
    char repr[160];
    format_object_repr(repr, sizeof(repr), obj);
    if (argpos >= 1 && argpos <= 10)
        snprintf(buf, size, "The object %s, passed as the %s argument to %s, is not %s.",
                 repr, ordinal_word(argpos), who, complaint);
    else
        snprintf(buf, size, "The object %s, passed as an argument to %s, is not %s.",
                 repr, who, complaint);
}

void format_wrong_type_message(char *buf, size_t size, unsigned obj,
                               unsigned argpos, const char *who)
{
    format_bad_argument_message(buf, size, obj, argpos, who,
                                "the correct type");
}

void format_bad_range_message(char *buf, size_t size, unsigned obj,
                              unsigned argpos, const char *who)
{
    format_bad_argument_message(buf, size, obj, argpos, who,
                                "in the correct range");
}

void error_wrong_type(unsigned obj, unsigned argpos, const char *who)
{
    char buf[sizeof(ctx.last_error)];
    format_wrong_type_message(buf, sizeof(buf), obj, argpos, who);
    show_error("%s", buf);
}

void error_bad_range(unsigned obj, unsigned argpos, const char *who)
{
    char buf[sizeof(ctx.last_error)];
    format_bad_range_message(buf, sizeof(buf), obj, argpos, who);
    show_error("%s", buf);
}

void error_division_by_zero(const char *who)
{
    if (strcmp(who, "quotient") == 0) {
        error_bad_range_int(0, 2, "integer-quotient");
    } else if (strcmp(who, "remainder") == 0 || strcmp(who, "modulo") == 0) {
        error_bad_range_int(0, 2, "integer-remainder");
    } else {
        show_error("Division by zero signalled by %s.", who);
    }
}

void error_not_real(unsigned obj, const char *who)
{
    char buf[sizeof(ctx.last_error)];
    format_bad_argument_message(buf, sizeof(buf), obj, 0, who,
                                "a real number");
    show_error("%s", buf);
}

void error_not_integer(unsigned obj, const char *who)
{
    char buf[sizeof(ctx.last_error)];
    format_bad_argument_message(buf, sizeof(buf), obj, 0, who, "an integer");
    show_error("%s", buf);
}

void error_bad_range_int(int64_t value, unsigned argpos, const char *who)
{
    char buf[sizeof(ctx.last_error)];
    if (argpos >= 1 && argpos <= 10)
        snprintf(buf, sizeof(buf),
                 "The object %lld, passed as the %s argument to %s, is not "
                 "in the correct range.",
                 (long long)value, ordinal_word(argpos), who);
    else
        snprintf(buf, sizeof(buf),
                 "The object %lld, passed as an argument to %s, is not in "
                 "the correct range.",
                 (long long)value, who);
    show_error("%s", buf);
}

// ============================================================================
// Type Names for Error Messages
// ============================================================================

const char *type_name(unsigned cell)
{
    if (IS_FIXNUM(cell))
        return "integer";
    if (cell == 0)
        return "()";
    if (!IS_CELL(cell))
        return "invalid-value";
    switch (CELL_TYPE(cell)) {
    case BT_FREE:
        return "free-cell";
    case BT_ATOM:
        return IS_BOOLEAN(cell) ? "boolean" : "symbol";
    case BT_NUM:
        return "integer";
    case BT_BIGNUM:
        return "bignum";
    case BT_INEXACT:
        return "float";
    case BT_RATIONAL:
        return "rational";
    case BT_COMPLEX:
        return "complex";
    case BT_STRING:
        return "string";
    case BT_CHAR:
        return "character";
    case BT_VECTOR:
        return "vector";
    case BT_BYTEVEC:
        return "bytevector";
    case BT_HASHTABLE:
        return "hash-table";
    case BT_RECORD: {
        unsigned rtd = record_rtd(cell);
        return rtd ? record_type_name_string(rtd) : "record";
    }
    case BT_RECORD_TYPE:
        return "record-type";
    case BT_CONS:
        return "pair";
    case BT_FUNCTION:
        return "procedure";
    case BT_MACRO:
        return "macro";
    case BT_SYNTAX:
        return "syntax-transformer";
    case BT_CONT:
        return "continuation";
    case BT_INPORT:
        return "input-port";
    case BT_OUTPORT:
        return "output-port";
    case BT_STRINPORT:
        return "string-input-port";
    case BT_STROUTPORT:
        return "string-output-port";
    case BT_MULTIVAL:
        return "multiple-values";
    case BT_BUILTIN:
        return "primitive";
    case BT_EOF:
        return "eof-object";
    case BT_UNASSIGNED:
        return "unassigned";
    case BT_UNSPECIFIC:
        return "unspecific";
    case BT_DEFAULT_OBJECT:
        return "default-object";
    case BT_LAMBDA_MARKER:
        return "lambda-list-marker";
    case BT_CLOSURE:
        return "bytecode-closure";
    case BT_VMCLOSURE:
        return "procedure";
    case BT_VMCONT:
        return "vm-continuation";
    case BT_COMPILED_PATTERN:
        return "compiled-pattern";
    case BT_BROKENHEART:
        return "broken-heart";
    default:
        return "unknown";
    }
}

// ============================================================================
// Records
// ============================================================================

// A promise's state is (#t . value), (#f . thunk) or ('forward . state), see
// stdlib.scm. True, with *value set, if the promise has been forced.
static bool promise_forced_value(unsigned promise, unsigned *value)
{
    // The registered type is the stdlib's, but nothing forces it to have
    // the field.
    if (vector_len(promise) <= RECORD_FIELDS_START)
        return false;
    unsigned state = vector_data_ptr(promise)[RECORD_FIELDS_START];
    unsigned forward = (unsigned)intern("forward");
    // force shortens these chains as it walks them; the bound only keeps a
    // corrupted one from hanging the printer.
    for (unsigned hops = 0; IS_PAIR(state) && hops < 1000000; hops++) {
        unsigned tag = car(state);
        if (IS_ATOM(tag) && (unsigned)CELL_ID(tag) == forward) {
            state = cdr(state);
            continue;
        }
        if (tag != ctx.atom_true)
            return false;
        *value = cdr(state);
        return true;
    }
    return false;
}

// MIT writes a pair whose cdr is a promise as a stream, {a b ...}.
static bool is_stream_pair(unsigned s)
{
    return IS_PAIR(s) && record_is_builtin(cdr(s), BRT_PROMISE);
}

// The printed form of a record type's name: MIT drops the brackets of the
// conventional <name>.
static void write_record_type_name(FILE *fp, unsigned rtd)
{
    const char *name = record_type_name_string(rtd);
    size_t len = strlen(name);
    if (len > 2 && name[0] == '<' && name[len - 1] == '>')
        fprintf(fp, "%.*s", (int)(len - 2), name + 1);
    else
        fprintf(fp, "%s", name);
}

// MIT's condition-type names for the kinds of error object.
static const char *condition_type_name(unsigned condition)
{
    unsigned kind = vector_len(condition) > RECORD_FIELDS_START
                        ? vector_data_ptr(condition)[RECORD_FIELDS_START]
                        : 0;
    if (!atom_is_valid(kind))
        return "simple-error";
    const char *name = ctx.atom_table[CELL_ID(kind)];
    if (strcmp(name, "error") == 0)
        return "simple-error";
    if (strcmp(name, "file") == 0)
        return "file-error";
    if (strcmp(name, "read") == 0)
        return "read-error";
    return name;
}

// ============================================================================
// Cycle Detection Hash Table
// ============================================================================

#define VISITED_INITIAL_CAP 8192
#define VISITED_EMPTY 0 // 0 is never a valid cell (represents nil)

typedef struct {
    unsigned cell; // Cell address (0 = empty slot)
    int label;     // -1 = visited once, >= 0 = assigned label
    bool printed;  // true if we've printed #n= prefix
    bool active;   // on the current marking path (cycles-only mode),
                   // or being printed by the simple writer
} visited_entry;

static visited_entry *visited_table;
static size_t visited_cap;
static int next_label = 0;
static size_t visited_count;
// Slots filled by the first few insertions. A write that visits only a
// handful of cells then clears just those, rather than the whole table:
// resetting 8192 entries made every write of a small object cost ~100KB of
// memset. A table that has outgrown the log is cleared wholesale.
#define VISITED_LOG_LEN 64
static size_t visited_log[VISITED_LOG_LEN];
static bool writer_emit_shared_labels = true;
static bool writer_error = false;

// Hash function - good distribution for cell addresses
static inline unsigned hash_cell(unsigned cell)
{
    unsigned h = cell;
    h ^= h >> 16;
    h *= 0x85ebca6b;
    h ^= h >> 13;
    h *= 0xc2b2ae35;
    h ^= h >> 16;
    return h;
}

static bool resize_visited_table(size_t new_cap)
{
    size_t size;
    if (!checked_flex_size(0, new_cap, sizeof(*visited_table), &size))
        return false;
    visited_entry *new_table = calloc(1, size);
    if (!new_table)
        return false;

    for (size_t i = 0; i < visited_cap; i++) {
        if (visited_table[i].cell == VISITED_EMPTY)
            continue;
        size_t idx = (size_t)hash_cell(visited_table[i].cell) & (new_cap - 1);
        while (new_table[idx].cell != VISITED_EMPTY)
            idx = (idx + 1) & (new_cap - 1);
        new_table[idx] = visited_table[i];
    }

    free(visited_table);
    visited_table = new_table;
    visited_cap = new_cap;
    return true;
}

static bool ensure_visited_capacity(void)
{
    if (visited_cap != 0 && visited_count < visited_cap - visited_cap / 4)
        return true;

    size_t new_cap = VISITED_INITIAL_CAP;
    if (visited_cap != 0 &&
        !checked_grow_capacity_size(visited_cap, sizeof(*visited_table),
                                    &new_cap))
        return false;
    return resize_visited_table(new_cap);
}

static bool reset_visited(void)
{
    // One huge write must not make every later write pay to clear a huge
    // table; drop back to the initial size instead.
    if (visited_cap > VISITED_INITIAL_CAP) {
        free(visited_table);
        visited_table = NULL;
        visited_cap = 0;
        visited_count = 0;
    }
    if (!ensure_visited_capacity())
        return false;
    if (visited_count <= VISITED_LOG_LEN) {
        for (size_t i = 0; i < visited_count; i++)
            memset(&visited_table[visited_log[i]], 0, sizeof(*visited_table));
    } else {
        memset(visited_table, 0, visited_cap * sizeof(*visited_table));
    }
    next_label = 0;
    visited_count = 0;
    return true;
}

// Find entry in hash table, returns pointer or NULL if not found
static visited_entry *find_visited(unsigned cell)
{
    if (!visited_table)
        return NULL;
    size_t idx = (size_t)hash_cell(cell) & (visited_cap - 1);
    for (size_t i = 0; i < visited_cap; i++) {
        size_t probe = (idx + i) & (visited_cap - 1);
        if (visited_table[probe].cell == VISITED_EMPTY)
            return NULL; // Empty slot = not found
        if (visited_table[probe].cell == cell)
            return &visited_table[probe];
    }
    return NULL; // Table full (shouldn't happen)
}

// Insert new entry into hash table, returns pointer to entry
static visited_entry *insert_visited(unsigned cell)
{
    if (!ensure_visited_capacity()) {
        show_error("writer: structure too large");
        writer_error = true;
        return NULL;
    }

    size_t idx = (size_t)hash_cell(cell) & (visited_cap - 1);
    for (size_t i = 0; i < visited_cap; i++) {
        size_t probe = (idx + i) & (visited_cap - 1);
        if (visited_table[probe].cell == VISITED_EMPTY) {
            visited_table[probe].cell = cell;
            visited_table[probe].label = -1;
            visited_table[probe].printed = false;
            visited_table[probe].active = false;
            if (visited_count < VISITED_LOG_LEN)
                visited_log[visited_count] = probe;
            visited_count++;
            return &visited_table[probe];
        }
    }
    show_error("writer: structure too large");
    writer_error = true;
    return NULL;
}

static bool active_cell_push(unsigned **cells, size_t *len, size_t *cap,
                             unsigned cell)
{
    if (*len == *cap) {
        size_t new_cap;
        if (*cap == 0) {
            new_cap = 64;
        } else if (!checked_grow_capacity_size(*cap, sizeof(**cells),
                                                &new_cap)) {
            return false;
        }
        size_t size;
        if (!checked_flex_size(0, new_cap, sizeof(**cells), &size))
            return false;
        unsigned *new_cells = checked_realloc_size(*cells, size);
        if (!new_cells)
            return false;
        *cells = new_cells;
        *cap = new_cap;
    }
    (*cells)[(*len)++] = cell;
    return true;
}

// First pass: mark all cells that are visited more than once
// Car/vector traversal recurses on the C stack, and data built
// programmatically (unlike reader input) has no depth bound - fail cleanly
// instead of overflowing the stack. The C stack guard covers builds whose
// frames are too large for this many levels (the sanitizers').
#define WRITER_MAX_DEPTH 10000
static int writer_depth = 0;

static void mark_shared_inner(unsigned s);

static void mark_shared(unsigned s)
{
    if (writer_depth >= WRITER_MAX_DEPTH || c_stack_exhausted()) {
        if (!writer_error)
            show_error("write: nesting too deep");
        writer_error = true;
        return;
    }
    writer_depth++;
    mark_shared_inner(s);
    writer_depth--;
}

// write and display label only cells that are part of a cycle (R7RS: "Datum
// labels must not be used if there are no cycles"); write-shared labels
// every pair and vector that occurs more than once.
static bool writer_label_cycles_only = false;

// Cells on the current marking path, for cycles-only mode. A revisit of a
// cell that is still on the path closes a cycle; a revisit of a finished cell
// is plain sharing. Every cycle contains such a back edge, so labeling its
// target is enough for the printer to terminate.
static unsigned *mark_path = NULL;
static size_t mark_path_len = 0, mark_path_cap = 0;

static void mark_shared_inner(unsigned s)
{
    // Follow the cdr spine iteratively.  This keeps large flat lists from
    // consuming C stack space while nested cars and vectors retain the normal
    // recursive traversal.
    size_t path_base = mark_path_len;
    for (;;) {
        if (writer_error || s == 0 || s == TOK_ERROR || IS_FIXNUM(s) ||
            !IS_CELL(s) || is_bytecode_closure_object(s))
            break;

        // Only track cons cells and vectors (things that can have sharing),
        // and forced promises, which print their value.
        enum lisp_type type = CELL_TYPE(s);
        unsigned promise_value = 0;
        bool is_promise = type == BT_RECORD &&
                          record_is_builtin(s, BRT_PROMISE) &&
                          promise_forced_value(s, &promise_value);
        if (type != BT_CONS && type != BT_VECTOR && !is_promise)
            break;

        visited_entry *entry = find_visited(s);
        if (entry) {
            // Seen before - assign a label if not already assigned.
            if (entry->label < 0 &&
                (!writer_label_cycles_only || entry->active))
                entry->label = next_label++;
            break;
        }

        // First visit - add to hash table.
        entry = insert_visited(s);
        if (!entry)
            break;
        if (writer_label_cycles_only) {
            if (!active_cell_push(&mark_path, &mark_path_len, &mark_path_cap,
                                  s)) {
                show_error("write: out of memory");
                writer_error = true;
                break;
            }
            entry->active = true;
        }

        if (type == BT_CONS) {
            mark_shared(car(s));
            s = cdr(s);
            continue;
        }
        if (is_promise) {
            s = promise_value;
            continue;
        }

        unsigned len = vector_len(s);
        unsigned *data = vector_data_ptr(s);
        if (len != 0 && !data)
            break;
        for (unsigned i = 0; i < len && !writer_error; i++)
            mark_shared(data[i]);
        break;
    }
    // Leaving this spine: its cells are finished. Re-look-up each entry,
    // since inserts above may have resized the table.
    for (size_t i = path_base; i < mark_path_len; i++) {
        visited_entry *entry = find_visited(mark_path[i]);
        if (entry)
            entry->active = false;
    }
    mark_path_len = path_base;
}

// Forward declaration
static void write_obj_fp(unsigned s, bool with_quotes, FILE *fp);

bool unicode_writes_literally(uint32_t code); // prim_char.c

// Write s between delim characters (" for strings, | for symbols), escaping
// the delimiter, backslash and control characters.
static void write_escaped(FILE *fp, const char *s, char delim)
{
    fputc(delim, fp);
    const unsigned char *start = (const unsigned char *)s;
    const unsigned char *p = start;
    for (; *p; p++) {
        // A non-ASCII character is written as itself when it is graphic or
        // a space separator, as MIT does, and as a hex escape otherwise
        // (C1 controls, format characters, line separators, ...).
        if (*p >= 0x80) {
            size_t width = scheme_utf8_sequence_length(*p);
            size_t offset = 0;
            uint32_t code;
            if (width < 2 ||
                !scheme_utf8_decode_next((const char *)p, width, &offset,
                                         &code, NULL) ||
                unicode_writes_literally(code)) {
                if (width > 1)
                    p += width - 1;
                continue;
            }
            if (p != start)
                fwrite(start, 1, (size_t)(p - start), fp);
            fprintf(fp, "\\x%x;", (unsigned)code);
            p += width - 1;
            start = p + 1;
            continue;
        }
        if (*p >= 0x20 && *p != 0x7f && *p != '\\' &&
            *p != (unsigned char)delim)
            continue;
        if (p != start)
            fwrite(start, 1, (size_t)(p - start), fp);
        switch (*p) {
        case '\\':
            fputs("\\\\", fp);
            break;
        case '\n':
            fputs("\\n", fp);
            break;
        case '\t':
            fputs("\\t", fp);
            break;
        case '\r':
            fputs("\\r", fp);
            break;
        case '\a':
            fputs("\\a", fp);
            break;
        case '\b':
            fputs("\\b", fp);
            break;
        default:
            if (*p == (unsigned char)delim) {
                fputc('\\', fp);
                fputc(delim, fp);
            } else {
                fprintf(fp, "\\x%x;", *p);
            }
            break;
        }
        start = p + 1;
    }
    if (p != start)
        fwrite(start, 1, (size_t)(p - start), fp);
    fputc(delim, fp);
}

// Unicode case folding (defined in prim_char.c, declared in prim_internal.h;
// redeclared here to avoid pulling the whole primitive-internal header)
uint32_t unicode_simple_foldcase(uint32_t code);
bool unicode_is_plain_graphic(uint32_t code);
bool unicode_breaks_bare_symbol(uint32_t code);
bool unicode_full_foldcase(uint32_t code, const uint32_t **mapping,
                           size_t *length);

static bool ascii_digit(char c)
{
    return c >= '0' && c <= '9';
}

static size_t skip_digits(const char *s, size_t i, size_t len)
{
    while (i < len && ascii_digit(s[i]))
        i++;
    return i;
}

// True if s[0..len) is a decimal real in the reader's syntax: an optional
// sign, then digits, digits/digits or a decimal with an optional exponent;
// or a sign and inf.0 or nan.0.
static bool decimal_real_syntax(const char *s, size_t len)
{
    size_t i = 0;
    if (len > 0 && (s[0] == '+' || s[0] == '-')) {
        i = 1;
        if (len == 6 && (strncasecmp(s + 1, "inf.0", 5) == 0 ||
                         strncasecmp(s + 1, "nan.0", 5) == 0))
            return true;
    }
    size_t start = i;
    i = skip_digits(s, i, len);
    size_t int_digits = i - start;
    if (i < len && s[i] == '/') {
        size_t den_start = i + 1;
        i = skip_digits(s, den_start, len);
        return int_digits > 0 && i > den_start && i == len;
    }
    size_t frac_digits = 0;
    if (i < len && s[i] == '.') {
        size_t frac_start = i + 1;
        i = skip_digits(s, frac_start, len);
        frac_digits = i - frac_start;
    }
    if (int_digits + frac_digits == 0)
        return false;
    if (i < len && (s[i] == 'e' || s[i] == 'E')) {
        i++;
        if (i < len && (s[i] == '+' || s[i] == '-'))
            i++;
        size_t exp_start = i;
        i = skip_digits(s, exp_start, len);
        if (i == exp_start)
            return false;
    }
    return i == len;
}

// True if s reads as a decimal number: a real, a polar magnitude@angle, or a
// rectangular complex ending in i. This follows parse_number_string's
// splitting, so a name it accepts is never written bare.
static bool decimal_number_syntax(const char *s)
{
    size_t len = strlen(s);
    const char *at = strchr(s, '@');
    if (at) {
        size_t mag_len = (size_t)(at - s);
        return decimal_real_syntax(s, mag_len) &&
               decimal_real_syntax(at + 1, len - mag_len - 1);
    }
    if (len <= 1 || (s[len - 1] != 'i' && s[len - 1] != 'I'))
        return decimal_real_syntax(s, len);
    size_t separator = 0;
    for (size_t i = 1; i < len - 1; i++) {
        if ((s[i] == '+' || s[i] == '-') && s[i - 1] != 'e' &&
            s[i - 1] != 'E')
            separator = i;
    }
    if (separator ? !decimal_real_syntax(s, separator)
                  : s[0] != '+' && s[0] != '-')
        return false;
    // The imaginary part runs from the separator to the i: a bare sign (+i)
    // or a signed real.
    size_t imag_len = len - 1 - separator;
    return imag_len == 1 || decimal_real_syntax(s + separator, imag_len);
}

// Whether write puts a symbol's name between bars. MIT bars a name that is
// empty or ".", starts with a digit or '#', reads as a number, or contains a
// character that is not a plain constituent: whitespace, a delimiter
// ( ) [ ] { } " ; ' ` , |, a '#' or '\', a control or unassigned character,
// or one that case folding changes. It writes -1+, .a, .. and +1a bare.
static bool symbol_needs_escape(const char *s)
{
    if (!s[0] || strcmp(s, ".") == 0 || ascii_digit(s[0]))
        return true;
    // MIT writes .5a bare, but this reader takes a '.' and a digit as the
    // start of a number, so keep such names readable.
    if (s[0] == '.' && ascii_digit(s[1]))
        return true;
    if ((s[0] == '+' || s[0] == '-') && decimal_number_syntax(s))
        return true;

    size_t len = 0;
    size_t offset = 0;
    while (s[offset]) {
        unsigned char b = (unsigned char)s[offset];
        if (b < 0x80) {
            if ((b >= 'A' && b <= 'Z') || b <= 0x20 || b == 0x7f ||
                b == '"' || b == '\'' || b == '`' || b == ',' || b == '(' ||
                b == ')' || b == ';' || b == '|' || b == '\\' || b == '#' ||
                b == '[' || b == ']' || b == '{' || b == '}')
                return true;
            offset++;
            continue;
        }

        if (!len)
            len = strlen(s);
        uint32_t code;
        if (!scheme_utf8_decode_next(s, len, &offset, &code, NULL))
            return true;
        // U+0080..U+009F are C1 controls.
        if (code < 0xA0 || unicode_breaks_bare_symbol(code))
            return true;
        const uint32_t *mapping;
        size_t map_len;
        if (unicode_full_foldcase(code, &mapping, &map_len)) {
            if (map_len != 1 || mapping[0] != code)
                return true;
        } else if (unicode_simple_foldcase(code) != code) {
            return true;
        }
    }
    return false;
}

static void write_utf8_scalar(FILE *fp, int code)
{
    if (code >= 0 && code < 0x80) {
        fputc(code, fp);
        return;
    }
    char bytes[4];
    size_t len;
    if (scheme_utf8_encode_scalar((uint32_t)code, bytes, &len))
        fwrite(bytes, 1, len, fp);
}

// The #\ notation of the character C, at most CHAR_LITERAL_MAX bytes and
// not NUL-terminated; returns its length.
#define CHAR_LITERAL_MAX 16
static size_t format_character_literal(char buf[CHAR_LITERAL_MAX], int c)
{
    const char *name = NULL;
    switch (c) {
    case '\a':
        name = "alarm";
        break;
    case '\b':
        name = "backspace";
        break;
    case 0x7f:
        name = "delete";
        break;
    case 27:
        name = "escape";
        break;
    case '\n':
        name = "newline";
        break;
    case 0:
        name = "null";
        break;
    case '\r':
        name = "return";
        break;
    case ' ':
        name = "space";
        break;
    case '\t':
        name = "tab";
        break;
    default:
        break;
    }
    buf[0] = '#';
    buf[1] = '\\';
    if (name) {
        size_t len = strlen(name);
        memcpy(buf + 2, name, len);
        return 2 + len;
    }
    if (c > 0x20 && c < 0x7f) {
        buf[2] = (char)c;
        return 3;
    }
    size_t len;
    if (c >= 0x80 && unicode_is_plain_graphic((uint32_t)c) &&
        scheme_utf8_encode_scalar((uint32_t)c, buf + 2, &len))
        return 2 + len;
    char hex[CHAR_LITERAL_MAX];
    int n = snprintf(hex, sizeof(hex), "x%x", (unsigned)c);
    memcpy(buf + 2, hex, (size_t)n);
    return 2 + (size_t)n;
}

static void write_character_literal(FILE *fp, int c)
{
    char buf[CHAR_LITERAL_MAX];
    fwrite(buf, 1, format_character_literal(buf, c), fp);
}

static void write_list_tail_fp(unsigned st, bool with_quotes, FILE *fp)
{
    if (writer_error)
        return;
    if (st == 0)
        return;

    if (writer_emit_shared_labels) {
        unsigned opened_labeled_lists = 0;
        for (;;) {
            if (st == 0)
                break;

            visited_entry *entry = find_visited(st);
            if (entry && entry->label >= 0) {
                if (entry->printed) {
                    fprintf(fp, " . #%d#", entry->label);
                    break;
                }
                if (!IS_PAIR(st) || is_stream_pair(st)) {
                    // Let write_obj_fp emit the "#N=" prefix itself;
                    // marking printed here would make it emit "#N#" instead.
                    // A labeled stream is written as one: (1 . #0={2 ...})
                    fprintf(fp, " . ");
                    write_obj_fp(st, with_quotes, fp);
                    break;
                }
                fprintf(fp, " . #%d=", entry->label);
                entry->printed = true;
                fprintf(fp, "(");
                write_obj_fp(car(st), with_quotes, fp);
                if (writer_error)
                    break;
                opened_labeled_lists++;
                st = cdr(st);
                continue;
            }

            if (!IS_PAIR(st)) {
                fprintf(fp, " . ");
                write_obj_fp(st, with_quotes, fp);
                break;
            }

            fprintf(fp, " ");
            write_obj_fp(car(st), with_quotes, fp);
            if (writer_error)
                break;
            st = cdr(st);
        }
        while (opened_labeled_lists > 0) {
            fprintf(fp, ")");
            opened_labeled_lists--;
        }
        return;
    }

    unsigned *active_cells = NULL;
    size_t active_len = 0, active_cap = 0;
    for (;;) {
        if (st == 0)
            break;
        if (!IS_PAIR(st)) {
            fprintf(fp, " . ");
            write_obj_fp(st, with_quotes, fp);
            break;
        }

        visited_entry *entry = find_visited(st);
        if (entry && entry->active) {
            show_error("write-simple: circular structure");
            writer_error = true;
            break;
        }
        if (!entry)
            entry = insert_visited(st);
        if (!entry) {
            if (!writer_error) {
                show_error("write-simple: structure too large");
                writer_error = true;
            }
            break;
        }
        if (!active_cell_push(&active_cells, &active_len, &active_cap, st)) {
            show_error("write-simple: out of memory");
            writer_error = true;
            break;
        }
        entry->active = true;
        fprintf(fp, " ");
        write_obj_fp(car(st), with_quotes, fp);
        if (writer_error)
            break;
        st = cdr(st);
    }
    for (size_t i = 0; i < active_len; i++) {
        visited_entry *entry = find_visited(active_cells[i]);
        if (entry)
            entry->active = false;
    }
    free(active_cells);
}

// A stream, written as MIT writes one: s is a pair whose cdr is a promise.
//   {0 1 2 ...}    the cdrs are forced as far as 2; the next one is not
//   {1 2}          the last forced promise holds ()
//   {1 . 5}        it holds something other than a pair with a promise cdr
// Elements follow write or display. A promise or pair along the way that
// carries a datum label ends the stream as a dotted tail, #0={1 2 . #0#}, so
// a cyclic stream (which MIT's printer never finishes) terminates; under
// write-simple a cycle is an error.
static void write_stream_fp(unsigned s, bool with_quotes, FILE *fp)
{
    unsigned *active_cells = NULL;
    size_t active_len = 0, active_cap = 0;
    fputc('{', fp);
    write_obj_fp(car(s), with_quotes, fp);
    while (!writer_error) {
        unsigned promise = cdr(s);
        visited_entry *entry =
            writer_emit_shared_labels ? find_visited(promise) : NULL;
        if (entry && entry->label >= 0) {
            fputs(" . ", fp);
            write_obj_fp(promise, with_quotes, fp);
            break;
        }
        unsigned value = 0;
        if (!promise_forced_value(promise, &value)) {
            fputs(" ...", fp);
            break;
        }
        if (value == 0)
            break;
        if (!is_stream_pair(value)) {
            fputs(" . ", fp);
            write_obj_fp(value, with_quotes, fp);
            break;
        }
        entry = find_visited(value);
        if (writer_emit_shared_labels) {
            if (entry && entry->label >= 0) {
                fputs(" . ", fp);
                write_obj_fp(value, with_quotes, fp);
                break;
            }
        } else {
            if (entry && entry->active) {
                show_error("write-simple: circular structure");
                writer_error = true;
                break;
            }
            if (!entry)
                entry = insert_visited(value);
            if (!entry)
                break;
            if (!active_cell_push(&active_cells, &active_len, &active_cap,
                                  value)) {
                show_error("write-simple: out of memory");
                writer_error = true;
                break;
            }
            entry->active = true;
        }
        fputc(' ', fp);
        write_obj_fp(car(value), with_quotes, fp);
        s = value;
    }
    for (size_t i = 0; i < active_len; i++) {
        visited_entry *entry = find_visited(active_cells[i]);
        if (entry)
            entry->active = false;
    }
    free(active_cells);
    fputc('}', fp);
}

// ============================================================================
// Procedures
// ============================================================================

// Procedures print like MIT's, numbered by object hash:
//   #[compound-procedure 12 fact]    a closure, named by its define, letrec
//   #[compound-procedure 13]         binding or named let; else anonymous
//   #[compiled-procedure 17 ("car") car]
//                                    a builtin. MIT's form also gives the
//                                    compiled block's number and offsets,
//                                    ("list" #x10) #xbc, which mean nothing
//                                    here, so the block is named after the
//                                    primitive and the offsets are left out.
//                                    display drops the quotes, as MIT's does.
//   #[continuation 14]

const char *primitive_name(int64_t prim)
{
    if (prim < 0 || prim >= PRIM_COUNT)
        return NULL;
    return primitive_table[prim].name;
}

const char *procedure_name(unsigned proc)
{
    if (is_bytecode_closure_object(proc))
        return code_name(GET_CLOSURE_CODE(proc));
    if (IS_FUNCTION(proc) && IS_PAIR(CELL_CDR(proc))) {
        source_info info;
        if (reader_source_info(CELL_CAR(CELL_CDR(proc)), &info) &&
            info.name >= 0 && (uint64_t)info.name < ctx.atom_table_cap)
            return ctx.atom_table[info.name];
        return NULL;
    }
    if (IS_BUILTIN(proc))
        return primitive_name(CELL_ID(proc));
    return NULL;
}

static void write_procedure(FILE *fp, unsigned s, bool with_quotes)
{
    unsigned number = object_hash_number(s);
    if (IS_BUILTIN(s)) {
        const char *name = primitive_name(CELL_ID(s));
        if (!name)
            name = "primitive";
        if (with_quotes)
            fprintf(fp, "#[compiled-procedure %u (\"%s\") %s]", number, name,
                    name);
        else
            fprintf(fp, "#[compiled-procedure %u (%s) %s]", number, name,
                    name);
        return;
    }
    const char *name = procedure_name(s);
    // call/cc's dynamic-wind wrapper around the raw continuation
    if (name && strcmp(name, "%continuation") == 0)
        fprintf(fp, "#[continuation %u]", number);
    else if (name)
        fprintf(fp, "#[compound-procedure %u %s]", number, name);
    else
        fprintf(fp, "#[compound-procedure %u]", number);
}

static void write_bytevector_literal(FILE *fp, const bytevec_data *bv)
{
    fputs("#u8(", fp);
    if (bytevec_data_well_formed(bv)) {
        char buffer[256];
        size_t used = 0;
        for (unsigned i = 0; i < bv->len; i++) {
            if (used + 4 > sizeof(buffer)) {
                fwrite(buffer, 1, used, fp);
                used = 0;
            }
            if (i)
                buffer[used++] = ' ';
            unsigned value = bv->data[i];
            if (value >= 100)
                buffer[used++] = (char)('0' + value / 100);
            if (value >= 10)
                buffer[used++] = (char)('0' + value / 10 % 10);
            buffer[used++] = (char)('0' + value % 10);
        }
        if (used)
            fwrite(buffer, 1, used, fp);
    }
    fputc(')', fp);
}

static void write_obj_fp_inner(unsigned s, bool with_quotes, FILE *fp);

static void write_obj_fp(unsigned s, bool with_quotes, FILE *fp)
{
    if (writer_depth >= WRITER_MAX_DEPTH || c_stack_exhausted()) {
        if (!writer_error)
            show_error("write: nesting too deep");
        writer_error = true;
        return;
    }
    writer_depth++;
    write_obj_fp_inner(s, with_quotes, fp);
    writer_depth--;
}

static void write_obj_fp_inner(unsigned s, bool with_quotes, FILE *fp)
{
    if (writer_error)
        return;
    if (s == 0) {
        fprintf(fp, "()");
        return;
    }
    if (s == TOK_ERROR) {
        fprintf(fp, "[ERROR]");
        return;
    }
    if (IS_FIXNUM(s)) {
        fprintf(fp, "%" PRId64, (int64_t)FIXNUM_VALUE(s));
        return;
    }
    if (!IS_CELL(s)) {
        fprintf(fp, "[invalid-value]");
        return;
    }
    if (is_bytecode_closure_object(s)) {
        write_procedure(fp, s, with_quotes);
        return;
    }

    enum lisp_type type = CELL_TYPE(s);
    bool simple_tracking = false;
    visited_entry *simple_entry = NULL;
    if (!writer_emit_shared_labels &&
        (type == BT_CONS || type == BT_VECTOR ||
         (type == BT_RECORD && record_is_builtin(s, BRT_PROMISE)))) {
        simple_entry = find_visited(s);
        if (simple_entry && simple_entry->active) {
            show_error("write-simple: circular structure");
            writer_error = true;
            return;
        }
        if (!simple_entry)
            simple_entry = insert_visited(s);
        if (!simple_entry) {
            show_error("write-simple: structure too large");
            writer_error = true;
            return;
        }
        simple_entry->active = true;
        simple_tracking = true;
    }

    // Check for shared/circular structure
    visited_entry *entry = writer_emit_shared_labels ? find_visited(s) : NULL;
    if (entry && entry->label >= 0) {
        if (entry->printed) {
            // Already printed - use reference
            fprintf(fp, "#%d#", entry->label);
            return;
        }
        // First print - mark as printed and add label prefix
        entry->printed = true;
        fprintf(fp, "#%d=", entry->label);
    }

    switch (type) {
    case BT_ATOM:
        // Print #t and #f for boolean atoms
        if (s == ctx.atom_true) {
            fprintf(fp, "#t");
        } else if (s == ctx.atom_false) {
            fprintf(fp, "#f");
        } else if (!atom_is_valid(s)) {
            fprintf(fp, "[invalid-symbol]");
        } else {
            const char *name = ctx.atom_table[CELL_ID(s)];
            // An uninterned symbol (string->uninterned-symbol, gensym) is
            // written as MIT writes one, so it cannot pass for the interned
            // symbol of its name: #[uninterned-symbol 12 g7], the name in
            // write's syntax even under display. The macro expander's own
            // ##-prefixed aliases and markers keep their bare names.
            bool uninterned = atom_is_uninterned(s) &&
                              strncmp(name, "##", 2) != 0;
            if (uninterned)
                fprintf(fp, "#[uninterned-symbol %u ", object_hash_number(s));
            // R7RS display: "Symbols are not escaped."
            if ((with_quotes || uninterned) && symbol_needs_escape(name))
                write_escaped(fp, name, '|');
            else
                fprintf(fp, "%s", name);
            if (uninterned)
                fputc(']', fp);
        }
        break;
    case BT_NUM:
        fprintf(fp, "%" PRId64, CELL_ID(s));
        break;
    case BT_BIGNUM: {
        bignum *bn = get_bignum(s);
        if (bn) {
            char *str = bn_to_string(bn, 10);
            if (str) {
                fprintf(fp, "%s", str);
                free(str);
            } else {
                fprintf(fp, "[bignum]");
            }
        } else {
            fprintf(fp, "[bignum-null]");
        }
        break;
    }
    case BT_INEXACT: {
        union {
            double d;
            int64_t i;
        } u;
        u.i = CELL_ID(s);
        char numbuf[NUMBER_BUF_SIZE];
        format_double_repr(numbuf, sizeof(numbuf), u.d);
        fprintf(fp, "%s", numbuf);
        break;
    }
    case BT_RATIONAL:
        if (!is_numeric(s)) {
            fprintf(fp, "[invalid-number]");
            break;
        }
        write_obj_fp(CELL_CAR(s), with_quotes, fp);
        fprintf(fp, "/");
        write_obj_fp(CELL_CDR(s), with_quotes, fp);
        break;
    case BT_COMPLEX: {
        if (!is_numeric(s)) {
            fprintf(fp, "[invalid-number]");
            break;
        }
        // Like MIT Scheme, omit an exact zero real part and write an exact
        // unit imaginary part as a bare sign: +i, -2i, 3-i. Both forms read
        // back as the same number.
        unsigned real = CELL_CAR(s);
        if (!exact_integer_equals(real, 0))
            write_obj_fp(real, with_quotes, fp);
        unsigned imag = CELL_CDR(s);
        bool needs_plus;
        if (IS_INEXACT(imag)) {
            double value = to_double(imag);
            // Infinities, NaNs, and negative zero already print a sign.
            needs_plus = isfinite(value) && !signbit(value);
        } else {
            // Exact components can overflow or underflow a double, so
            // determine their sign in the exact tower.
            unsigned sign_value = IS_RATIONAL(imag) ? CELL_CAR(imag) : imag;
            needs_plus = !is_negative_number(sign_value);
        }
        if (needs_plus)
            fprintf(fp, "+");
        if (exact_integer_equals(imag, -1))
            fprintf(fp, "-");
        else if (!exact_integer_equals(imag, 1))
            write_obj_fp(imag, with_quotes, fp);
        fprintf(fp, "i");
        break;
    }
    case BT_STRING: {
        char *str = GET_STRING_PTR(s);
        if (!string_is_registered(str)) {
            fprintf(fp, "[invalid-string]");
            break;
        }
        if (with_quotes) {
            write_escaped(fp, str, '"');
        } else {
            fprintf(fp, "%s", str);
        }
        break;
    }
    case BT_CHAR: {
        int c = GET_CHAR_CODE(s);
        if (with_quotes) {
            write_character_literal(fp, c);
        } else {
            write_utf8_scalar(fp, c);
        }
        break;
    }
    case BT_VECTOR: {
        fprintf(fp, "#(");
        unsigned len = vector_len(s);
        unsigned *data = vector_data_ptr(s);
        if (len != 0 && !data) {
            fprintf(fp, ")");
            break;
        }
        for (unsigned i = 0; i < len; i++) {
            if (i > 0)
                fprintf(fp, " ");
            write_obj_fp(data[i], with_quotes, fp);
        }
        fprintf(fp, ")");
        break;
    }
    case BT_BYTEVEC:
        write_bytevector_literal(fp, CELL_PTR(s));
        break;
    case BT_HASHTABLE:
        fprintf(fp, "#[hash-table %u]", object_hash_number(s));
        break;
    // Records print like MIT's: #[point 12], numbered by object hash. The
    // runtime's own record types have the forms MIT gives them.
    case BT_RECORD: {
        unsigned rtd = record_rtd(s);
        if (!rtd) {
            fprintf(fp, "[invalid-record]");
            break;
        }
        unsigned number = object_hash_number(s);
        if (rtd == ctx.builtin_record_types[BRT_PROMISE]) {
            unsigned value = 0;
            if (promise_forced_value(s, &value)) {
                fprintf(fp, "#[promise %u (evaluated) ", number);
                write_obj_fp(value, with_quotes, fp);
                fprintf(fp, "]");
            } else {
                fprintf(fp, "#[promise %u (unevaluated)]", number);
            }
        } else if (rtd == ctx.builtin_record_types[BRT_CONDITION]) {
            const char *name = condition_type_name(s);
            if (with_quotes)
                fprintf(fp, "#[condition %u \"%s\"]", number, name);
            else
                fprintf(fp, "#[condition %u %s]", number, name);
        } else {
            fprintf(fp, "#[");
            write_record_type_name(fp, rtd);
            fprintf(fp, " %u]", number);
        }
        break;
    }
    case BT_RECORD_TYPE:
        if (!record_type_well_formed(s)) {
            fprintf(fp, "[invalid-record-type]");
            break;
        }
        fprintf(fp, "#[record-type %u ", object_hash_number(s));
        write_record_type_name(fp, s);
        fprintf(fp, "]");
        break;
    case BT_CONS:
        if (is_stream_pair(s)) {
            write_stream_fp(s, with_quotes, fp);
            break;
        }
        fprintf(fp, "(");
        write_obj_fp(car(s), with_quotes, fp);
        write_list_tail_fp(cdr(s), with_quotes, fp);
        fprintf(fp, ")");
        break;
    case BT_FREE:
        fprintf(fp, "[NULL]");
        break;
    // Ports print as MIT's do: #[textual-input-port 12 for file: "x"].
    case BT_INPORT:
    case BT_OUTPORT: {
        const file_port *port = CELL_PTR(s);
        bool input = CELL_TYPE(s) == BT_INPORT;
        bool well_formed = file_port_is_registered(port);
        bool console = well_formed && !port->filename &&
                       (port->file == stdin || port->file == stdout ||
                        port->file == stderr);
        fprintf(fp, "#[%s-%s-port %u",
                well_formed && port->binary ? "binary" : "textual",
                console ? "i/o" : input ? "input" : "output",
                object_hash_number(s));
        if (console) {
            fprintf(fp, " for console");
        } else if (well_formed && port->filename) {
            fprintf(fp, " for file: ");
            write_escaped(fp, port->filename, '"');
        }
        fprintf(fp, "]");
        break;
    }
    case BT_STRINPORT:
        fprintf(fp, "#[textual-input-port %u from string]",
                object_hash_number(s));
        break;
    case BT_STROUTPORT:
        fprintf(fp, "#[textual-output-port %u to string]",
                object_hash_number(s));
        break;
    case BT_FUNCTION:
    case BT_BUILTIN:
        write_procedure(fp, s, with_quotes);
        break;
    case BT_MACRO:
        fprintf(fp, "[macro]");
        break;
    case BT_SYNTAX:
        fprintf(fp, "[syntax-transformer]");
        break;
    case BT_CONT:
    case BT_VMCONT:
        fprintf(fp, "#[continuation %u]", object_hash_number(s));
        break;
    case BT_CLOSURE:
        fprintf(fp, "[bytecode-closure]");
        break;
    case BT_COMPILED_PATTERN:
        fprintf(fp, "[compiled-pattern]");
        break;
    case BT_BROKENHEART:
        fprintf(fp, "[broken-heart]");
        break;
    case BT_EOF:
        fprintf(fp, "#!eof");
        break;
    case BT_UNSPECIFIC:
        fprintf(fp, "#!unspecific");
        break;
    case BT_DEFAULT_OBJECT:
        fprintf(fp, "#!default");
        break;
    case BT_LAMBDA_MARKER:
        fprintf(fp, s == CELL_REST_MARKER ? "#!rest" : "#!optional");
        break;
    case BT_UNASSIGNED:
        // Not a value; printed only if a bug lets it escape (or in bytecode
        // listings of letrec placeholders).
        fprintf(fp, "#!unassigned");
        break;
    case BT_MULTIVAL:
        // Multiple values kept as an object (in a data structure, say, or
        // an error message) print as MIT's do. The REPL reports each value
        // itself.
        if (!proper_list_silent(CELL_CAR(s)))
            fprintf(fp, "[invalid-values]");
        else
            fprintf(fp, "#[multi-values %u]", object_hash_number(s));
        break;
    default:
        fprintf(fp, "[???]");
    }

    if (simple_tracking) {
        // Re-look-up: recursion above may have grown the visited table,
        // freeing the array simple_entry pointed into
        visited_entry *cur = find_visited(s);
        if (cur)
            cur->active = false;
    }
}

// Format an atom - the empty list, a boolean, a fixnum, a flonum, a
// character or a symbol written without bars - into BUF exactly as write
// (WITH_QUOTES) or display would print it, without a stream. Returns false,
// leaving the caller to use the full writer, for anything else or when
// CAP is too small. The text is not NUL-terminated and, for display of
// #\null, contains a NUL byte.
bool write_atom_to_buffer(unsigned s, bool with_quotes, char *buf, size_t cap,
                          size_t *len_out)
{
    int n;
    if (s == 0) {
        n = snprintf(buf, cap, "()");
    } else if (IS_FIXNUM(s)) {
        n = snprintf(buf, cap, "%" PRId64, (int64_t)FIXNUM_VALUE(s));
    } else if (!IS_CELL(s)) {
        return false;
    } else {
        switch (CELL_TYPE(s)) {
        case BT_ATOM: {
            const char *text;
            if (s == ctx.atom_true) {
                text = "#t";
            } else if (s == ctx.atom_false) {
                text = "#f";
            } else if (!atom_is_valid(s) || atom_is_uninterned(s)) {
                // An uninterned symbol writes as #[uninterned-symbol N ...].
                return false;
            } else {
                text = ctx.atom_table[CELL_ID(s)];
                if (with_quotes && symbol_needs_escape(text))
                    return false;
            }
            size_t len = strlen(text);
            if (len >= cap)
                return false;
            memcpy(buf, text, len);
            *len_out = len;
            return true;
        }
        case BT_NUM:
            n = snprintf(buf, cap, "%" PRId64, CELL_ID(s));
            break;
        case BT_INEXACT: {
            if (cap < NUMBER_BUF_SIZE)
                return false;
            union {
                double d;
                int64_t i;
            } u;
            u.i = CELL_ID(s);
            format_double_repr(buf, cap, u.d);
            *len_out = strlen(buf);
            return true;
        }
        case BT_CHAR: {
            if (cap < CHAR_LITERAL_MAX)
                return false;
            int c = GET_CHAR_CODE(s);
            if (with_quotes) {
                *len_out = format_character_literal(buf, c);
            } else if (c >= 0 && c < 0x80) {
                buf[0] = (char)c;
                *len_out = 1;
            } else if (!scheme_utf8_encode_scalar((uint32_t)c, buf,
                                                  len_out)) {
                *len_out = 0;
            }
            return true;
        }
        default:
            return false;
        }
    }
    if (n < 0 || (size_t)n >= cap)
        return false;
    *len_out = (size_t)n;
    return true;
}

static bool begin_writer(bool emit_shared_labels, bool label_cycles_only)
{
    writer_error = false;
    writer_depth = 0;
    writer_emit_shared_labels = emit_shared_labels;
    writer_label_cycles_only = label_cycles_only;
    mark_path_len = 0;
    // Like the visited table, do not keep a huge path buffer alive after
    // one large write.
    if (mark_path_cap > VISITED_INITIAL_CAP) {
        free(mark_path);
        mark_path = NULL;
        mark_path_cap = 0;
    }
    if (reset_visited())
        return true;
    show_error("writer: out of memory");
    writer_error = true;
    return false;
}

// Labeled writers. All share one path: mark (cycles only for write/display,
// all sharing for write-shared), then print. They return false after a
// reported failure (nesting too deep, out of memory), in which case the
// output may be partial.
static bool write_labeled(unsigned s, FILE *port, bool with_quotes,
                          bool label_cycles_only)
{
    if (!begin_writer(true, label_cycles_only))
        return false;
    mark_shared(s);
    write_obj_fp(s, with_quotes, port);
    return !writer_error;
}

bool write_obj_port_checked(unsigned s, FILE *port)
{
    return write_labeled(s, port, true, true);
}

bool display_obj_port_checked(unsigned s, FILE *port)
{
    return write_labeled(s, port, false, true);
}

bool write_shared_obj_port_checked(unsigned s, FILE *port)
{
    return write_labeled(s, port, true, false);
}

void write_obj(unsigned s)
{
    (void)write_obj_port_checked(s, stdout);
}

void write_obj_port(unsigned s, FILE *port)
{
    (void)write_obj_port_checked(s, port);
}

void write_shared_obj_port(unsigned s, FILE *port)
{
    (void)write_shared_obj_port_checked(s, port);
}

bool write_simple_obj_port_checked(unsigned s, FILE *port)
{
    if (!begin_writer(false, false)) {
        writer_emit_shared_labels = true;
        return false;
    }
    write_obj_fp(s, true, port);
    writer_emit_shared_labels = true;
    return !writer_error;
}

void display_obj_port(unsigned s, FILE *port)
{
    (void)display_obj_port_checked(s, port);
}
