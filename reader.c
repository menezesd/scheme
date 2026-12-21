/**
 * @file reader.c
 * @brief S-expression parser and tokenizer
 *
 * This file implements the Scheme reader, which parses text into the internal
 * cell representation. It handles:
 *
 * ## Lexical Elements
 * - Numbers: integers, decimals, rationals (1/3), bignums
 * - Strings: with escape sequences (\n, \t, \\, \")
 * - Characters: #\a, #\space, #\newline, #\tab
 * - Symbols: case-insensitive, interned for fast comparison
 * - Booleans: #t, #f, #true, #false
 * - Vectors: #(1 2 3)
 *
 * ## Special Syntax
 * - Quote: 'x -> (quote x)
 * - Quasiquote: `x -> (quasiquote x)
 * - Unquote: ,x -> (unquote x)
 * - Unquote-splicing: ,@x -> (unquote-splicing x)
 * - Datum labels: #n= (define) and #n# (reference) for cyclic structures
 *
 * ## Error Handling
 * Line and column tracking for meaningful error messages.
 */

#include "reader.h"
#include "bignum.h"
#include "context.h"
#include "env.h"
#include "prim_internal.h"
#include "utf8.h"
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>

// Current input port for reading (NULL means use stdin)
static FILE *reader_port = NULL;

// An in-memory source (a string port's remaining text) that reader_getchar
// reads in place of a FILE while read_obj_from_memory runs.
static const char *reader_mem_data = NULL;
static size_t reader_mem_len = 0;
static size_t reader_mem_pos = 0;
static bool reader_mem_active = false;

// Source location tracking for error messages
static int reader_line = 1;
static int reader_col = 0;
static const char *reader_filename = "<stdin>";
static bool reader_fold_case = true;

#define READER_PUSHBACK_CAP 16
// Characters read, most recent last, for reader_ungetc to push back. Only the
// last READER_PUSHBACK_CAP can ever be pushed back, but the buffer holds
// twice that so it is shifted down once per READER_PUSHBACK_CAP characters
// instead of on every one.
#define READER_HISTORY_CAP (2 * READER_PUSHBACK_CAP)
// As deep as write goes, so what write prints read reads back: write
// recurses into at most WRITER_MAX_DEPTH (10000) pairs or vectors, and the
// empty list or vector innermost in them is one more level here. The
// compiler has its own stack guard for source this deep.
#define READER_MAX_OBJECT_DEPTH 10001

typedef struct {
    int c;
    int line_before;
    int col_before;
} reader_char_state;

static reader_char_state reader_pushback[READER_PUSHBACK_CAP];
static int reader_pushback_len = 0;
static reader_char_state reader_history[READER_HISTORY_CAP];
static int reader_history_len = 0;

// Per-port reader state. Peeked characters are physically consumed from the
// FILE* and restored here, so each port needs its own slot: a single shared
// slot would silently drop one port's pushback when another port is read.
typedef struct port_reader_state {
    FILE *port;
    // Stream offset after the reader last touched it (-1 unknown). Taken
    // with ftell once per read and otherwise advanced per byte fetched, since
    // ftell locks the FILE and costs an lseek on a pipe or tty.
    long pos;
    int line, col;
    reader_char_state pushback[READER_PUSHBACK_CAP];
    int pushback_len;
    reader_char_state history[READER_HISTORY_CAP];
    int history_len;
    bool fold_case;
    struct port_reader_state *next;
} port_reader_state;

static port_reader_state *port_states = NULL;

static port_reader_state *port_state_find(FILE *port)
{
    port_reader_state **link = &port_states;
    while (*link && (*link)->port != port)
        link = &(*link)->next;
    port_reader_state *state = *link;
    // Consecutive reads from a port should find its state at the head.
    if (state && link != &port_states) {
        *link = state->next;
        state->next = port_states;
        port_states = state;
    }
    return state;
}

static void port_state_reset(port_reader_state *ps)
{
    ps->pos = -1;
    ps->line = 1;
    ps->col = 0;
    ps->pushback_len = 0;
    ps->history_len = 0;
    ps->fold_case = true;
}

static port_reader_state *port_state_create(FILE *port)
{
    port_reader_state *ps = malloc(sizeof(*ps));
    if (!ps)
        lisp_panic("reader: out of memory tracking port state");
    ps->port = port;
    port_state_reset(ps);
    ps->pos = ftell(port);
    ps->next = port_states;
    port_states = ps;
    return ps;
}

static void record_history(reader_char_state *history, int *len,
                           reader_char_state state)
{
    if (*len == READER_HISTORY_CAP) {
        memmove(history, history + READER_HISTORY_CAP - READER_PUSHBACK_CAP,
                READER_PUSHBACK_CAP * sizeof(history[0]));
        *len = READER_PUSHBACK_CAP;
    }
    history[(*len)++] = state;
}

static void reader_record_history(reader_char_state state)
{
    record_history(reader_history, &reader_history_len, state);
}

static void port_state_record_history(port_reader_state *ps,
                                      reader_char_state state)
{
    record_history(ps->history, &ps->history_len, state);
}

// Copy the first LEN entries of a pushback or history buffer.
#define COPY_CHAR_STATES(dst, src, len)                                        \
    memcpy((dst), (src), (size_t)(len) * sizeof((dst)[0]))

static void advance_position_for_char(int c, int *line, int *col)
{
    if (c == '\n') {
        (*line)++;
        *col = 0;
    } else if (c != EOF) {
        (*col)++;
    }
}

// ============================================================================
// Datum Labels (#n= and #n#)
// ============================================================================

// Dynamic datum label storage - grows as needed
#define INITIAL_DATUM_LABELS 64

typedef struct {
    unsigned value;
    bool defined;
    bool referenced;
} datum_label_entry;

static datum_label_entry *datum_labels = NULL;
static int datum_label_count = 0;
static int datum_label_cap = 0;
static int reader_obj_depth = 0;

// Label number -> datum_labels index for labels below this bound, so a
// datum with many labels (write-shared output) does not read in quadratic
// time. A slot is live only if its generation matches the current read's.
// Larger label numbers use a separate sparse index.
#define DATUM_LABEL_DIRECT_MAX (1 << 18)
typedef struct {
    unsigned gen;
    int idx;
} datum_label_slot;
static datum_label_slot *datum_label_slots = NULL;
static size_t datum_label_slots_cap = 0;
static unsigned datum_label_gen = 1;

typedef struct {
    unsigned gen;
    int label;
    int idx;
} sparse_label_slot;
static sparse_label_slot *sparse_label_slots = NULL;
static size_t sparse_label_cap = 0;
static size_t sparse_label_count = 0;

static size_t sparse_label_hash(int label)
{
    uint32_t h = (uint32_t)label;
    h ^= h >> 16;
    h *= UINT32_C(0x7feb352d);
    h ^= h >> 15;
    h *= UINT32_C(0x846ca68b);
    h ^= h >> 16;
    return (size_t)h;
}

static bool grow_sparse_label_index(void)
{
    size_t new_cap = 64;
    if (sparse_label_cap &&
        !checked_grow_capacity_size(sparse_label_cap, sizeof(*sparse_label_slots),
                                    &new_cap))
        return false;
    if (new_cap > UINT_MAX)
        return false;
    sparse_label_slot *slots = checked_calloc_array((unsigned)new_cap,
                                                     sizeof(*slots));
    if (!slots)
        return false;
    for (size_t i = 0; i < sparse_label_cap; i++) {
        sparse_label_slot old = sparse_label_slots[i];
        if (old.gen != datum_label_gen)
            continue;
        size_t at = sparse_label_hash(old.label) & (new_cap - 1);
        while (slots[at].gen == datum_label_gen)
            at = (at + 1) & (new_cap - 1);
        slots[at] = old;
    }
    free(sparse_label_slots);
    sparse_label_slots = slots;
    sparse_label_cap = new_cap;
    return true;
}

// The value most recently produced by a #n= or #n# token in this read. A
// datum read right after it that is the same cell is a label's value (a
// chained #1=#2=... or #1=#2#). Cleared by GC, which can move cells; no
// allocation separates producing that value from testing it.
static unsigned last_label_value = 0;

static void reset_datum_labels(void)
{
    // Keep the allocated buffers for reuse, just reset count
    datum_label_count = 0;
    sparse_label_count = 0;
    last_label_value = 0;
    if (++datum_label_gen == 0) {
        if (datum_label_slots)
            memset(datum_label_slots, 0,
                   datum_label_slots_cap * sizeof(*datum_label_slots));
        if (sparse_label_slots)
            memset(sparse_label_slots, 0,
                   sparse_label_cap * sizeof(*sparse_label_slots));
        datum_label_gen = 1;
    }
}

static int find_datum_label(int label)
{
    if (label < DATUM_LABEL_DIRECT_MAX) {
        if ((size_t)label >= datum_label_slots_cap)
            return -1;
        const datum_label_slot *slot = &datum_label_slots[label];
        return slot->gen == datum_label_gen ? slot->idx : -1;
    }
    if (!sparse_label_cap)
        return -1;
    size_t at = sparse_label_hash(label) & (sparse_label_cap - 1);
    while (sparse_label_slots[at].gen == datum_label_gen) {
        if (sparse_label_slots[at].label == label)
            return sparse_label_slots[at].idx;
        at = (at + 1) & (sparse_label_cap - 1);
    }
    return -1;
}

static bool index_datum_label(int label, int idx)
{
    if (label >= DATUM_LABEL_DIRECT_MAX) {
        if ((!sparse_label_cap ||
             sparse_label_count >= sparse_label_cap - sparse_label_cap / 4) &&
            !grow_sparse_label_index()) {
            show_error("out of memory for datum labels");
            return false;
        }
        size_t at = sparse_label_hash(label) & (sparse_label_cap - 1);
        while (sparse_label_slots[at].gen == datum_label_gen)
            at = (at + 1) & (sparse_label_cap - 1);
        sparse_label_slots[at] = (sparse_label_slot){datum_label_gen, label, idx};
        sparse_label_count++;
        return true;
    }
    if ((size_t)label >= datum_label_slots_cap) {
        size_t new_cap = datum_label_slots_cap ? datum_label_slots_cap : 64;
        while (new_cap <= (size_t)label)
            new_cap *= 2;
        datum_label_slot *slots = checked_realloc_array(
            datum_label_slots, (unsigned)new_cap, sizeof(*slots));
        if (!slots) {
            show_error("out of memory for datum labels");
            return false;
        }
        memset(slots + datum_label_slots_cap, 0,
               (new_cap - datum_label_slots_cap) * sizeof(*slots));
        datum_label_slots = slots;
        datum_label_slots_cap = new_cap;
    }
    datum_label_slots[label].gen = datum_label_gen;
    datum_label_slots[label].idx = idx;
    return true;
}

static int add_datum_label(int label)
{
    // Grow the array if needed
    if (datum_label_count >= datum_label_cap) {
        if (datum_label_cap > INT_MAX / 2) {
            show_error("too many datum labels");
            return -1;
        }
        int new_cap = datum_label_cap == 0 ? INITIAL_DATUM_LABELS
                                           : datum_label_cap * 2;
        datum_label_entry *new_labels = checked_realloc_array(
            datum_labels, (unsigned)new_cap, sizeof(datum_label_entry));
        if (!new_labels) {
            show_error("out of memory for datum labels");
            return -1;
        }
        datum_labels = new_labels;
        datum_label_cap = new_cap;
    }
    int idx = datum_label_count;
    if (!index_datum_label(label, idx))
        return -1;
    datum_label_count++;
    datum_labels[idx].value = 0;
    datum_labels[idx].defined = false;
    datum_labels[idx].referenced = false;
    return idx;
}

void reader_update_datum_labels(unsigned (*collector)(unsigned))
{
    if (reader_obj_depth == 0)
        return;
    last_label_value = 0;
    for (int i = 0; i < datum_label_count; i++) {
        if (datum_labels[i].defined)
            datum_labels[i].value = collector(datum_labels[i].value);
    }
}

// True if this datum is a defined label's object, i.e. it came straight
// from a #n= or #n# token (chained definitions like #1=#2=<datum> make the
// inner label's object the outer label's datum).
static bool cell_is_datum_label_value(unsigned datum)
{
    return datum != 0 && datum == last_label_value;
}

// Record the value a #n= / #n# token is about to return.
static unsigned datum_label_result(unsigned value)
{
    last_label_value = value;
    return value;
}

typedef struct {
    unsigned *nodes;
    size_t count, capacity;
    unsigned *seen;
    size_t seen_capacity;
} datum_patch_work;

static size_t datum_patch_hash(unsigned cell)
{
    return (cell ^ (cell >> 16)) * 2654435761u;
}

static bool datum_patch_enqueue(datum_patch_work *work, unsigned cell)
{
    if (!IS_PAIR(cell) && !IS_VECTOR(cell))
        return true;
    if (!work->seen_capacity || work->count >= work->seen_capacity / 2) {
        size_t capacity = 64, bytes;
        if (work->seen_capacity &&
            !checked_grow_capacity_size(work->seen_capacity,
                                        sizeof(*work->seen), &capacity))
            return false;
        if (!checked_flex_size(0, capacity, sizeof(*work->seen), &bytes))
            return false;
        unsigned *seen = calloc(1, bytes);
        if (!seen)
            return false;
        for (size_t i = 0; i < work->count; i++) {
            unsigned value = work->nodes[i];
            size_t slot = datum_patch_hash(value) & (capacity - 1);
            while (seen[slot])
                slot = (slot + 1) & (capacity - 1);
            seen[slot] = value;
        }
        free(work->seen);
        work->seen = seen;
        work->seen_capacity = capacity;
    }
    size_t slot = datum_patch_hash(cell) & (work->seen_capacity - 1);
    while (work->seen[slot]) {
        if (work->seen[slot] == cell)
            return true;
        slot = (slot + 1) & (work->seen_capacity - 1);
    }
    if (work->count == work->capacity) {
        size_t capacity = 32, bytes;
        if (work->capacity &&
            !checked_grow_capacity_size(work->capacity,
                                        sizeof(*work->nodes), &capacity))
            return false;
        if (!checked_flex_size(0, capacity, sizeof(*work->nodes), &bytes))
            return false;
        unsigned *grown = checked_realloc_size(work->nodes, bytes);
        if (!grown)
            return false;
        work->nodes = grown;
        work->capacity = capacity;
    }
    work->nodes[work->count++] = cell;
    work->seen[slot] = cell;
    return true;
}

// Chained labels share the inner label's object and redirect references to
// the abandoned outer placeholder. Use an iterative graph walk: a linear
// visited list made long inputs quadratic, and recursion consumed C stack.
// Only C scratch memory is allocated here; cell indices remain stable.
static bool patch_datum_references(unsigned root, unsigned from, unsigned to)
{
    datum_patch_work work = {0};
    bool ok = datum_patch_enqueue(&work, root);
    for (size_t i = 0; ok && i < work.count; i++) {
        unsigned node = work.nodes[i];
        if (IS_PAIR(node)) {
            if (car(node) == from)
                cell_set_car(node, to);
            else
                ok = datum_patch_enqueue(&work, car(node));
            if (cdr(node) == from)
                cell_set_cdr(node, to);
            else if (ok)
                ok = datum_patch_enqueue(&work, cdr(node));
        } else {
            unsigned len = vector_len(node);
            for (unsigned j = 0; ok && j < len; j++) {
                unsigned elem = vector_data_ptr(node)[j];
                if (elem == from)
                    vector_set_elem(node, j, to);
                else
                    ok = datum_patch_enqueue(&work, elem);
            }
        }
    }
    free(work.nodes);
    free(work.seen);
    if (!ok)
        show_error("datum labels: out of memory patching references");
    return ok;
}

static void resolve_datum_label_placeholder(unsigned placeholder,
                                            unsigned datum)
{
    if (IS_PAIR(datum)) {
        cell_set_car(placeholder, car(datum));
        cell_set_cdr(placeholder, cdr(datum));
        return;
    }

    enum lisp_type type = CELL_TYPE(datum);
    CELL_TYPE(placeholder) = type;

    if (type == BT_RATIONAL || type == BT_COMPLEX ||
        type == BT_FUNCTION || type == BT_MACRO ||
        type == BT_SYNTAX || type == BT_CONT) {
        cell_set_car(placeholder, car(datum));
        cell_set_cdr(placeholder, cdr(datum));
        return;
    }

    CELL_ID(placeholder) = CELL_ID(datum);
    // The placeholder takes over any payload (datum is freed below). Noting
    // a cell whose type owns none is harmless: the collector drops it.
    gc_note_external(placeholder);

    if (type == BT_VECTOR) {
        unsigned len = vector_len(placeholder);
        for (unsigned i = 0; i < len; i++) {
            unsigned elem = vector_data_ptr(placeholder)[i];
            vector_set_elem(placeholder, i, elem);
        }
    }

    if (datum >= HEAP_RESERVED) {
        CELL_TYPE(datum) = BT_FREE;
        CELL_ID(datum) = 0;
    }
}

static int reader_getchar(void)
{
    reader_char_state state;
    int c;
    if (reader_pushback_len > 0) {
        state = reader_pushback[--reader_pushback_len];
        c = state.c;
        reader_line = state.line_before;
        reader_col = state.col_before;
    } else {
        if (reader_mem_active) {
            c = reader_mem_pos < reader_mem_len
                    ? (unsigned char)reader_mem_data[reader_mem_pos++]
                    : EOF;
        } else {
            // vesper is single-threaded, so the FILE lock fgetc takes per
            // byte buys nothing.
            c = getc_unlocked(reader_port ? reader_port : stdin);
        }
        state.c = c;
        state.line_before = reader_line;
        state.col_before = reader_col;
    }

    advance_position_for_char(c, &reader_line, &reader_col);
    if (c != EOF)
        reader_record_history(state);
    return c;
}

static void reader_ungetc(int c)
{
    if (c == EOF)
        return;

    if (reader_pushback_len >= READER_PUSHBACK_CAP ||
        reader_history_len == 0) {
        show_error("reader: pushback buffer overflow");
        return;
    }

    reader_char_state state = reader_history[reader_history_len - 1];
    if (state.c != c) {
        show_error("reader: pushback order mismatch");
        return;
    }
    reader_history_len--;
    reader_pushback[reader_pushback_len++] = state;
    reader_line = state.line_before;
    reader_col = state.col_before;
}

// Reset line tracking (call when switching input sources). Per-port
// pushback state is left intact so peeked characters survive; ports drop
// their state via reader_forget_port when they close.
void reader_reset_position(void)
{
    reader_line = 1;
    reader_col = 0;
    reader_pushback_len = 0;
    reader_history_len = 0;
    reader_fold_case = true;
}

// Get current reader position for error messages
int reader_get_line(void)
{
    return reader_line;
}

int reader_get_col(void)
{
    return reader_col;
}

const char *reader_get_filename(void)
{
    return reader_filename;
}
void reader_set_filename(const char *name)
{
    reader_filename = name ? name : "<stdin>";
}

// ============================================================================
// String Buffer - eliminates repeated malloc/realloc pattern
// ============================================================================

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} string_buffer;

static void sb_free(string_buffer *sb);
static inline bool is_delimiter(int c);

static void sb_init(string_buffer *sb)
{
    sb->data = checked_malloc_size(INITIAL_STRING_CAP);
    if (!sb->data) {
        lisp_panic("failed to allocate string buffer");
    }
    sb->data[0] = '\0';
    sb->len = 0;
    sb->cap = INITIAL_STRING_CAP;
}

static void sb_reserve_append(string_buffer *sb, size_t count)
{
    size_t needed;
    if (!checked_add_size(sb->len, count + 1, &needed))
        lisp_panic("string buffer too large");
    if (needed <= sb->cap)
        return;

    size_t new_cap = sb->cap;
    while (new_cap < needed) {
        if (!checked_grow_capacity_size(new_cap, 1, &new_cap))
            lisp_panic("string buffer too large");
    }
    char *new_data = checked_realloc_size(sb->data, new_cap);
    if (!new_data)
        lisp_panic("failed to grow string buffer");
    sb->data = new_data;
    sb->cap = new_cap;
}

static void sb_append(string_buffer *sb, int ch)
{
    sb_reserve_append(sb, 1);
    sb->data[sb->len++] = (char)ch;
    sb->data[sb->len] = '\0';
}

static void sb_append_bytes(string_buffer *sb, const char *bytes, size_t len)
{
    sb_reserve_append(sb, len);
    memcpy(sb->data + sb->len, bytes, len);
    sb->len += len;
    sb->data[sb->len] = '\0';
}

// Append CODE's UTF-8 encoding, rejecting (and reporting) anything a string
// cannot hold.
static bool sb_append_utf8(string_buffer *sb, int64_t code)
{
    char bytes[4];
    size_t len;
    if ((uint64_t)code > UINT32_MAX ||
        !scheme_utf8_encode_scalar((uint32_t)code, bytes, &len)) {
        show_error("invalid string character scalar value");
        return false;
    }
    sb_append_bytes(sb, bytes, len);
    return true;
}

// Consume all digits even when the value is out of range. The callers
// only need to distinguish no digits, exactly two, and other lengths.
static int read_hex_digits(int ch, unsigned *scalar, unsigned *digits)
{
    *scalar = 0;
    *digits = 0;
    while (isxdigit(ch)) {
        unsigned digit = ch <= '9' ? (unsigned)(ch - '0')
                                   : (unsigned)((ch | 32) - 'a' + 10);
        if (*scalar <= 0x10ffff)
            *scalar = *scalar * 16 + digit;
        if (*digits < 3)
            (*digits)++;
        ch = reader_getchar();
    }
    return ch;
}

static bool validate_hex_scalar(unsigned scalar, unsigned digits,
                                const char *name)
{
    if (!digits) {
        show_error("%s: empty scalar value", name);
        return false;
    }
    if (!is_valid_unicode_scalar(scalar)) {
        show_error("%s: invalid Unicode scalar value", name);
        return false;
    }
    return true;
}

static bool read_utf8_tail_bytes(int first, int64_t *codepoint,
                                 const char *name)
{
    char bytes[4] = {(char)first};
    size_t needed = scheme_utf8_sequence_length((unsigned char)first);
    if (needed < 2) {
        show_error("%s: invalid UTF-8 leading byte", name);
        return false;
    }
    for (size_t i = 1; i < needed; i++) {
        int b = reader_getchar();
        if ((b & 0xC0) != 0x80) {
            if (b != EOF)
                reader_ungetc(b);
            show_error("%s: invalid UTF-8 continuation byte", name);
            return false;
        }
        bytes[i] = (char)b;
    }
    // Lead and continuation bytes are checked; this rejects overlong forms,
    // surrogates and values past U+10FFFF.
    size_t offset = 0;
    uint32_t value;
    const char *error_msg = NULL;
    if (!scheme_utf8_decode_next(bytes, needed, &offset, &value, &error_msg)) {
        show_error("%s: %s", name, error_msg);
        return false;
    }
    *codepoint = value;
    return true;
}

static bool sb_valid_utf8(const string_buffer *sb)
{
    const char *error_msg = NULL;
    return scheme_utf8_count_range(sb->data, sb->len, NULL, NULL, &error_msg);
}

// Append token character C, reading the rest of the UTF-8 sequence it
// starts, case-folded unless #!no-fold-case is in effect. An ill-formed
// sequence goes in as raw bytes, which sb_valid_utf8 then rejects for the
// whole token.
static void sb_append_token_char(string_buffer *sb, int c)
{
    if (c < 0x80) {
        if (reader_fold_case && c >= 'A' && c <= 'Z')
            c = c - 'A' + 'a';
        sb_append(sb, c);
        return;
    }

    char bytes[4] = {(char)c};
    size_t needed = scheme_utf8_sequence_length((unsigned char)c);
    size_t have = 1;
    while (have < needed) {
        int next = reader_getchar();
        if (next == EOF)
            break;
        bytes[have++] = (char)next;
        if ((next & 0xC0) != 0x80)
            break;
    }
    size_t offset = 0;
    uint32_t code;
    const char *error_msg = NULL;
    if (needed == 0 || !reader_fold_case ||
        !scheme_utf8_decode_next(bytes, have, &offset, &code, &error_msg) ||
        offset != have) {
        sb_append_bytes(sb, bytes, have);
        return;
    }

    const uint32_t *mapping;
    size_t length;
    if (unicode_full_foldcase(code, &mapping, &length)) {
        for (size_t i = 0; i < length; i++)
            sb_append_utf8(sb, mapping[i]);
    } else {
        sb_append_utf8(sb, unicode_simple_foldcase(code));
    }
}

static bool read_reader_directive(unsigned *datum)
{
    string_buffer sb;
    sb_init(&sb);
    int c = reader_getchar();
    while (!is_delimiter(c)) {
        if (c == 0) {
            show_error("reader directive: invalid null character");
            sb_free(&sb);
            return false;
        }
        sb_append(&sb, c);
        c = reader_getchar();
    }
    if (!is_delimiter(c)) {
        sb_free(&sb);
        show_error("reader directive: invalid syntax");
        return false;
    }
    reader_ungetc(c);

    // MIT Scheme uses these markers in lambda lists. Unlike case
    // directives, they are datums and must reach the macro expander.
    if (strcmp(sb.data, "optional") == 0 || strcmp(sb.data, "rest") == 0) {
        *datum = strcmp(sb.data, "rest") == 0 ? CELL_REST_MARKER
                                              : CELL_OPTIONAL_MARKER;
        sb_free(&sb);
        return true;
    }
    if (strcmp(sb.data, "unspecific") == 0) {
        *datum = CELL_UNSPECIFIC;
        sb_free(&sb);
        return true;
    }
    if (strcmp(sb.data, "eof") == 0) {
        *datum = CELL_EOF_OBJECT;
        sb_free(&sb);
        return true;
    }
    if (strcmp(sb.data, "default") == 0) {
        *datum = CELL_DEFAULT_OBJECT;
        sb_free(&sb);
        return true;
    }
    if (strcmp(sb.data, "fold-case") == 0) {
        reader_fold_case = true;
        sb_free(&sb);
        return true;
    }
    if (strcmp(sb.data, "no-fold-case") == 0) {
        reader_fold_case = false;
        sb_free(&sb);
        return true;
    }
    show_error("unknown reader directive: #!%s", sb.data);
    sb_free(&sb);
    return false;
}

static bool read_datum_comment(void)
{
    unsigned skipped = read_obj();
    if (skipped == TOK_ERROR)
        return false;
    if (skipped == TOK_EOF) {
        show_error("unexpected end of file after #;");
        return false;
    }
    if (skipped == TOK_CLOSE || skipped == TOK_DOT) {
        show_error("#; must be followed by an object");
        return false;
    }
    return true;
}

static bool skip_nested_block_comment(void)
{
    int depth = 1;
    while (depth > 0) {
        int c = reader_getchar();
        if (c == EOF) {
            show_error("unterminated block comment");
            return false;
        }
        if (c == '#') {
            int next = reader_getchar();
            if (next == '|') {
                depth++;
            } else {
                reader_ungetc(next);
            }
        } else if (c == '|') {
            int next = reader_getchar();
            if (next == '#') {
                depth--;
            } else {
                reader_ungetc(next);
            }
        }
    }
    return true;
}

static char *sb_finish(string_buffer *sb)
{
    return sb->data; // Caller takes ownership
}

static void sb_free(string_buffer *sb)
{
    free(sb->data);
    sb->data = NULL;
    sb->len = sb->cap = 0;
}

typedef enum {
    READER_EXACTNESS_UNSPECIFIED,
    READER_EXACTNESS_EXACT,
    READER_EXACTNESS_INEXACT
} reader_exactness;

static bool prefix_radix(int c, int *base)
{
    switch (c) {
    case 'b':
    case 'B':
        *base = 2;
        return true;
    case 'o':
    case 'O':
        *base = 8;
        return true;
    case 'd':
    case 'D':
        *base = 10;
        return true;
    case 'x':
    case 'X':
        *base = 16;
        return true;
    default:
        return false;
    }
}

static bool prefix_exactness(int c, reader_exactness *exactness)
{
    switch (c) {
    case 'e':
    case 'E':
        *exactness = READER_EXACTNESS_EXACT;
        return true;
    case 'i':
    case 'I':
        *exactness = READER_EXACTNESS_INEXACT;
        return true;
    default:
        return false;
    }
}

static bignum *reader_pow10(uint64_t exp)
{
    bignum *ten = bn_from_int(10);
    if (!ten)
        return NULL;
    bignum *result = bn_pow(ten, exp);
    bn_free(ten);
    return result;
}

unsigned read_exact_decimal_number(const char *s, bool *handled)
{
    *handled = false;
    const char *p = s;
    bool neg = false;
    if (*p == '+' || *p == '-') {
        neg = *p == '-';
        p++;
    }

    size_t input_len = strlen(p);
    if (input_len > SIZE_MAX - 2) {
        show_error("exact decimal literal: too large");
        return TOK_ERROR;
    }
    size_t digits_cap = input_len + 2;
    char *digits = checked_malloc_size(digits_cap);
    if (!digits) {
        show_error("exact decimal literal: out of memory");
        return TOK_ERROR;
    }
    size_t digits_len = 0;
    bool saw_digit = false;
    bool saw_decimal_syntax = false;
    int64_t frac_digits = 0;

    while (isdigit((unsigned char)*p)) {
        digits[digits_len++] = *p++;
        saw_digit = true;
    }
    if (*p == '.') {
        saw_decimal_syntax = true;
        p++;
        while (isdigit((unsigned char)*p)) {
            digits[digits_len++] = *p++;
            saw_digit = true;
            frac_digits++;
        }
    }
    if (!saw_digit) {
        free(digits);
        return ctx.atom_false;
    }

    int64_t exponent = 0;
    if (*p == 'e' || *p == 'E') {
        saw_decimal_syntax = true;
        p++;
        bool exp_neg = false;
        if (*p == '+' || *p == '-') {
            exp_neg = *p == '-';
            p++;
        }
        if (!isdigit((unsigned char)*p)) {
            free(digits);
            return ctx.atom_false;
        }
        while (isdigit((unsigned char)*p)) {
            if (exponent > (INT64_MAX - 9) / 10) {
                free(digits);
                show_error("exact decimal literal: exponent too large");
                return TOK_ERROR;
            }
            exponent = exponent * 10 + (*p++ - '0');
        }
        // reader_pow10 builds 10^|scale| outright; exponents large enough to
        // exhaust memory would burn CPU and RSS before failing. 1e6 digits is
        // far beyond any legitimate exact literal.
        if (exponent > 1000000) {
            free(digits);
            show_error("exact decimal literal: exponent too large");
            return TOK_ERROR;
        }
        if (exp_neg)
            exponent = -exponent;
    }
    if (*p != '\0') {
        free(digits);
        return ctx.atom_false;
    }
    if (!saw_decimal_syntax) {
        free(digits);
        return ctx.atom_false;
    }
    *handled = true;

    digits[digits_len] = '\0';
    char *num_str = checked_malloc_size(digits_len + 2);
    if (!num_str) {
        free(digits);
        show_error("exact decimal literal: out of memory");
        return TOK_ERROR;
    }
    size_t offset = 0;
    if (neg)
        num_str[offset++] = '-';
    memcpy(num_str + offset, digits, digits_len + 1);
    free(digits);

    bignum *num = bn_from_string(num_str, 10);
    free(num_str);
    if (!num) {
        show_error("invalid exact decimal literal");
        return TOK_ERROR;
    }

    int64_t scale;
    if (__builtin_sub_overflow(frac_digits, exponent, &scale)) {
        bn_free(num);
        show_error("exact decimal literal: exponent too large");
        return TOK_ERROR;
    }
    if (scale <= 0) {
        // Avoid undefined signed negation when scale is INT64_MIN.  The
        // two-step form represents its magnitude exactly in uint64_t.
        uint64_t mul_exp = (uint64_t)(-(scale + 1)) + 1;
        bignum *factor = reader_pow10(mul_exp);
        if (!factor) {
            bn_free(num);
            show_error("exact decimal literal: out of memory");
            return TOK_ERROR;
        }
        bignum *scaled = bn_mul(num, factor);
        bn_free(num);
        bn_free(factor);
        if (!scaled) {
            show_error("exact decimal literal: out of memory");
            return TOK_ERROR;
        }
        return store_integer(scaled);
    }

    bignum *den = reader_pow10((uint64_t)scale);
    if (!den) {
        bn_free(num);
        show_error("exact decimal literal: out of memory");
        return TOK_ERROR;
    }
    GC_GUARD;
    unsigned num_cell = store_integer(num);
    gc_protect(&num_cell);
    unsigned den_cell = store_integer(den);
    return normalize_rational_cells(num_cell, den_cell);
}

static unsigned parse_radix_real(const char *s, int radix)
{
    const char *slash = strchr(s, '/');
    if (!slash) {
        bignum *value = bn_from_string(s, radix);
        return value ? store_integer(value) : ctx.atom_false;
    }
    if (slash[1] == '+' || slash[1] == '-')
        return ctx.atom_false;
    char *numerator_text = checked_string_copy_len(s, (size_t)(slash - s));
    if (!numerator_text) {
        show_error("numeric literal: out of memory");
        return TOK_ERROR;
    }
    bignum *num = bn_from_string(numerator_text, radix);
    free(numerator_text);
    bignum *den = num ? bn_from_string(slash + 1, radix) : NULL;
    if (!num || !den || bn_is_zero(den)) {
        bn_free(num);
        bn_free(den);
        return ctx.atom_false;
    }
    GC_GUARD;
    unsigned numerator = store_integer(num);
    gc_protect(&numerator);
    unsigned denominator = store_integer(den);
    return normalize_rational_cells(numerator, denominator);
}

// +inf.0, -inf.0, +nan.0 or -nan.0 (any case), spelled the same in every
// radix.
static bool parse_infinity_or_nan(const char *s, double *value)
{
    if (*s != '+' && *s != '-')
        return false;
    if (strcasecmp(s + 1, "inf.0") == 0)
        *value = *s == '-' ? -HUGE_VAL : HUGE_VAL;
    else if (strcasecmp(s + 1, "nan.0") == 0)
        *value = (double)NAN;
    else
        return false;
    return true;
}

// A decimal integer or inexact decimal (no '/' or imaginary suffix), or #f.
static unsigned parse_decimal_real(const char *s)
{
    double special;
    if (parse_infinity_or_nan(s, &special))
        return store_inexact(special);
    const char *digits = s + (*s == '+' || *s == '-');
    if (*digits && digits[strspn(digits, "0123456789")] == '\0') {
        errno = 0;
        long long ival = strtoll(s, NULL, 10);
        if (errno == ERANGE || ival == LLONG_MAX || ival == LLONG_MIN) {
            bignum *bn = bn_from_string(s, 10);
            if (bn)
                return store_integer(bn);
        }
        return store(ival);
    }
    // strtod also takes C spellings that are not Scheme syntax: leading
    // space, inf/nan words and hex floats ("0x1p3").
    if (!isdigit((unsigned char)digits[0]) &&
        !(digits[0] == '.' && isdigit((unsigned char)digits[1])))
        return ctx.atom_false;
    if (strpbrk(s, "xXpP"))
        return ctx.atom_false;
    char *end;
    double value = strtod(s, &end);
    return *end == '\0' ? store_inexact(value) : ctx.atom_false;
}

static unsigned parse_real_component(const char *s, int radix,
                                      reader_exactness exactness)
{
    size_t len = strlen(s);
    // A component must be real. Below radix 19, 'i' cannot be a digit and
    // therefore denotes a nested imaginary suffix.
    if (!len ||
        (radix < 19 && (s[len - 1] == 'i' || s[len - 1] == 'I')))
        return ctx.atom_false;

    unsigned value;
    double special;
    if (radix == 10 && !strchr(s, '/')) {
        bool handled = false;
        if (exactness == READER_EXACTNESS_EXACT) {
            value = read_exact_decimal_number(s, &handled);
            if (value == TOK_ERROR)
                return TOK_ERROR;
        }
        if (!handled)
            value = parse_decimal_real(s);
    } else if (parse_infinity_or_nan(s, &special)) {
        value = store_inexact(special);
    } else {
        value = parse_radix_real(s, radix);
    }
    if (value == TOK_ERROR)
        return TOK_ERROR;
    if (!is_numeric(value) || IS_COMPLEX(value))
        return ctx.atom_false;
    if (exactness == READER_EXACTNESS_EXACT && !is_exact(value))
        return ctx.atom_false;
    if (exactness == READER_EXACTNESS_INEXACT && !IS_INEXACT(value)) {
        double inexact = to_double(value);
        if (inexact == 0.0 && *s == '-')
            inexact = -0.0;
        return store_inexact(inexact);
    }
    return value;
}

static unsigned parse_component_slice(const char *s, size_t len, int radix,
                                       reader_exactness exactness, bool imaginary)
{
    if (imaginary && len == 1 && (*s == '+' || *s == '-')) {
        int value = *s == '-' ? -1 : 1;
        return exactness == READER_EXACTNESS_INEXACT
                   ? store_inexact((double)value) : store(value);
    }
    char *copy = checked_string_copy_len(s, len);
    if (!copy) {
        show_error("numeric literal: out of memory");
        return TOK_ERROR;
    }
    unsigned value = parse_real_component(copy, radix, exactness);
    free(copy);
    return value;
}

// #e applies to the whole number. A polar literal with a nonzero angle can
// only be computed inexactly, so convert the computed parts the way
// (exact z) would. Non-finite parts have no exact value: not a number.
static unsigned exact_polar_value(unsigned value)
{
    if (value == TOK_ERROR || is_exact(value))
        return value;
    GC_GUARD;
    gc_protect(&value);
    unsigned real = IS_COMPLEX(value) ? CELL_CAR(value) : value;
    unsigned imag = IS_COMPLEX(value) ? CELL_CDR(value) : 0;
    if ((!is_exact(real) && !isfinite(to_double(real))) ||
        (imag && !is_exact(imag) && !isfinite(to_double(imag))))
        return ctx.atom_false;
    unsigned real_exact = is_exact(real) ? real : prim_inexact_to_exact(real);
    if (real_exact == TOK_ERROR)
        return TOK_ERROR;
    if (!IS_COMPLEX(value))
        return real_exact;
    gc_protect(&real_exact);
    imag = CELL_CDR(value);
    unsigned imag_exact = is_exact(imag) ? imag : prim_inexact_to_exact(imag);
    if (imag_exact == TOK_ERROR)
        return TOK_ERROR;
    return store_complex(real_exact, imag_exact);
}

static bool standard_radix(int radix)
{
    return radix == 2 || radix == 8 || radix == 10 || radix == 16;
}

unsigned parse_number_string(const char *s, int default_radix)
{
    int radix = default_radix;
    reader_exactness exactness = READER_EXACTNESS_UNSPECIFIED;
    bool have_radix = false, have_exactness = false;
    if (radix < 2 || radix > 36)
        return ctx.atom_false;
    while (*s == '#') {
        if (!have_radix && prefix_radix((unsigned char)s[1], &radix))
            have_radix = true;
        else if (!have_exactness &&
                 prefix_exactness((unsigned char)s[1], &exactness))
            have_exactness = true;
        else
            return ctx.atom_false;
        s += 2;
    }

    // In radix 19 and above, a trailing 'i' is also an integer digit. Only
    // treat it as an imaginary suffix if a non-leading sign separates two
    // components. number->string emits an explicit zero real part for pure
    // imaginary values in those radices, making its output unambiguous.
    if (!standard_radix(radix)) {
        size_t len = strlen(s);
        if (len <= 1 || (s[len - 1] != 'i' && s[len - 1] != 'I'))
            return parse_real_component(s, radix, exactness);
        if (radix >= 19) {
            bool separated = false;
            for (size_t i = 1; i < len - 1; i++)
                if (s[i] == '+' || s[i] == '-')
                    separated = true;
            if (!separated)
                return parse_real_component(s, radix, exactness);
        }
    }

    const char *polar = strchr(s, '@');
    if (polar && standard_radix(radix)) {
        GC_GUARD;
        unsigned magnitude = parse_component_slice(
            s, (size_t)(polar - s), radix, exactness, false);
        if (magnitude == TOK_ERROR || magnitude == ctx.atom_false)
            return magnitude;
        gc_protect(&magnitude);
        unsigned angle = parse_real_component(polar + 1, radix, exactness);
        if (angle == TOK_ERROR || angle == ctx.atom_false)
            return angle;
        unsigned value = make_polar_number(magnitude, angle);
        return exactness == READER_EXACTNESS_EXACT ? exact_polar_value(value)
                                                    : value;
    }

    size_t len = strlen(s);
    if (len <= 1 || (s[len - 1] != 'i' && s[len - 1] != 'I'))
        return parse_real_component(s, radix, exactness);

    const char *separator = NULL;
    for (size_t i = 1; i < len - 1; i++) {
        if (s[i] != '+' && s[i] != '-')
            continue;
        // In hexadecimal, e is a digit, so #x1e-2i has a separator here.
        if (radix == 10 && (s[i - 1] == 'e' || s[i - 1] == 'E'))
            continue;
        separator = s + i;
    }

    GC_GUARD;
    unsigned real = store(0);
    gc_protect(&real);
    if (separator) {
        real = parse_component_slice(s, (size_t)(separator - s), radix,
                                     exactness, false);
        if (real == TOK_ERROR || real == ctx.atom_false)
            return real;
    } else {
        // R7RS: a pure imaginary needs an explicit sign (+2i, -i, +inf.0i);
        // "2i" is not a number.
        if (*s != '+' && *s != '-')
            return ctx.atom_false;
        separator = s;
        if (exactness == READER_EXACTNESS_INEXACT)
            real = store_inexact(0.0);
    }
    unsigned imag = parse_component_slice(separator,
                                           (size_t)(s + len - 1 - separator),
                                           radix, exactness, true);
    if (imag == TOK_ERROR || imag == ctx.atom_false)
        return imag;
    return store_complex(real, imag);
}

// Dispatch characters are bytes, not Unicode scalar values. Formatting EOF
// or a non-ASCII byte with %c would create an invalid UTF-8 error message.
static unsigned unknown_dispatch_syntax(const char *prefix, int c)
{
    if (c == EOF)
        show_error("unexpected end of file after %s", prefix);
    else if (c >= 0x20 && c <= 0x7e)
        show_error("unknown # syntax: %s%c", prefix, c);
    else
        show_error("unknown # syntax: %s\\x%02x", prefix, (unsigned char)c);
    return TOK_ERROR;
}

static unsigned read_prefixed_number(int prefix)
{
    string_buffer sb;
    sb_init(&sb);
    sb_append(&sb, '#');
    sb_append(&sb, prefix);
    int c;
    while (!is_delimiter(c = reader_getchar())) {
        if (c == 0) {
            show_error("null character in numeric literal");
            sb_free(&sb);
            return TOK_ERROR;
        }
        sb_append(&sb, c);
    }
    reader_ungetc(c);
    unsigned value = parse_number_string(sb.data, 10);
    sb_free(&sb);
    if (value == ctx.atom_false) {
        show_error("invalid prefixed numeric literal");
        return TOK_ERROR;
    }
    return value;
}

static bool read_byte_value(unsigned obj, uint8_t *out)
{
    int64_t val;
    if (IS_FIXNUM(obj)) {
        val = FIXNUM_VALUE(obj);
    } else if (IS_NUM(obj)) {
        val = CELL_ID(obj);
    } else {
        return false;
    }

    if (val < 0 || val > UINT8_MAX)
        return false;

    *out = (uint8_t)val;
    return true;
}

// ============================================================================
// Token Delimiter Check
// ============================================================================

// R7RS 7.1.1: <delimiter> -> <whitespace> | <vertical line> | ( | ) | " | ;
static inline bool is_delimiter(int c)
{
    return isspace(c) || c == '(' || c == ')' || c == '"' || c == ';' ||
           c == '|' || c == EOF;
}

static inline bool is_ascii_alpha(int c)
{
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

/* Read the part following the initial t or f in a boolean literal.  The
 * short spellings (#t and #f) and their long aliases must both end at a
 * delimiter so that, for example, #truex is not accepted as #true followed
 * by a symbol. */
static unsigned read_boolean_literal(bool truth)
{
    const char *suffix = truth ? "rue" : "alse";
    int c = reader_getchar();

    if (is_delimiter(c)) {
        reader_ungetc(c);
        return truth ? ctx.atom_true : ctx.atom_false;
    }

    for (size_t i = 0; suffix[i] != '\0'; i++) {
        if (c == EOF || tolower((unsigned char)c) != suffix[i])
            goto invalid;
        c = reader_getchar();
    }

    if (is_delimiter(c)) {
        reader_ungetc(c);
        return truth ? ctx.atom_true : ctx.atom_false;
    }

invalid:
    while (!is_delimiter(c))
        c = reader_getchar();
    reader_ungetc(c);
    show_error("invalid boolean literal");
    return TOK_ERROR;
}

// ============================================================================
// Character Name Lookup Table
// ============================================================================

static const struct {
    const char *name;
    int value;
} char_names[] = {
    {"alarm", '\a'},     {"backspace", '\b'}, {"delete", 0x7f},
    {"escape", 27},      {"newline", '\n'},   {"null", 0},
    {"return", '\r'},    {"space", ' '},      {"tab", '\t'},
    // MIT's other names for the same characters
    {"altmode", 27},     {"linefeed", '\n'},  {"nul", 0},
    {"page", '\f'},      {"rubout", 0x7f},
    {NULL, 0},
};

static int lookup_char_name(const char *name)
{
    for (int i = 0; char_names[i].name; i++) {
        if (strcasecmp(name, char_names[i].name) == 0) {
            return char_names[i].value;
        }
    }
    return -1;
}

// ============================================================================
// Token Reading
// ============================================================================

static unsigned read_character_literal(void)
{
    int c = reader_getchar();
    if (c == EOF) {
        show_error("incomplete character literal");
        return TOK_ERROR;
    }

    if (c == 'x' || c == 'X') {
        int h = reader_getchar();
        if (is_delimiter(h)) {
            reader_ungetc(h);
            return make_char(c);
        }
        if (!isxdigit(h)) {
            show_error("invalid character scalar literal");
            return TOK_ERROR;
        }

        unsigned scalar, digits;
        h = read_hex_digits(h, &scalar, &digits);
        if (!is_delimiter(h)) {
            show_error("invalid character scalar literal");
            return TOK_ERROR;
        }
        reader_ungetc(h);
        if (!validate_hex_scalar(scalar, digits, "character scalar literal"))
            return TOK_ERROR;
        return make_char((int)scalar);
    }

    // Try to read a named character
    if (is_ascii_alpha(c)) {
        char buf[CHAR_NAME_BUF_SIZE];
        buf[0] = c;
        int i = 1;
        bool too_long = false;
        int c2 = reader_getchar();
        while (!is_delimiter(c2)) {
            if (i < CHAR_NAME_BUF_SIZE - 1) {
                buf[i++] = c2;
            } else {
                too_long = true;
            }
            c2 = reader_getchar();
        }
        buf[i] = '\0';
        reader_ungetc(c2);

        if (i > 1) {
            if (too_long) {
                show_error("character name too long");
                return TOK_ERROR;
            }
            int char_val = lookup_char_name(buf);
            if (char_val >= 0) {
                return make_char(char_val);
            }
            // MIT's #\U+41 names a character by its code point.
            if ((buf[0] == 'U' || buf[0] == 'u') && buf[1] == '+' &&
                buf[2]) {
                char *end;
                unsigned long code = strtoul(buf + 2, &end, 16);
                if (!*end && isxdigit((unsigned char)buf[2]) &&
                    validate_hex_scalar((unsigned)code, 1,
                                        "character scalar literal"))
                    return make_char((int)code);
            }
            show_error("unknown character name: %s", buf);
            return TOK_ERROR;
        }
    }

    if ((unsigned char)c >= 0x80) {
        int64_t codepoint;
        if (!read_utf8_tail_bytes((unsigned char)c, &codepoint,
                                  "character literal"))
            return TOK_ERROR;
        int next = reader_getchar();
        if (!is_delimiter(next)) {
            show_error("character literal must contain one character");
            return TOK_ERROR;
        }
        reader_ungetc(next);
        return make_char((int)codepoint);
    }

    return make_char(c);
}

static unsigned read_string_literal(void)
{
    string_buffer sb;
    sb_init(&sb);

    for (;;) {
        int c = reader_getchar();
        if (c == EOF) {
            show_error("unterminated string");
            sb_free(&sb);
            return TOK_ERROR;
        }
        if (c == '"')
            break;
        if (c == '\\') {
            c = reader_getchar();
            switch (c) {
            case 'n': c = '\n'; break;
            case 't': c = '\t'; break;
            case 'r': c = '\r'; break;
            case '\\': c = '\\'; break;
            case '"': c = '"'; break;
            case 'a': c = '\a'; break;
            case 'b': c = '\b'; break;
            case 'e': c = 27; break; // ESC
            case ' ':
            case '\t':
            case '\n':
            case '\r': {
                // R7RS line continuation:
                // \<intraline ws>*<line ending><intraline ws>* reads as
                // nothing, letting long string literals span lines.
                // A bare `\<space>` not followed by a line ending is an
                // error (previously it was silently dropped with a warning).
                int lc = c;
                while (lc == ' ' || lc == '\t')
                    lc = reader_getchar();
                if (lc != '\n' && lc != '\r') {
                    show_error("string literal: expected line ending after \\ intraline whitespace");
                    if (lc != EOF)
                        reader_ungetc(lc);
                    sb_free(&sb);
                    return TOK_ERROR;
                }
                if (lc == '\r') {
                    int nx = reader_getchar();
                    if (nx != '\n' && nx != EOF)
                        reader_ungetc(nx);
                }
                int nx = reader_getchar();
                while (nx == ' ' || nx == '\t')
                    nx = reader_getchar();
                if (nx != EOF)
                    reader_ungetc(nx);
                continue;
            }
            case 'x': {
                unsigned scalar, digits;
                int h = read_hex_digits(reader_getchar(), &scalar, &digits);
                if (h == ';') {
                    if (!digits) {
                        show_error("invalid hex scalar escape: \\x;");
                        sb_free(&sb);
                        return TOK_ERROR;
                    }
                    if (!validate_hex_scalar(scalar, digits, "hex scalar escape") ||
                        !sb_append_utf8(&sb, scalar)) {
                        sb_free(&sb);
                        return TOK_ERROR;
                    }
                    continue;
                }
                if (h != EOF)
                    reader_ungetc(h);
                if (digits == 2) {
                    if (!scalar) {
                        show_error("invalid string character scalar value");
                        sb_free(&sb);
                        return TOK_ERROR;
                    }
                    c = (int)scalar;
                    break;
                }
                // R7RS requires \xHEX; with a terminating ';'. The only
                // legacy byte form allowed without ';' is exactly two hex
                // digits. Anything else is an error rather than a silent
                // literal "x"+digits.
                show_error("invalid hex escape: \\x requires ';' or exactly two hex digits");
                sb_free(&sb);
                return TOK_ERROR;
            }
            default:
                if (c >= '0' && c <= '7') {
                    // Octal escape: \NNN (1-3 digits)
                    int val = c - '0';
                    c = reader_getchar();
                    if (c >= '0' && c <= '7') {
                        val = val * 8 + (c - '0');
                        c = reader_getchar();
                        if (c >= '0' && c <= '7') {
                            val = val * 8 + (c - '0');
                        } else {
                            reader_ungetc(c);
                        }
                    } else {
                        reader_ungetc(c);
                    }
                    if (val > 0377) {
                        show_error("octal escape out of range");
                        sb_free(&sb);
                        return TOK_ERROR;
                    }
                    c = val;
                } else {
                    show_warning("unknown escape sequence: \\%c", c);
                }
            }
        }
        if (c == 0) {
            show_error("invalid string character scalar value");
            sb_free(&sb);
            return TOK_ERROR;
        }
        sb_append(&sb, c);
    }

    if (!sb_valid_utf8(&sb)) {
        show_error("string literal contains invalid UTF-8");
        sb_free(&sb);
        return TOK_ERROR;
    }

    unsigned x = alloc();
    CELL_TYPE(x) = BT_STRING;
    char *s = sb_finish(&sb);
    CELL_PTR(x) = s;
    string_register(s);
    string_mark_immutable(s);
    gc_note_external(x);
    return x;
}

// True for [+-]<digits>/<digits> with an all-zero denominator. Such a token
// is numeric syntax with no value; read it as an error, not as a symbol.
static bool token_is_zero_denominator_rational(const char *s)
{
    if (*s == '+' || *s == '-')
        s++;
    if (!isdigit((unsigned char)*s))
        return false;
    while (isdigit((unsigned char)*s))
        s++;
    if (*s++ != '/' || *s != '0')
        return false;
    while (*s == '0')
        s++;
    return *s == '\0';
}

static unsigned read_escaped_identifier(void)
{
    string_buffer sb;
    sb_init(&sb);

    for (;;) {
        int c = reader_getchar();
        if (c == EOF) {
            show_error("unterminated escaped identifier");
            sb_free(&sb);
            return TOK_ERROR;
        }
        if (c == '|')
            break;
        if (c == '\\') {
            c = reader_getchar();
            switch (c) {
            case 'a':
                c = '\a';
                break;
            case 'b':
                c = '\b';
                break;
            case 'n':
                c = '\n';
                break;
            case 'r':
                c = '\r';
                break;
            case 't':
                c = '\t';
                break;
            case '\\':
                c = '\\';
                break;
            case '|':
                c = '|';
                break;
            case 'x': {
                unsigned scalar, digits;
                int h = read_hex_digits(reader_getchar(), &scalar, &digits);
                if (h != ';') {
                    show_error("escaped identifier: invalid hex scalar escape");
                    sb_free(&sb);
                    return TOK_ERROR;
                }
                // sb_append_utf8 rejects NUL in an identifier.
                if (!validate_hex_scalar(scalar, digits, "escaped identifier") ||
                    !sb_append_utf8(&sb, scalar)) {
                    sb_free(&sb);
                    return TOK_ERROR;
                }
                continue;
            }
            default:
                show_error("escaped identifier: unknown escape sequence");
                sb_free(&sb);
                return TOK_ERROR;
            }
        }
        if (c == 0) {
            show_error("escaped identifier: invalid null character");
            sb_free(&sb);
            return TOK_ERROR;
        }
        sb_append(&sb, c);
    }

    if (!sb_valid_utf8(&sb)) {
        show_error("escaped identifier contains invalid UTF-8");
        sb_free(&sb);
        return TOK_ERROR;
    }
    // Quoting makes every spelling an identifier, including "123", "+i",
    // and infinity/NaN literals. Do not send it through numeric parsing.
    unsigned res = atom_from_string(sb.data);
    sb_free(&sb);
    return res;
}

// Read a number starting with decimal point (e.g., .5)
static unsigned read_decimal_number(void)
{
    string_buffer sb;
    sb_init(&sb);
    sb_append(&sb, '.');

    int c;
    while (!is_delimiter(c = reader_getchar())) {
        if (c == 0) {
            show_error("null character in numeric literal");
            sb_free(&sb);
            return TOK_ERROR;
        }
        sb_append(&sb, c);
    }
    reader_ungetc(c);

    unsigned res = parse_number_string(sb.data, 10);
    sb_free(&sb);
    if (res == ctx.atom_false) {
        show_error("invalid character in numeric literal");
        return TOK_ERROR;
    }
    return res;
}

static unsigned read_number_or_symbol_token(int c)
{
    // Symbol or number
    if (c == 0) {
        show_error("null character in token");
        return TOK_ERROR;
    }
    string_buffer sb;
    sb_init(&sb);
    bool is_number = isdigit(c) || c == '-' || c == '+';
    sb_append_token_char(&sb, c);

    // A '.' inside a token is an ordinary constituent ("1.5", "5.", "-a.",
    // "->."); the dotted-pair marker is only ever a delimited token of its
    // own, which read_token recognizes.
    for (;;) {
        c = reader_getchar();
        if (c == 0) {
            show_error("null character in token");
            sb_free(&sb);
            return TOK_ERROR;
        }
        if (is_delimiter(c))
            break;
        sb_append_token_char(&sb, c);
    }
    reader_ungetc(c);
    if (!sb_valid_utf8(&sb)) {
        show_error("symbol contains invalid UTF-8");
        sb_free(&sb);
        return TOK_ERROR;
    }
    unsigned res = is_number ? parse_number_string(sb.data, 10) : ctx.atom_false;
    if (res == ctx.atom_false) {
        // parse_number_string is the authority on numeric syntax: what it
        // rejects (1/-2, say) is a symbol, unless the denominator is zero.
        if (is_number && token_is_zero_denominator_rational(sb.data)) {
            show_error("division by zero in rational");
            sb_free(&sb);
            return TOK_ERROR;
        }
        res = atom_from_string(sb.data);
    }
    sb_free(&sb);
    return res;
}

// After "#u": read the rest of a #u8(...) literal. The bytes are read as an
// ordinary list, then copied into the bytevector.
static unsigned read_bytevector_literal(void)
{
    int c = reader_getchar();
    if (c != '8')
        return unknown_dispatch_syntax("#u", c);
    c = reader_getchar();
    reader_ungetc(c);
    if (c != '(')
        return unknown_dispatch_syntax("#u8", c);
    // Nothing below allocates a cell before the result, so the list needs
    // no rooting.
    unsigned list = read_obj();
    if (list == TOK_ERROR)
        return TOK_ERROR;
    enum { MAX_LITERAL_BYTES = 1024 * 1024 };
    uint8_t prefix[128];
    bytevec_data *bv = NULL;
    unsigned capacity = sizeof(prefix);
    unsigned count = 0;
    unsigned checkpoint = list, checkpoint_end = 1;
    for (unsigned p = list; p;) {
        uint8_t byte;
        if (!IS_PAIR(p)) {
            show_error("bytevector literal: improper list");
            goto fail;
        }
        if (!read_byte_value(car(p), &byte)) {
            show_error("bytevector literal: byte out of range");
            goto fail;
        }
        if (count < sizeof(prefix)) {
            prefix[count] = byte;
        } else if (count < MAX_LITERAL_BYTES) {
            if (count == capacity) {
                capacity *= 2;
                bytevec_data *grown =
                    checked_realloc_size(bv, sizeof(*bv) + capacity);
                if (!grown) {
                    show_error("bytevector literal: out of memory");
                    goto fail;
                }
                bv = grown;
                if (count == sizeof(prefix))
                    memcpy(bv->data, prefix, sizeof(prefix));
            }
            bv->data[count] = byte;
        }
        p = cdr(p);
        if (p == checkpoint) {
            show_error("bytevector literal: circular list");
            goto fail;
        }
        if (++count == checkpoint_end) {
            checkpoint = p;
            checkpoint_end = 2 * checkpoint_end + 1;
        }
    }
    if (count > MAX_LITERAL_BYTES) {
        show_error("bytevector literal too large");
        goto fail;
    }
    if (!bv) {
        bv = checked_malloc_flex(sizeof(*bv), count, 1);
        if (!bv) {
            show_error("bytevector literal: out of memory");
            return TOK_ERROR;
        }
        memcpy(bv->data, prefix, count);
    }
    bv->len = count;
    bytevec_register(bv);
    unsigned cell = alloc();
    CELL_TYPE(cell) = BT_BYTEVEC;
    CELL_PTR(cell) = bv;
    gc_note_external(cell);
    return cell;

fail:
    free(bv);
    return TOK_ERROR;
}

unsigned read_token(void)
{
    int c;
    for (;;) {
        c = reader_getchar();
        while (isspace(c))
            c = reader_getchar();

        // Comments
        if (c == ';') {
            while ((c = reader_getchar()) != '\n' && c != EOF)
                ;
            if (c == EOF)
                return TOK_EOF;
            continue;
        }

        if (c == EOF)
            return TOK_EOF;

        switch (c) {
        case '(':
            return TOK_OPEN;
        case ')':
            return TOK_CLOSE;
        case '.': {
            // A lone delimited '.' is the dotted-pair marker. "..." and
            // longer dot-initial identifiers ("...x") are ordinary tokens
            // that run to the next delimiter; ".5" starts a number.
            int c2 = reader_getchar();
            if (c2 == '.') {
                reader_ungetc(c2);
                return read_number_or_symbol_token(c);
            } else if (isdigit(c2)) {
                reader_ungetc(c2);
                return read_decimal_number();
            } else if (!is_delimiter(c2)) {
                // ".foo" is a symbol token, not the dotted-pair marker;
                // the marker must be delimiter-bounded on both sides
                reader_ungetc(c2);
                return read_number_or_symbol_token(c);
            }
            reader_ungetc(c2);
            return TOK_DOT;
        }
        case '\'':
            return TOK_QUOTE;
        case '`':
            return TOK_QUASIQUOTE;
        case ',': {
            c = reader_getchar();
            if (c == '@') {
                return TOK_UNQUOTE_SPLICING;
            }
            reader_ungetc(c);
            return TOK_UNQUOTE;
        }
        case '#': {
            c = reader_getchar();
            if (c == '(') {
                return TOK_VECTOR_OPEN;
            } else if (c == ';') {
                if (!read_datum_comment())
                    return TOK_ERROR;
                continue;
            } else if (c == '|') {
                if (!skip_nested_block_comment())
                    return TOK_ERROR;
                continue;
            } else if (c == '!') {
                unsigned datum = TOK_EOF;
                if (!read_reader_directive(&datum))
                    return TOK_ERROR;
                if (datum != TOK_EOF)
                    return datum;
                continue;
            } else if (c == '\\') {
                return read_character_literal();
            } else if (c == 't' || c == 'T') {
                return read_boolean_literal(true);
            } else if (c == 'f' || c == 'F') {
                return read_boolean_literal(false);
            } else if (c == 'x' || c == 'X' || c == 'o' || c == 'O' ||
                       c == 'b' || c == 'B' || c == 'd' || c == 'D' ||
                       c == 'e' || c == 'E' || c == 'i' || c == 'I') {
                return read_prefixed_number(c);
            } else if (c == 'u') {
                return read_bytevector_literal();
            } else if (isdigit(c)) {
                // Datum label: #n= or #n#
                int label = c - '0';
                while (isdigit(c = reader_getchar())) {
                    // Check for integer overflow before multiplication
                    int digit = c - '0';
                    if (label > (INT_MAX - digit) / 10) {
                        show_error("datum label too large");
                        return TOK_ERROR;
                    }
                    label = label * 10 + digit;
                }
                if (c == '=') {
                    // Define label: #n=<datum>
                    int idx = find_datum_label(label);
                    if (idx >= 0 && datum_labels[idx].defined) {
                        show_error("duplicate datum label #%d=", label);
                        return TOK_ERROR;
                    }
                    // Pre-allocate a cell for forward references
                    unsigned placeholder = alloc_cons(0, 0);
                    if (idx < 0) {
                        idx = add_datum_label(label);
                        if (idx < 0)
                            return TOK_ERROR;
                    }
                    datum_labels[idx].value = placeholder;
                    datum_labels[idx].defined = true;
                    // Read the datum
                    GC_GUARD;
                    gc_protect(&placeholder);
                    unsigned datum = read_obj();
                    gc_protect(&datum);
                    if (datum == TOK_ERROR)
                        return TOK_ERROR;
                    if (datum == TOK_EOF) {
                        show_error("unexpected end of file after datum label");
                        return TOK_ERROR;
                    }
                    if (datum == TOK_CLOSE || datum == TOK_DOT) {
                        show_error("datum label must be followed by an object");
                        return TOK_ERROR;
                    }
                    // A bare self-reference has no datum whose structure can
                    // be filled into the placeholder.  Treating it as the
                    // placeholder itself used to overwrite that placeholder
                    // with its initial empty-list contents, silently reading
                    // #n=#n# as ().  Cycles must be rooted in an actual
                    // compound datum, such as #n=(x . #n#).
                    if (datum == placeholder) {
                        show_error("datum label cannot directly reference itself");
                        return TOK_ERROR;
                    }
                    // Immediates and permanent cells (#t, #f, cached small
                    // integers) cannot hold forward references, and copying
                    // one into the placeholder would create an impostor -
                    // a fresh BT_ATOM cell carrying #t's slot is not #t.
                    if (!IS_CELL(datum) || datum < HEAP_RESERVED) {
                        datum_labels[idx].value = datum;
                        return datum_label_result(datum);
                    }
                    // Chained labels (#1=#2=<datum>): the datum is the inner
                    // label's object. Copying its contents would leave two
                    // cells owning the same external data and strand the
                    // inner label's references, so share the object instead
                    // and patch forward references to our placeholder.
                    if (cell_is_datum_label_value(datum)) {
                        datum_labels[idx].value = datum;
                        if (datum_labels[idx].referenced &&
                            !patch_datum_references(datum, placeholder, datum))
                            return TOK_ERROR;
                        return datum_label_result(datum);
                    }
                    resolve_datum_label_placeholder(placeholder, datum);
                    return datum_label_result(placeholder);
                } else if (c == '#') {
                    // Reference label: #n#
                    int idx = find_datum_label(label);
                    if (idx < 0) {
                        show_error("undefined datum label #%d#", label);
                        return TOK_ERROR;
                    }
                    datum_labels[idx].referenced = true;
                    return datum_label_result(datum_labels[idx].value);
                } else {
                    show_error("expected = or # after #%d", label);
                    return TOK_ERROR;
                }
            }
            return unknown_dispatch_syntax("#", c);
        }
        case '"':
            return read_string_literal();
        case '|':
            return read_escaped_identifier();
        default:
            return read_number_or_symbol_token(c);
        }
    }
}

// ============================================================================
// Object and List Reading
// ============================================================================

unsigned read_vector(void)
{
    GC_GUARD;
    enum { INLINE_COUNT = 8, CHUNK_SIZE = 64 };
    unsigned prefix[INLINE_COUNT];
    unsigned chunks = 0;
    unsigned chunk = 0;
    unsigned count = 0;

    for (;;) {
        unsigned elem = read_obj();
        if (elem == TOK_CLOSE)
            break;
        if (elem == TOK_ERROR)
            return TOK_ERROR;
        if (elem == TOK_EOF) {
            show_error("unexpected end of file in vector");
            return TOK_ERROR;
        }
        if (elem == TOK_DOT) {
            show_error("dot not allowed in vector literal");
            return TOK_ERROR;
        }

        if (count < INLINE_COUNT) {
            prefix[count] = elem;
            gc_protect(&prefix[count]);
        } else {
            if (count == INLINE_COUNT) {
                gc_protect(&chunks);
                gc_protect(&chunk);
            }
            // One rooted chunk replaces a temporary pair per element.
            unsigned index = (count - INLINE_COUNT) % CHUNK_SIZE;
            if (!index) {
                GC_GUARD;
                gc_protect(&elem);
                chunk = make_vector(CHUNK_SIZE, 0);
                if (chunk == TOK_ERROR)
                    return TOK_ERROR;
                chunks = alloc_cons(chunk, chunks);
            }
            vector_set_elem(chunk, index, elem);
        }
        count++;
    }

    if (count <= INLINE_COUNT)
        return make_vector_from_rooted_argv(count, prefix);

    unsigned vec = alloc_vector(count);
    if (vec == TOK_ERROR)
        return TOK_ERROR;
    unsigned *data = vector_data_ptr(vec);
    memcpy(data, prefix, sizeof(prefix));
    // The newest chunk is first and may be partially filled.
    unsigned end = count;
    unsigned len = (count - INLINE_COUNT - 1) % CHUNK_SIZE + 1;
    FORLIST(l, chunks) {
        end -= len;
        memcpy(data + end, vector_data_ptr(car(l)), len * sizeof(*data));
        len = CHUNK_SIZE;
    }
    return vec;
}

// Read the datum after a ' ` , or ,@ prefix and wrap it as (keyword datum).
static unsigned read_abbreviation(unsigned keyword, const char *name)
{
    unsigned datum = read_obj();
    if (datum == TOK_ERROR)
        return TOK_ERROR; // already reported
    if (datum == TOK_EOF) {
        show_error("unexpected end of file after %s", name);
        return TOK_ERROR;
    }
    if (datum == TOK_CLOSE || datum == TOK_DOT) {
        show_error("%s must be followed by an object", name);
        return TOK_ERROR;
    }
    GC_GUARD;
    gc_protect(&datum);
    unsigned args = alloc_cons(datum, 0);
    gc_protect(&args);
    return alloc_cons(keyword, args);
}

static unsigned read_obj_inner(void)
{
    unsigned tok = read_token();
    switch (tok) {
    case TOK_OPEN:
        return read_list();
    case TOK_VECTOR_OPEN:
        return read_vector();
    case TOK_QUOTE:
        return read_abbreviation(ctx.atom_quote, "quote");
    case TOK_QUASIQUOTE:
        return read_abbreviation(ctx.atom_quasiquote, "quasiquote");
    case TOK_UNQUOTE:
        return read_abbreviation(ctx.atom_unquote, "unquote");
    case TOK_UNQUOTE_SPLICING:
        return read_abbreviation(ctx.atom_unquote_splicing,
                                 "unquote-splicing");
    default:
        return tok;
    }
}

unsigned read_obj(void)
{
    if (reader_obj_depth >= READER_MAX_OBJECT_DEPTH || c_stack_exhausted()) {
        show_error("reader nesting too deep");
        return TOK_ERROR;
    }
    bool outermost = reader_obj_depth == 0;
    reader_obj_depth++;
    unsigned result = read_obj_inner();
    reader_obj_depth--;
    if (outermost && result == TOK_EOF)
        return CELL_EOF_OBJECT;
    return result;
}

// ============================================================================
// Source positions
// ============================================================================
//
// Backtraces and procedure names need to know where a procedure was read.
// Cells have no room for a position, so the reader records one in a side
// table for the few lists that matter: the body of every lambda,
// named-lambda, procedure define and named let (keyed by the body list,
// which both engines keep: the compiler sees it in compile_lambda, and an
// interpreter closure holds it), and every top-level list datum. The table is
// a weak_cell_map, so the collector forwards the keys as the cells move and
// drops an entry when its list dies - the source of a compiled form goes
// soon after compilation, an interpreted procedure's stays with the closure.
// A position recorded per cell rather than rebuilt per compile is what
// survives the collections that run between reading a batch of forms and
// compiling it.

#define SRC_LINE_BITS 24
#define SRC_FILE_SHIFT 32
#define SRC_FILE_BITS 11
#define SRC_NAME_SHIFT 43

static weak_cell_map source_positions;
static char *source_files[(1u << SRC_FILE_BITS) - 1];
static unsigned source_file_count;

// Filenames are interned: a code object keeps a pointer to its file's name
// for as long as the process runs, long after the reader's own copy is gone.
static unsigned source_file_id(const char *name)
{
    if (!name)
        return 0;
    unsigned id = 0;
    for (unsigned i = 0; i < source_file_count && !id; i++)
        if (strcmp(source_files[i], name) == 0)
            id = i + 1;
    if (!id &&
        source_file_count < sizeof(source_files) / sizeof(source_files[0])) {
        char *copy = strdup(name);
        if (copy) {
            source_files[source_file_count++] = copy;
            id = source_file_count;
        }
    }
    return id;
}

static void source_note(unsigned key, unsigned line, int64_t name)
{
    if (!IS_PAIR(key))
        return;
    uint64_t file = source_file_id(reader_filename);
    uint64_t packed = (line < (1u << SRC_LINE_BITS) ? line : 0) |
                      (file << SRC_FILE_SHIFT) |
                      ((uint64_t)(name + 1) << SRC_NAME_SHIFT);
    weak_cell_map_put(&source_positions, key, packed);
}

bool reader_source_info(unsigned key, source_info *out)
{
    uint64_t packed;
    if (!IS_PAIR(key) || !weak_cell_map_get(&source_positions, key, &packed))
        return false;
    unsigned file = (unsigned)(packed >> SRC_FILE_SHIFT) &
                    ((1u << SRC_FILE_BITS) - 1);
    out->file = file && file <= source_file_count ? source_files[file - 1]
                                                  : "?";
    out->line = (unsigned)(packed & ((1u << SRC_LINE_BITS) - 1));
    out->name = (int64_t)(packed >> SRC_NAME_SHIFT) - 1;
    return true;
}

void reader_source_alias(unsigned from, unsigned to)
{
    uint64_t packed;
    if (from != to && IS_PAIR(to) && IS_PAIR(from) &&
        weak_cell_map_get(&source_positions, from, &packed))
        weak_cell_map_put(&source_positions, to, packed);
}

void reader_source_name(unsigned body, unsigned name)
{
    uint64_t packed = 0;
    if (!IS_PAIR(body) || !IS_ATOM(name))
        return;
    if (weak_cell_map_get(&source_positions, body, &packed) &&
        (packed >> SRC_NAME_SHIFT) != 0)
        return;
    packed |= (uint64_t)(CELL_ID(name) + 1) << SRC_NAME_SHIFT;
    weak_cell_map_put(&source_positions, body, packed);
}

// Name an anonymous lambda form recorded earlier, as (define f (lambda ...))
// and a letrec binding (f (lambda ...)) do.
static void source_name_lambda(unsigned form, unsigned name)
{
    if (!IS_ATOM(name) || !IS_PAIR(form) || !IS_ATOM(car(form)) ||
        CELL_ID(car(form)) != ctx.kw_lambda || !IS_PAIR(cdr(form)))
        return;
    unsigned body = cddr(form);
    uint64_t packed;
    if (!IS_PAIR(body) ||
        !weak_cell_map_get(&source_positions, body, &packed) ||
        (packed >> SRC_NAME_SHIFT) != 0)
        return;
    packed |= (uint64_t)(CELL_ID(name) + 1) << SRC_NAME_SHIFT;
    weak_cell_map_put(&source_positions, body, packed);
}


// MIT lambda lists may carry #!optional and #!rest markers. Rather than teach
// both engines a new parameter kind, procedure creation lowers such a form:
//   (lambda (a #!optional b . r) body...) becomes
//   (lambda (a . %optargs)
//     (let* ((b (if (pair? %optargs) (car %optargs) '#!default))
//            (%optargs (if (pair? %optargs) (cdr %optargs) '()))
//            (r %optargs))  ; or a check that nothing is left over
//       body...))
// The markers are the reserved objects CELL_OPTIONAL_MARKER and
// CELL_REST_MARKER, and #!default is CELL_DEFAULT_OBJECT, which
// default-object? tests for.
static bool is_lambda_marker(unsigned x)
{
    return x == CELL_OPTIONAL_MARKER || x == CELL_REST_MARKER;
}

bool formals_have_optional(unsigned formals)
{
    // Dynamic eval may supply cyclic or arbitrarily long formals. The
    // ordinary formal validator reports cycles; do not loop while detecting
    // optional markers or silently miss one past a fixed traversal limit.
    if (!pair_chain_length_and_tail(formals, NULL, NULL))
        return false;
    while (IS_PAIR(formals)) {
        if (is_lambda_marker(car(formals)))
            return true;
        formals = cdr(formals);
    }
    return is_lambda_marker(formals);
}

static unsigned opt_list2(unsigned a, unsigned b)
{
    GC_GUARD;
    gc_protect(&a);
    gc_protect(&b);
    unsigned t = alloc_cons(b, 0);
    gc_protect(&t);
    return alloc_cons(a, t);
}

// Embed the primitive itself so lexical or global bindings cannot change the
// meaning of the generated argument processing.
static unsigned opt_primitive(int64_t id)
{
    GC_GUARD;
    unsigned prim = mk_primop(id);
    gc_protect(&prim);
    return opt_list2(core_alias_cell(CF_QUOTE), prim);
}

// (if (pair? %optargs) (<op> %optargs) <fallback>)
static unsigned opt_step(int64_t op, unsigned fallback, unsigned optargs)
{
    GC_GUARD;
    gc_protect(&optargs);
    unsigned a = 0, b = 0, c = 0;
    gc_protect(&fallback);
    gc_protect(&a);
    gc_protect(&b);
    gc_protect(&c);
    a = opt_primitive(PCONSP);
    a = opt_list2(a, optargs);
    b = opt_primitive(op);
    b = opt_list2(b, optargs);
    c = alloc_cons(fallback, 0);
    c = alloc_cons(b, c);
    c = alloc_cons(a, c);
    return alloc_cons(core_alias_cell(CF_IF), c);
}

// (quote <datum>)
static unsigned opt_quote(unsigned datum)
{
    return opt_list2(core_alias_cell(CF_QUOTE), datum);
}

static unsigned opt_binding(unsigned var, unsigned init)
{
    return opt_list2(var, init);
}

// Cache only atom IDs, not heap cells, keyed weakly by the source formals.
// Re-evaluating the same datum then reuses its private identifiers without
// retaining the source or growing the fixed atom table on every evaluation.
static weak_cell_map optional_formal_names;
static weak_cell_map optional_formal_arities;

bool lowered_optional_max_arity(unsigned params, unsigned *max)
{
    uint64_t value;
    if (!IS_CELL(params) ||
        !weak_cell_map_get(&optional_formal_arities, params, &value))
        return false;
    *max = (unsigned)value;
    return true;
}

static unsigned opt_symbol_from_id(unsigned id)
{
    unsigned sym = alloc();
    CELL_TYPE(sym) = BT_ATOM;
    CELL_ID(sym) = id;
    return sym;
}

// Rewrites formals_cell, a pair whose car is the formals and whose cdr is the
// body. Returns false on a malformed lambda list.
static bool rewrite_optional_lambda(unsigned formals_cell)
{
    GC_GUARD;
    unsigned formals = car(formals_cell);
    unsigned body = cdr(formals_cell);
    unsigned req = 0, req_tail = 0, binds = 0, binds_tail = 0;
    unsigned rest_var = 0, node = 0, tmp = 0, init = 0, p = 0;
    unsigned optargs = 0, optcheck = 0, item = 0, names = 0;
    gc_protect(&formals_cell);
    gc_protect(&formals);
    gc_protect(&body);
    gc_protect(&req);
    gc_protect(&req_tail);
    gc_protect(&binds);
    gc_protect(&binds_tail);
    gc_protect(&rest_var);
    gc_protect(&node);
    gc_protect(&tmp);
    gc_protect(&init);
    gc_protect(&p);
    gc_protect(&optargs);
    gc_protect(&optcheck);
    gc_protect(&item);
    gc_protect(&names);
    uint64_t cached_names;
    if (IS_PAIR(formals) &&
        weak_cell_map_get(&optional_formal_names, formals, &cached_names)) {
        optargs = opt_symbol_from_id((unsigned)(cached_names >> 32));
        optcheck = opt_symbol_from_id((unsigned)cached_names);
    } else {
        // Distinct spellings avoid clustering in the fixed-size atom table;
        // identity is still supplied by uninterning.
        static uint64_t optional_serial = 0;
        char name[64];
        uint64_t serial = optional_serial++;
        snprintf(name, sizeof(name), "%%optargs%llu", (unsigned long long)serial);
        optargs = make_uninterned_symbol(name);
        snprintf(name, sizeof(name), "%%optcheck%llu", (unsigned long long)serial);
        optcheck = make_uninterned_symbol(name);
        if (IS_PAIR(formals)) {
            cached_names = ((uint64_t)CELL_ID(optargs) << 32) |
                           (unsigned)CELL_ID(optcheck);
            weak_cell_map_put(&optional_formal_names, formals, cached_names);
        }
    }

    unsigned max_arity = 0, optional_count = 0;
    int mode = 0; // 0 required, 1 optional
    for (p = formals; IS_PAIR(p); p = cdr(p)) {
        item = car(p);
        if (item == CELL_OPTIONAL_MARKER) {
            if (mode != 0)
                return false;
            mode = 1;
            continue;
        }
        if (item == CELL_REST_MARKER) {
            if ((mode == 1 && optional_count == 0) || !IS_PAIR(cdr(p)) || cddr(p) ||
                !identifier_valid(cadr(p)))
                return false;
            rest_var = cadr(p);
            names = alloc_cons(rest_var, names);
            p = 0;
            break;
        }
        if (!identifier_valid(item))
            return false;
        names = alloc_cons(item, names);
        max_arity++;
        if (mode == 0) {
            node = alloc_cons(item, 0);
            if (req_tail) cell_set_cdr(req_tail, node); else req = node;
            req_tail = node;
            continue;
        }
        optional_count++;
        // (item (if (pair? %optargs) (car %optargs) '#!default))
        tmp = opt_quote(CELL_DEFAULT_OBJECT);
        init = opt_step(PCAR, tmp, optargs);
        tmp = opt_binding(item, init);
        node = alloc_cons(tmp, 0);
        if (binds_tail) cell_set_cdr(binds_tail, node); else binds = node;
        binds_tail = node;
        // (%optargs (if (pair? %optargs) (cdr %optargs) '()))
        tmp = opt_quote(0);
        init = opt_step(PCDR, tmp, optargs);
        tmp = opt_binding(optargs, init);
        node = alloc_cons(tmp, 0);
        cell_set_cdr(binds_tail, node);
        binds_tail = node;
    }
    if (p) { // dotted rest variable
        if (!identifier_valid(p))
            return false;
        rest_var = p;
        names = alloc_cons(rest_var, names);
    }
    if ((mode == 1 && optional_count == 0) || !lambda_params_valid(names))
        return false;
    if (rest_var) {
        tmp = opt_binding(rest_var, optargs);
    } else {
        // Signal excess arguments without relying on a user-visible helper.
        init = alloc_cons(optargs, 0);
        tmp = make_string_copy("Too many arguments supplied to procedure:");
        init = alloc_cons(tmp, init);
        tmp = opt_primitive(PERROR);
        init = alloc_cons(tmp, init);
        tmp = opt_primitive(PCONSP);
        tmp = opt_list2(tmp, optargs);
        node = alloc_cons(CELL_ATOM_FALSE, 0);
        init = alloc_cons(init, node);
        init = alloc_cons(tmp, init);
        init = alloc_cons(core_alias_cell(CF_IF), init);
        tmp = opt_binding(optcheck, init);
    }
    node = alloc_cons(tmp, 0);
    if (binds_tail) cell_set_cdr(binds_tail, node); else binds = node;

    tmp = alloc_cons(binds, body);
    tmp = alloc_cons(core_alias_cell(CF_LETSTAR), tmp);
    tmp = alloc_cons(tmp, 0);
    if (req_tail) {
        cell_set_cdr(req_tail, optargs);
        formals = req;
    } else {
        formals = optargs;
    }
    if (!rest_var)
        weak_cell_map_put(&optional_formal_arities, formals, max_arity);
    cell_set_car(formals_cell, formals);
    cell_set_cdr(formals_cell, tmp);
    return true;
}

// Lower into fresh list cells only when a procedure is executed or compiled.
// Reading a datum must leave the original syntax intact.
bool lower_optional_formals(unsigned *params, unsigned *body)
{
    if (!formals_have_optional(*params))
        return true;
    GC_GUARD;
    gc_protect(params);
    gc_protect(body);
    unsigned original_body = *body;
    gc_protect(&original_body);
    unsigned cell = alloc_cons(*params, *body);
    gc_protect(&cell);
    if (!rewrite_optional_lambda(cell)) {
        show_error("invalid #!optional lambda list");
        return false;
    }
    *params = car(cell);
    *body = cdr(cell);
    reader_source_alias(original_body, *body);
    return true;
}

// Called for each list as it is completed; line is where it opened.
static unsigned source_note_list(unsigned list, int line)
{
    GC_GUARD;
    gc_protect(&list);
    if (!IS_PAIR(list) || line <= 0)
        return list;
    unsigned l = (unsigned)line;
    if (reader_obj_depth == 1)
        source_note(list, l, -1); // a top-level datum
    unsigned head = car(list);
    if (!IS_ATOM(head) || !IS_PAIR(cdr(list)))
        return list;
    static int64_t named_lambda_id = -1, letrec_star_id = -1;
    if (named_lambda_id < 0) {
        named_lambda_id = intern("named-lambda");
        letrec_star_id = intern("letrec*");
    }
    int64_t kw = CELL_ID(head);
    unsigned second = cadr(list);
    if (kw == ctx.kw_lambda) {
        source_note(cddr(list), l, -1);
    } else if (kw == named_lambda_id || kw == ctx.kw_define) {
        if (IS_PAIR(second) && IS_ATOM(car(second)))
            source_note(cddr(list), l, CELL_ID(car(second)));
        else if (kw == ctx.kw_define && IS_ATOM(second) &&
                 IS_PAIR(cddr(list)))
            source_name_lambda(caddr(list), second);
    } else if (kw == ctx.kw_let && IS_ATOM(second) && second != 0) {
        if (IS_PAIR(cddr(list)))
            source_note(cdddr(list), l, CELL_ID(second));
    }
    // MIT names letrec-bound lambdas but leaves let-bound ones anonymous.
    if (kw == ctx.kw_letrec || kw == letrec_star_id) {
        unsigned bindings = second;
        for (unsigned depth = 0; IS_PAIR(bindings) && depth < 10000;
             bindings = cdr(bindings), depth++) {
            unsigned b = car(bindings);
            if (IS_PAIR(b) && IS_PAIR(cdr(b)))
                source_name_lambda(cadr(b), car(b));
        }
    }
    return list;
}

unsigned read_list(void)
{
    GC_GUARD;
    unsigned head = 0, tail = 0;
    gc_protect(&head);
    gc_protect(&tail);
    int start_line = reader_line;

    for (;;) {
        unsigned item = read_obj();
        gc_protect(&item);
        if (item == TOK_ERROR)
            return TOK_ERROR;
        if (item == TOK_CLOSE)
            return source_note_list(head, start_line);
        if (item == TOK_EOF) {
            show_error("unexpected end of file in list");
            return TOK_ERROR;
        }
        if (item != TOK_DOT) {
            list_append(&head, &tail, item);
            gc_unprotect(1);
            continue;
        }

        gc_unprotect(1);
        if (!tail) {
            show_error("a dot must follow an object");
            return TOK_ERROR;
        }

        unsigned rest = read_obj();
        gc_protect(&rest);
        if (rest == TOK_ERROR)
            return TOK_ERROR;
        if (rest == TOK_DOT || rest == TOK_CLOSE) {
            show_error("a dot must be followed by an object");
            return TOK_ERROR;
        }
        if (rest == TOK_EOF) {
            show_error("unexpected end of file after dot");
            return TOK_ERROR;
        }

        unsigned end = read_obj();
        if (end != TOK_CLOSE) {
            show_error("only one object may follow a dot");
            return TOK_ERROR;
        }
        cell_set_cdr(tail, rest);
        return source_note_list(head, start_line);
    }
}

void reader_reset_labels(void)
{
    reset_datum_labels();
    reader_pushback_len = 0;
    reader_history_len = 0;
}

void reader_recover_after_panic(void)
{
    // A lisp_panic longjmp out of a read skips read_obj's depth bookkeeping
    // and read_obj_from_port's save/restore. Left alone, reader_obj_depth
    // stays positive, so every later top-level read treats EOF as nested and
    // returns the raw TOK_EOF token instead of the EOF object.
    if (reader_port) {
        // Keep the interrupted port's peeked bytes: they were physically
        // consumed from the FILE* and live only in the reader's buffers.
        port_reader_state *ps = port_state_find(reader_port);
        if (ps) {
            ps->pos = ftell(reader_port);
            ps->line = reader_line;
            ps->col = reader_col;
            COPY_CHAR_STATES(ps->pushback, reader_pushback,
                             reader_pushback_len);
            COPY_CHAR_STATES(ps->history, reader_history, reader_history_len);
            ps->pushback_len = reader_pushback_len;
            ps->history_len = reader_history_len;
            ps->fold_case = reader_fold_case;
        }
    }
    reader_port = NULL;
    reader_mem_active = false;
    reader_mem_data = NULL;
    reader_obj_depth = 0;
    reset_datum_labels();
    reader_pushback_len = 0;
    reader_history_len = 0;
    reader_fold_case = true;
}

static unsigned read_obj_from_port(FILE *port, bool keep_position,
                                   bool *no_fold_case)
{
    FILE *old_port = reader_port;
    int old_line = reader_line;
    int old_col = reader_col;
    reader_char_state old_pushback[READER_PUSHBACK_CAP];
    reader_char_state old_history[READER_HISTORY_CAP];
    int old_pushback_len = reader_pushback_len;
    int old_history_len = reader_history_len;
    bool old_fold_case = reader_fold_case;
    COPY_CHAR_STATES(old_pushback, reader_pushback, old_pushback_len);
    COPY_CHAR_STATES(old_history, reader_history, old_history_len);

    bool old_mem_active = reader_mem_active;
    reader_mem_active = false;
    reader_port = port;
    port_reader_state *ps = port_state_find(port);
    if (!ps)
        ps = port_state_create(port);
    long port_pos = ftell(port);
    // If the underlying stream moved since the reader last touched it
    // (external read or seek), the saved pushback no longer applies
    if (!(port_pos < 0 || ps->pos < 0 || port_pos == ps->pos))
        port_state_reset(ps);
    reader_line = ps->line;
    reader_col = ps->col;
    COPY_CHAR_STATES(reader_pushback, ps->pushback, ps->pushback_len);
    COPY_CHAR_STATES(reader_history, ps->history, ps->history_len);
    reader_pushback_len = ps->pushback_len;
    reader_history_len = ps->history_len;
    reader_fold_case = no_fold_case ? !*no_fold_case : ps->fold_case;
    reset_datum_labels();
    unsigned result = read_obj();
    if (ferror(port)) {
        show_error("read: input error");
        result = TOK_ERROR;
    }
    ps->pos = ftell(port);
    ps->line = reader_line;
    ps->col = reader_col;
    COPY_CHAR_STATES(ps->pushback, reader_pushback, reader_pushback_len);
    COPY_CHAR_STATES(ps->history, reader_history, reader_history_len);
    ps->pushback_len = reader_pushback_len;
    ps->history_len = reader_history_len;
    ps->fold_case = reader_fold_case;
    if (no_fold_case)
        *no_fold_case = !reader_fold_case;

    reader_port = old_port;
    reader_mem_active = old_mem_active;
    reader_line = keep_position ? ps->line : old_line;
    reader_col = keep_position ? ps->col : old_col;
    reader_fold_case = old_fold_case;
    COPY_CHAR_STATES(reader_pushback, old_pushback, old_pushback_len);
    COPY_CHAR_STATES(reader_history, old_history, old_history_len);
    reader_pushback_len = old_pushback_len;
    reader_history_len = old_history_len;
    return result;
}

unsigned read_obj_port(FILE *port)
{
    return read_obj_from_port(port, false, NULL);
}

unsigned read_obj_from_memory(const char *data, size_t len, size_t *consumed,
                              bool *no_fold_case)
{
    FILE *old_port = reader_port;
    int old_line = reader_line;
    int old_col = reader_col;
    reader_char_state old_pushback[READER_PUSHBACK_CAP];
    reader_char_state old_history[READER_HISTORY_CAP];
    int old_pushback_len = reader_pushback_len;
    int old_history_len = reader_history_len;
    bool old_fold_case = reader_fold_case;
    const char *old_mem_data = reader_mem_data;
    size_t old_mem_len = reader_mem_len;
    size_t old_mem_pos = reader_mem_pos;
    bool old_mem_active = reader_mem_active;
    COPY_CHAR_STATES(old_pushback, reader_pushback, old_pushback_len);
    COPY_CHAR_STATES(old_history, reader_history, old_history_len);

    reader_port = NULL;
    reader_mem_data = data;
    reader_mem_len = len;
    reader_mem_pos = 0;
    reader_mem_active = true;
    reader_line = 1;
    reader_col = 0;
    reader_pushback_len = 0;
    reader_history_len = 0;
    reader_fold_case = !*no_fold_case;
    reset_datum_labels();
    unsigned result = read_obj();
    // Bytes the reader peeked and pushed back were not consumed.
    *consumed = reader_mem_pos - (size_t)reader_pushback_len;
    *no_fold_case = !reader_fold_case;

    reader_port = old_port;
    reader_mem_data = old_mem_data;
    reader_mem_len = old_mem_len;
    reader_mem_pos = old_mem_pos;
    reader_mem_active = old_mem_active;
    reader_line = old_line;
    reader_col = old_col;
    reader_fold_case = old_fold_case;
    COPY_CHAR_STATES(reader_pushback, old_pushback, old_pushback_len);
    COPY_CHAR_STATES(reader_history, old_history, old_history_len);
    reader_pushback_len = old_pushback_len;
    reader_history_len = old_history_len;
    return result;
}

unsigned read_obj_stdin(void)
{
    return read_obj_from_port(stdin, true, NULL);
}

unsigned read_obj_repl(FILE *port)
{
    return read_obj_from_port(port, true, NULL);
}

size_t reader_port_pending_bytes(FILE *port)
{
    if (reader_port == port)
        return (size_t)reader_pushback_len;
    port_reader_state *ps = port_state_find(port);
    return ps ? (size_t)ps->pushback_len : 0;
}

int reader_port_getc(FILE *port)
{
    bool active = reader_port == port;
    if (active && reader_pushback_len > 0) {
        reader_char_state state = reader_pushback[--reader_pushback_len];
        int c = state.c;
        advance_position_for_char(c, &reader_line, &reader_col);
        reader_record_history(state);
        return c;
    }
    port_reader_state *ps = active ? NULL : port_state_find(port);
    if (ps && ps->pushback_len > 0) {
        reader_char_state state = ps->pushback[--ps->pushback_len];
        int c = state.c;
        advance_position_for_char(c, &ps->line, &ps->col);
        port_state_record_history(ps, state);
        return c;
    }
    // Create the state before fetching, so its one ftell sees the stream
    // where it is now and the byte below can be counted on top of it.
    if (!active && !ps)
        ps = port_state_create(port);

    int c = getc_unlocked(port);
    if (c == EOF)
        return EOF;

    if (active) {
        reader_char_state state = {c, reader_line, reader_col};
        advance_position_for_char(c, &reader_line, &reader_col);
        reader_record_history(state);
        return c;
    }

    reader_char_state state = {c, ps->line, ps->col};
    advance_position_for_char(c, &ps->line, &ps->col);
    port_state_record_history(ps, state);
    if (ps->pos >= 0)
        ps->pos++;
    return c;
}

int reader_port_peekc(FILE *port)
{
    bool active = reader_port == port;
    if (active && reader_pushback_len > 0)
        return reader_pushback[reader_pushback_len - 1].c;
    port_reader_state *ps = active ? NULL : port_state_find(port);
    if (ps && ps->pushback_len > 0)
        return ps->pushback[ps->pushback_len - 1].c;

    int c = getc_unlocked(port);
    if (c != EOF && ungetc(c, port) == EOF)
        return EOF;
    return c;
}

void reader_port_note_bytes_read(FILE *port, size_t count)
{
    if (count == 0 || reader_port == port)
        return;
    port_reader_state *ps = port_state_find(port);
    if (ps && ps->pos >= 0)
        ps->pos += (long)count;
}

bool reader_port_ungetc(FILE *port, int c)
{
    if (c == EOF)
        return true;

    if (reader_port == port) {
        if (reader_pushback_len >= READER_PUSHBACK_CAP ||
            reader_history_len == 0)
            return false;
        reader_char_state state = reader_history[reader_history_len - 1];
        if (state.c != c)
            return false;
        reader_history_len--;
        reader_pushback[reader_pushback_len++] = state;
        reader_line = state.line_before;
        reader_col = state.col_before;
        return true;
    }

    port_reader_state *ps = port_state_find(port);
    if (!ps || ps->pushback_len >= READER_PUSHBACK_CAP ||
        ps->history_len == 0)
        return false;
    reader_char_state state = ps->history[ps->history_len - 1];
    if (state.c != c)
        return false;
    ps->history_len--;
    ps->pushback[ps->pushback_len++] = state;
    ps->line = state.line_before;
    ps->col = state.col_before;
    return true;
}

bool reader_port_unget_bytes(FILE *port, const char *bytes, size_t length)
{
    if (length == 0)
        return true;
    const reader_char_state *history;
    int history_len, pushback_len;
    if (reader_port == port) {
        history = reader_history;
        history_len = reader_history_len;
        pushback_len = reader_pushback_len;
    } else {
        port_reader_state *ps = port_state_find(port);
        if (!ps)
            return false;
        history = ps->history;
        history_len = ps->history_len;
        pushback_len = ps->pushback_len;
    }
    if (length > (size_t)history_len ||
        length > (size_t)(READER_PUSHBACK_CAP - pushback_len))
        return false;
    for (size_t i = 0; i < length; i++) {
        if (history[(size_t)history_len - length + i].c !=
            (unsigned char)bytes[i])
            return false;
    }
    for (size_t i = length; i > 0; i--) {
        if (!reader_port_ungetc(port, (unsigned char)bytes[i - 1]))
            return false; // Preflight guarantees this cannot fail.
    }
    return true;
}

void reader_forget_port(FILE *port)
{
    port_reader_state **link = &port_states;
    while (*link) {
        if ((*link)->port == port) {
            port_reader_state *dead = *link;
            *link = dead->next;
            free(dead);
            break;
        }
        link = &(*link)->next;
    }
    if (reader_port == port) {
        reader_pushback_len = 0;
        reader_history_len = 0;
    }
}

// fopen(name, "r"), except that a directory counts as no file: MIT does not
// load one, and fopen succeeds on a directory on some systems.
static FILE *open_load_candidate(const char *name)
{
    FILE *f = fopen(name, "r");
    struct stat st;
    if (f && fstat(fileno(f), &st) == 0 && S_ISDIR(st.st_mode)) {
        fclose(f);
        return NULL;
    }
    return f;
}

// Open a file for load. Like MIT, a name that does not exist as given (or
// names a directory) is retried with ".scm" appended (unless it already ends
// in ".scm"). Returns the stream and sets *opened_name to a malloc'd copy of
// the name opened.
static FILE *open_load_file(const char *filename, char **opened_name)
{
    *opened_name = NULL;
    FILE *f = open_load_candidate(filename);
    if (f) {
        *opened_name = checked_string_copy(filename);
        if (!*opened_name) {
            fclose(f);
            return NULL;
        }
        return f;
    }
    size_t len = strlen(filename);
    if ((len >= 4 && strcmp(filename + len - 4, ".scm") == 0) ||
        len > SIZE_MAX - 5)
        return NULL;
    char *with_ext = checked_malloc_flex(0, len + 5, 1);
    if (!with_ext)
        return NULL;
    memcpy(with_ext, filename, len);
    memcpy(with_ext + len, ".scm", 5);
    f = open_load_candidate(with_ext);
    if (!f) {
        free(with_ext);
        return NULL;
    }
    *opened_name = with_ext;
    return f;
}

bool reader_read_file_forms(unsigned filename_cell, unsigned *forms_out)
{
    *forms_out = 0;
    const char *arg = require_string_ptr(filename_cell, "load");
    if (!arg)
        return false;
    // Copy the name: the string cell is not rooted while the file is read.
    char *filename = checked_string_copy(arg);
    if (!filename)
        return false;
    char *opened_name = NULL;
    FILE *f = open_load_file(filename, &opened_name);
    if (!f) {
        show_error("load: cannot open file: %s", filename);
        free(filename);
        return false;
    }
    free(filename);

    const char *old_filename = reader_get_filename();
    reader_set_filename(opened_name);
    reader_reset_position();

    GC_GUARD;
    unsigned forms = 0, forms_tail = 0;
    gc_protect(&forms);
    gc_protect(&forms_tail);
    bool ok = true;
    for (;;) {
        unsigned expr = read_obj_port(f);
        if (expr == TOK_ERROR) {
            ok = false;
            break;
        }
        if (is_eof_object(expr))
            break;
        if (expr == TOK_CLOSE || expr == TOK_DOT) {
            show_error("load: unexpected reader token");
            ok = false;
            break;
        }
        list_append(&forms, &forms_tail, expr);
    }
    reader_forget_port(f);
    if (fclose(f) != 0 && ok) {
        show_error("load: close failed");
        ok = false;
    }
    reader_set_filename(old_filename);
    reader_reset_position();
    free(opened_name);
    if (ok)
        *forms_out = forms;
    else if (!ctx.last_error[0])
        show_error("load failed");
    return ok;
}
