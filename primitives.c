/**
 * @file primitives.c
 * @brief Built-in primitive procedures - main dispatch
 *
 * This file contains the main dispatch function for primitives and remaining
 * operations not extracted to separate modules. Most primitives are now in:
 *
 * - prim_numeric.c: Arithmetic (+, -, *, /, mod, quotient, remainder, abs)
 * - prim_compare.c: Comparison operations (=, <, >, <=, >=, char/string
 * compare)
 * - prim_list.c: List operations (append, reverse)
 * - prim_string.c: String operations (string-append, substring)
 * - prim_type.c: Type predicates (number?, symbol?, etc.)
 * - prim_char.c: Character operations (char->integer, char predicates)
 * - prim_vector.c: Vector operations (make-vector, vector-ref, etc.)
 * - prim_math.c: Math functions (sqrt, sin, cos, floor, etc.)
 * - prim_io.c: I/O operations (read, write, display)
 * - prim_port.c: Port operations (open/close, string ports)
 * - prim_numtower.c: Numeric tower (complex, rational, exactness)
 */

#include "primitives.h"
#include "bytecode.h"
#include "feature_table.h"
#include "macros.h"
#include "prim_internal.h"
#include "utf8.h"
#include <dirent.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define PRIM_FNV_OFFSET_BASIS 14695981039346656037ull
#define PRIM_FNV_PRIME 1099511628211ull
#define JIFFIES_PER_SECOND 1000000000LL

extern char **environ;

// Command line args (set by main.c, defaults for test binaries)
int saved_argc __attribute__((weak)) = 0;
char **saved_argv __attribute__((weak)) = NULL;

// ============================================================================
// Local primitive helpers
// ============================================================================

// A byte argument, reported as MIT reports it: as argument argpos of who,
// which for some callers is the procedure MIT implements them with.
static bool expect_u8(unsigned value, int64_t *out, unsigned argpos,
                     const char *who)
{
    int64_t byte;
    if (!exact_int64_value(value, &byte)) {
        if (IS_BIGNUM(value))
            error_bad_range(value, argpos, who);
        else
            error_wrong_type(value, argpos, who);
        return false;
    }
    if (byte < 0 || byte > 255) {
        error_bad_range(value, argpos, who);
        return false;
    }
    *out = byte;
    return true;
}

static char *exact_integer_to_string(unsigned num, int radix)
{
    if (IS_FIXNUM(num) || IS_NUM(num)) {
        int64_t n = IS_FIXNUM(num) ? FIXNUM_VALUE(num) : CELL_ID(num);
        char buf[NUMBER_BUF_SIZE];
        if (radix == 10) {
            snprintf(buf, sizeof(buf), "%" PRId64, n);
        } else {
            char *p = buf + sizeof(buf) - 1;
            *p = '\0';
            bool neg = n < 0;
            uint64_t magnitude = neg ? -(uint64_t)n : (uint64_t)n;
            if (magnitude == 0) {
                *--p = '0';
            } else {
                while (magnitude > 0) {
                    int d = (int)(magnitude % (uint64_t)radix);
                    *--p = (d < 10) ? '0' + d : 'a' + d - 10;
                    magnitude /= (uint64_t)radix;
                }
            }
            if (neg)
                *--p = '-';
            memmove(buf, p, buf + sizeof(buf) - p);
        }
        return checked_string_copy(buf);
    }
    if (IS_BIGNUM(num)) {
        bignum *bn = get_bignum(num);
        return bn ? bn_to_string(bn, radix) : NULL;
    }
    return NULL;
}

static char *rational_to_string(unsigned num, int radix, bool *too_large)
{
    *too_large = false;
    char *numer = exact_integer_to_string(CELL_CAR(num), radix);
    char *denom = exact_integer_to_string(CELL_CDR(num), radix);
    if (!numer || !denom) {
        free(numer);
        free(denom);
        return NULL;
    }

    size_t numer_len = strlen(numer);
    size_t denom_len = strlen(denom);
    if (numer_len > SIZE_MAX - denom_len - 2) {
        free(numer);
        free(denom);
        *too_large = true;
        return NULL;
    }

    char *s = checked_malloc_flex(0, numer_len + denom_len + 2, 1);
    if (s) {
        memcpy(s, numer, numer_len);
        s[numer_len] = '/';
        memcpy(s + numer_len + 1, denom, denom_len + 1);
    }
    free(numer);
    free(denom);
    return s;
}

static bool parse_optional_radix(unsigned argc, unsigned *argv,
                                 const char *name, int *radix)
{
    *radix = 10;
    if (argc > 1) {
        int64_t radix64;
        if (!expect_exact_int64(argv[1], &radix64, name))
            return false;
        if (radix64 < 2 || radix64 > 36) {
            show_error("%s: radix must be between 2 and 36", name);
            return false;
        }
        *radix = (int)radix64;
    }
    return true;
}

static bytevec_data *bytevector_data_new(unsigned len)
{
    bytevec_data *bv = checked_malloc_flex(sizeof(bytevec_data), len, 1);
    if (bv) {
        bv->len = len;
        bytevec_register(bv);
    }
    return bv;
}

static unsigned make_bytevector_owned(bytevec_data *bv)
{
    unsigned cell = alloc();
    CELL_TYPE(cell) = BT_BYTEVEC;
    CELL_PTR(cell) = bv;
    gc_note_external(cell);
    return cell;
}

static unsigned make_bytevector_copy(const uint8_t *data, unsigned len,
                                     const char *name)
{
    bytevec_data *bv = bytevector_data_new(len);
    if (!bv) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    if (len > 0)
        memcpy(bv->data, data, len);
    return make_bytevector_owned(bv);
}

static unsigned make_bytevector_from_u8_argv(unsigned argc, unsigned *argv,
                                             const char *name)
{
    bytevec_data *bv = bytevector_data_new(argc);
    if (!bv) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    for (unsigned i = 0; i < argc; i++) {
        int64_t val;
        if (!expect_u8(argv[i], &val, 3, "bytevector-u8-set!")) {
            bytevec_unregister(bv);
            free(bv);
            return TOK_ERROR;
        }
        bv->data[i] = (uint8_t)val;
    }
    return make_bytevector_owned(bv);
}

static unsigned make_bytevector_filled(unsigned len, uint8_t fill,
                                       const char *name)
{
    bytevec_data *bv = bytevector_data_new(len);
    if (!bv) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    memset(bv->data, fill, len);
    return make_bytevector_owned(bv);
}

static bytevec_data *require_bytevector(unsigned value, const char *name);
static bool bytevector_length_fits(uint64_t len, const char *name,
                                   const char *noun);

static unsigned make_bytevector_append(unsigned argc, unsigned *argv,
                                       const char *name)
{
    unsigned total = 0;
    for (unsigned i = 0; i < argc; i++) {
        bytevec_data *src = require_bytevector(argv[i], name);
        if (!src)
            return TOK_ERROR;
        if (src->len > UINT_MAX - total) {
            show_error("%s: result too large", name);
            return TOK_ERROR;
        }
        total += src->len;
    }

    bytevec_data *bv = bytevector_data_new(total);
    if (!bv) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    unsigned pos = 0;
    for (unsigned i = 0; i < argc; i++) {
        bytevec_data *src = (bytevec_data *)CELL_PTR(argv[i]);
        if (!src->len)
            continue;
        memcpy(bv->data + pos, src->data, src->len);
        pos += src->len;
    }
    return make_bytevector_owned(bv);
}

// Output ports retain their chunks newest first. Assemble a snapshot
// backwards so neither a reversed list nor an argument array is needed.
static unsigned collect_bytevector_chunks(unsigned chunks)
{
    const char *name = "bytevector-append";
    // The chunk list is also returned by writes and can be mutated by a
    // caller. Keep the list-shape diagnostics of the former reverse call.
    if (!list_length_checked(chunks, NULL, "reverse"))
        return TOK_ERROR;
    unsigned total = 0;
    for (unsigned it = chunks; it; it = cdr(it)) {
        bytevec_data *src = require_bytevector(car(it), name);
        if (!src)
            return TOK_ERROR;
        if (src->len > UINT_MAX - total) {
            show_error("%s: result too large", name);
            return TOK_ERROR;
        }
        total += src->len;
    }

    bytevec_data *result = bytevector_data_new(total);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    while (chunks) {
        const bytevec_data *src = CELL_PTR(car(chunks));
        if (src->len) {
            total -= src->len;
            memcpy(result->data + total, src->data, src->len);
        }
        chunks = cdr(chunks);
    }
    return make_bytevector_owned(result);
}

static unsigned prepend_bytevector_chunks(unsigned source, unsigned tail)
{
    const bytevec_data *bytes = require_bytevector(source, "bytevector");
    if (!bytes)
        return TOK_ERROR;
    // The source cell may move, but its rooted payload stays in place.
    GC_GUARD;
    gc_protect(&source);
    gc_protect(&tail);
    for (unsigned i = 0; i < bytes->len; i++) {
        unsigned chunk = make_bytevector_copy(bytes->data + i, 1, "bytevector");
        if (chunk == TOK_ERROR)
            return TOK_ERROR;
        tail = alloc_cons(chunk, tail);
    }
    return tail;
}

static size_t read_binary_bytes(FILE *port, uint8_t *data, size_t count)
{
    size_t n = 0;
    size_t pending = reader_port_pending_bytes(port);
    if (pending > count)
        pending = count;
    while (n < pending) {
        int c = reader_port_getc(port);
        if (c == EOF)
            break;
        data[n++] = (uint8_t)c;
    }
    if (n < count) {
        size_t got = fread(data + n, 1, count - n, port);
        reader_port_note_bytes_read(port, got);
        n += got;
    }
    return n;
}

static unsigned read_bytevector_from_port(unsigned count_arg,
                                          unsigned port_arg,
                                          const char *name)
{
    int64_t count;
    if (!expect_nonneg_int64(count_arg, &count, name))
        return TOK_ERROR;
    if (!IS_INPORT(port_arg)) {
        show_error("%s: not an input port", name);
        return TOK_ERROR;
    }
    file_port *port = GET_FILE_PORT_PTR(port_arg);
    if (!file_port_well_formed(port) || !port->binary) {
        show_error("%s: not a binary input port", name);
        return TOK_ERROR;
    }
    if (!bytevector_length_fits((uint64_t)count, name, "count"))
        return TOK_ERROR;
    FILE *f = file_port_file(port_arg);
    if (!f) {
        show_error("%s: port is closed", name);
        return TOK_ERROR;
    }
    if (count == 0)
        return make_bytevector_copy(NULL, 0, name);
    if (feof(f) && !ferror(f) && !reader_port_pending_bytes(f))
        return CELL_EOF_OBJECT;

    size_t limit = (size_t)count;
    size_t capacity = limit < 8192 ? limit : 8192;
    bytevec_data *result = checked_malloc_flex(sizeof(*result), capacity, 1);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    size_t n = 0;
    for (;;) {
        size_t wanted = capacity - n;
        size_t received = read_binary_bytes(f, result->data + n, wanted);
        n += received;
        if (received < wanted || n == limit || ferror(f))
            break;
        // A full read does not set EOF when the file ends exactly here.
        if (reader_port_peekc(f) == EOF)
            break;

        // Grow only when there is another byte to read.
        size_t remaining = limit - capacity;
        capacity += capacity < remaining ? capacity : remaining;
        bytevec_data *larger =
            checked_realloc_size(result, sizeof(*result) + capacity);
        if (!larger) {
            free(result);
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        result = larger;
    }
    if (ferror(f)) {
        free(result);
        show_error("%s: read failed", name);
        return TOK_ERROR;
    }
    if (n == 0) {
        free(result);
        return CELL_EOF_OBJECT;
    }

    result->len = (unsigned)n;
    bytevec_register(result);
    return make_bytevector_owned(result);
}

// The most bytes make-string and make-bytevector will fill, and the most
// bits arithmetic-shift will shift a nonzero integer left by (a result of
// MAX_FILLED_BYTES bytes of limbs). Beyond this a request is a typo or
// fuzz input: malloc can grant terabytes through overcommit, and filling
// them then pages the machine into swap rather than failing.
#define MAX_FILLED_BYTES ((uint64_t)1 << 31)
#define MAX_SHIFT_BITS (MAX_FILLED_BYTES * 8)

static bool bytevector_length_fits(uint64_t len, const char *name,
                                   const char *noun)
{
    if (len <= UINT_MAX && len <= SIZE_MAX - sizeof(bytevec_data))
        return true;
    show_error("%s: %s too large", name, noun);
    return false;
}

static char *string_buffer_new(uint64_t len, const char *name,
                               const char *too_large_noun)
{
    if (len > SIZE_MAX - 1) {
        show_error("%s: %s too large", name, too_large_noun);
        return NULL;
    }
    size_t size = (size_t)len;
    char *s = checked_malloc_flex(0, size + 1, 1);
    if (!s)
        show_error("%s: out of memory", name);
    return s;
}

static bool utf8_encode_char(int code, char out[4], size_t *len,
                             const char *name)
{
    // Scheme strings are represented by NUL-terminated C buffers, so an
    // embedded U+0000 would make subsequent string operations truncate them.
    if (code == 0 || !scheme_utf8_encode_scalar((uint32_t)code, out, len)) {
        show_error("%s: character cannot be stored in a string", name);
        return false;
    }
    return true;
}

static bool utf8_decode_next(const char *s, size_t byte_len, size_t *offset,
                             int *code, const char *name)
{
    uint32_t scalar;
    const char *error_msg = NULL;
    if (!scheme_utf8_decode_next(s, byte_len, offset, &scalar, &error_msg)) {
        show_error("%s: %s", name, error_msg);
        return false;
    }
    *code = (int)scalar;
    return true;
}

static bool utf8_count_chars(const char *s, size_t *chars,
                             const char *name)
{
    const char *error_msg = NULL;
    if (scheme_utf8_count_chars(s, chars, &error_msg))
        return true;
    show_error("%s: %s", name, error_msg);
    return false;
}

static bool utf8_byte_offset_for_index(const char *s, size_t char_index,
                                       bool allow_end, size_t *byte_offset,
                                       const char *name)
{
    const char *error_msg = NULL;
    if (scheme_utf8_byte_offset_for_index(s, char_index, allow_end,
                                          byte_offset, &error_msg))
        return true;
    if (error_msg && strcmp(error_msg, "index out of bounds") == 0)
        error_bad_range_int((int64_t)char_index, 0, name);
    else
        show_error("%s: %s", name, error_msg);
    return false;
}

static bool utf8_range_offsets_with_length(const char *s, size_t char_len,
                                           int64_t start, int64_t end,
                                           size_t *start_byte, size_t *end_byte,
                                           const char *name)
{
    if (start < 0 || end < start || (uint64_t)end > char_len) {
        // As MIT: the end when it is past the string, else the start.
        if (end >= 0 && (uint64_t)end > char_len)
            error_bad_range_int(end, 0, name);
        else
            error_bad_range_int(start, 0, name);
        return false;
    }
    if (start == 0)
        *start_byte = 0;
    else if (!utf8_byte_offset_for_index(s, (size_t)start, true, start_byte,
                                         name))
        return false;
    if (start == end) {
        *end_byte = *start_byte;
        return true;
    }
    return utf8_byte_offset_for_index(s, (size_t)end, true, end_byte, name);
}

static bool utf8_range_offsets(const char *s, int64_t start, int64_t end,
                               size_t *start_byte, size_t *end_byte,
                               const char *name)
{
    size_t char_len;
    return utf8_count_chars(s, &char_len, name) &&
           utf8_range_offsets_with_length(s, char_len, start, end, start_byte,
                                          end_byte, name);
}

static unsigned make_char_list_from_string_range(unsigned argc, unsigned *argv,
                                                 const char *name)
{
    char *s = require_string_ptr(argv[0], name);
    if (!s)
        return TOK_ERROR;
    size_t char_len;
    if (!utf8_count_chars(s, &char_len, name))
        return TOK_ERROR;
    int64_t start = 0;
    int64_t end = (int64_t)char_len;
    if (argc > 1 && !expect_index_fixnum(argv[1], &start, name))
        return TOK_ERROR;
    if (argc > 2 && !expect_index_fixnum(argv[2], &end, name))
        return TOK_ERROR;
    if (start == end && (uint64_t)start <= char_len)
        return 0;
    size_t start_byte, end_byte;
    if (!utf8_range_offsets_with_length(s, char_len, start, end, &start_byte,
                                       &end_byte, name))
        return TOK_ERROR;
    GC_GUARD;
    // Primitive dispatch already roots the source and its string buffer.
    unsigned result = 0;
    gc_protect(&result);
    if (end_byte - start_byte == (uint64_t)(end - start)) {
        for (size_t cursor = end_byte; cursor > start_byte;) {
            unsigned ch = make_char((unsigned char)s[--cursor]);
            result = alloc_cons(ch, result);
        }
        return result;
    }
    // The string and both boundaries were validated above. Walk backward
    // over continuation bytes and prepend each decoded character.
    for (size_t cursor = end_byte; cursor > start_byte;) {
        size_t next = cursor;
        do {
            cursor--;
        } while (((unsigned char)s[cursor] & 0xC0) == 0x80);
        size_t offset = cursor;
        int code;
        if (!utf8_decode_next(s, next, &offset, &code, name))
            return TOK_ERROR;
        unsigned ch = make_char(code);
        result = alloc_cons(ch, result);
    }
    return result;
}

static unsigned make_char_vector_from_string_range(unsigned *argv)
{
    const char *name = "string->vector";
    const char *s = require_string_ptr(argv[0], name);
    int64_t start, end;
    size_t offset, end_byte;
    if (!s || !expect_nonneg_int64(argv[1], &start, name) ||
        !expect_nonneg_int64(argv[2], &end, name) ||
        !utf8_range_offsets(s, start, end, &offset, &end_byte, name))
        return TOK_ERROR;
    if ((uint64_t)(end - start) > UINT_MAX) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }

    GC_GUARD;
    // Primitive dispatch already roots the source and its string buffer.
    unsigned len = (unsigned)(end - start);
    unsigned vec = make_vector(len, 0);
    if (vec == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&vec);
    if (end_byte - offset == len) {
        // The validated range has exactly one byte per character.
        for (unsigned i = 0; i < len; i++) {
            unsigned ch = make_char((unsigned char)s[offset + i]);
            vector_set_elem(vec, i, ch);
        }
        return vec;
    }
    for (unsigned i = 0; i < len; i++) {
        int code;
        if (!utf8_decode_next(s, end_byte, &offset, &code, name))
            return TOK_ERROR;
        unsigned ch = make_char(code);
        vector_set_elem(vec, i, ch);
    }
    return vec;
}

static unsigned make_string_from_char_list(unsigned lst, const char *name,
                                           bool reverse)
{
    unsigned count = 0, checkpoint = lst;
    size_t total = 0;
    const char *encoding_error = NULL;
    bool non_character = false;
    unsigned it = lst;
    while (IS_PAIR(it)) {
        unsigned ch = car(it);
        if (!IS_CHAR(ch)) {
            non_character = true;
        } else if (!non_character && !encoding_error) {
            size_t width = scheme_utf8_scalar_width((uint32_t)CELL_ID(ch));
            if (!width)
                encoding_error = "character cannot be stored in a string";
            else if (width > SIZE_MAX - total - 1)
                encoding_error = "result too large";
            else
                total += width;
        }

        // Use Brent's checkpoints while measuring the encoded size.
        it = cdr(it);
        if (it == checkpoint) {
            show_error("%s: circular list", name);
            return TOK_ERROR;
        }
        if (list_checkpoint_due(++count))
            checkpoint = it;
    }
    // Preserve the precedence of shape, element-type, and encoding errors,
    // in MIT's words: it measures the list with length first.
    if (it) {
        error_wrong_type(lst, 0, "length");
        return TOK_ERROR;
    }
    if (non_character) {
        for (it = lst; IS_CHAR(car(it)); it = cdr(it))
            ;
        error_wrong_type(car(it), 0, name);
        return TOK_ERROR;
    }
    if (encoding_error) {
        show_error("%s: %s", name, encoding_error);
        return TOK_ERROR;
    }
    char *s = string_buffer_new(total, name, "result");
    if (!s)
        return TOK_ERROR;
    size_t i = reverse ? total : 0;
    if (total == count) {
        for (; lst; lst = cdr(lst))
            s[reverse ? --i : i++] = (char)CELL_ID(car(lst));
    } else {
        for (; lst; lst = cdr(lst)) {
            uint32_t ch = (uint32_t)CELL_ID(car(lst));
            if (reverse)
                i -= scheme_utf8_scalar_width(ch);
            size_t encoded_len;
            if (!utf8_encode_char((int)ch, s + i, &encoded_len, name)) {
                free(s);
                return TOK_ERROR;
            }
            if (!reverse)
                i += encoded_len;
        }
    }
    s[total] = '\0';
    return make_string_immutable_owned(s);
}

static unsigned string_from_display_forms(unsigned argc, unsigned *argv)
{
    for (unsigned i = 0; i < argc; i++) {
        if (IS_CHAR(argv[i]) &&
            !scheme_utf8_scalar_width((uint32_t)CELL_ID(argv[i]))) {
            show_error("string: character cannot be stored in a string");
            return TOK_ERROR;
        }
    }
    char *buf = NULL;
    size_t buf_len = 0;
    FILE *mem = open_memstream(&buf, &buf_len);
    if (!mem) {
        show_error("string: out of memory");
        return TOK_ERROR;
    }
    bool ok = true;
    for (unsigned i = 0; ok && i < argc; i++) {
        // A symbol contributes its name, even an uninterned one, which
        // display writes as #[uninterned-symbol N name].
        if (IS_ATOM(argv[i]) && argv[i] != ctx.atom_true &&
            argv[i] != ctx.atom_false && atom_is_valid(argv[i]))
            ok = fputs(ctx.atom_table[CELL_ID(argv[i])], mem) >= 0;
        else
            ok = display_obj_port_checked(argv[i], mem);
    }
    if (fclose(mem) != 0)
        ok = false;
    if (!ok) {
        free(buf);
        return TOK_ERROR;
    }
    return make_string_immutable_owned(buf);
}

static unsigned make_string_from_chars(unsigned count, const unsigned *chars,
                                       bool from_vector)
{
    const char *name = from_vector ? "list->string" : "string";
    const char *encoding_error = NULL;
    size_t total = 0;
    for (unsigned i = 0; i < count; i++) {
        if (!IS_CHAR(chars[i])) {
            if (from_vector)
                error_wrong_type(chars[i], 0, "vector->string");
            else
                show_error("string: argument is not a character");
            return TOK_ERROR;
        }
        // vector->string historically checked every element's type before
        // reporting encoding errors from list->string.
        if (encoding_error)
            continue;
        size_t encoded_len =
            scheme_utf8_scalar_width((uint32_t)CELL_ID(chars[i]));
        if (encoded_len && encoded_len <= SIZE_MAX - total - 1) {
            total += encoded_len;
            continue;
        }
        encoding_error = encoded_len ? "result too large" :
                                       "character cannot be stored in a string";
        if (!from_vector) {
            show_error("%s: %s", name, encoding_error);
            return TOK_ERROR;
        }
    }
    if (encoding_error) {
        show_error("%s: %s", name, encoding_error);
        return TOK_ERROR;
    }
    char *s = string_buffer_new(total, name, "result");
    if (!s)
        return TOK_ERROR;
    if (total == count) {
        for (unsigned i = 0; i < count; i++)
            s[i] = (char)CELL_ID(chars[i]);
        s[total] = '\0';
        return from_vector ? make_string_owned(s)
                           : make_string_immutable_owned(s);
    }
    size_t pos = 0;
    for (unsigned i = 0; i < count; i++) {
        size_t encoded_len;
        if (!utf8_encode_char((int)CELL_ID(chars[i]), s + pos, &encoded_len,
                              name)) {
            free(s);
            return TOK_ERROR;
        }
        pos += encoded_len;
    }
    s[pos] = '\0';
    return from_vector ? make_string_owned(s) : make_string_immutable_owned(s);
}

static unsigned make_string_from_vector_range(unsigned *argv)
{
    unsigned vec = argv[0];
    if (!IS_VECTOR(vec) || !vector_data_well_formed(GET_VECTOR_PTR(vec))) {
        show_error("vector->string: expected vector");
        return TOK_ERROR;
    }
    int64_t start, end;
    if (!expect_nonneg_int64(argv[1], &start, "vector->string") ||
        !expect_nonneg_int64(argv[2], &end, "vector->string"))
        return TOK_ERROR;
    if ((uint64_t)end > vector_len(vec)) {
        error_bad_range(argv[2], 0, "vector->string");
        return TOK_ERROR;
    }
    if (end < start) {
        error_bad_range(argv[1], 0, "vector->string");
        return TOK_ERROR;
    }
    unsigned count = (unsigned)(end - start);
    const unsigned *chars = count ? vector_data_ptr(vec) + start : NULL;
    return make_string_from_chars(count, chars, true);
}

static bool string_range_has_fixed_width(const char *start, size_t bytes,
                                         size_t count, size_t width)
{
    // With one byte per character, the total already proves ASCII.
    if (width == 1)
        return bytes == count;
    if (bytes % width || bytes / width != count)
        return false;
    for (size_t i = 0; i < bytes; i += width) {
        if (scheme_utf8_sequence_length((unsigned char)start[i]) != width)
            return false;
    }
    return true;
}

static void fill_utf8_chars(char *dst, size_t count, const char *encoded,
                            size_t width)
{
    if (width == 1) {
        memset(dst, (unsigned char)encoded[0], count);
        return;
    }
    if (!count)
        return;
    memcpy(dst, encoded, width);
    size_t total = count * width;
    // Each copy doubles the initialized prefix until the final partial copy.
    for (size_t filled = width; filled < total;) {
        size_t remaining = total - filled;
        size_t copy = remaining < filled ? remaining : filled;
        memcpy(dst + filled, dst, copy);
        filled += copy;
    }
}

static unsigned fill_string_range(unsigned argc, unsigned *argv,
                                  const char *name)
{
    // MIT reports a string argument that is not a string, or a constant
    // one, from its inner string-fill; the fill and the indices from
    // string-fill! itself.
    const char *inner = "string-fill";
    unsigned root = argv[0];
    char *s = require_string_ptr(root, inner);
    if (!s)
        return TOK_ERROR;
    if (string_cell_is_immutable(argv[0])) {
        error_wrong_type(argv[0], 0, inner); // a constant string: wrong type
        return TOK_ERROR;
    }
    int c;
    if (!expect_char_value(argv[1], &c, name))
        return TOK_ERROR;
    char encoded[4];
    size_t encoded_len;
    if (!utf8_encode_char(c, encoded, &encoded_len, name))
        return TOK_ERROR;
    size_t char_len;
    if (!utf8_count_chars(s, &char_len, name))
        return TOK_ERROR;
    int64_t start = 0;
    int64_t end = (int64_t)char_len;
    if (argc > 2 && !expect_index_fixnum(argv[2], &start, name))
        return TOK_ERROR;
    if (argc > 3 && !expect_index_fixnum(argv[3], &end, name))
        return TOK_ERROR;
    size_t start_byte, end_byte;
    if (!utf8_range_offsets_with_length(s, char_len, start, end, &start_byte,
                                       &end_byte, name))
        return TOK_ERROR;

    if (string_cell_is_view(root)) {
        unsigned depth = 0;
        while (string_cell_is_view(root) && depth++ < 1024) {
            string_view_data *view = (string_view_data *)CELL_PTR(root);
            if ((uint64_t)end > view->end - view->start ||
                view->start > (uint64_t)(INT64_MAX - end)) {
                show_error("%s: invalid string range", name);
                return TOK_ERROR;
            }
            start += (int64_t)view->start;
            end += (int64_t)view->start;
            root = view->parent;
        }
        if (string_cell_is_view(root) || depth >= 1024) {
            show_error("%s: invalid string view", name);
            return TOK_ERROR;
        }
        s = require_string_ptr(root, name);
        if (!s)
            return TOK_ERROR;
        if (string_cell_is_immutable(root)) {
            error_wrong_type(argv[0], 0, name); // MIT: a constant string is the wrong type
            return TOK_ERROR;
        }
        if (!utf8_range_offsets(s, start, end, &start_byte, &end_byte, name))
            return TOK_ERROR;
    }
    size_t fill_count = (size_t)(end - start);
    if (fill_count == 0)
        return 0;
    size_t removed = end_byte - start_byte;
    if (string_range_has_fixed_width(s + start_byte, removed, fill_count,
                                     encoded_len)) {
        fill_utf8_chars(s + start_byte, fill_count, encoded, encoded_len);
        string_views_refresh(root, (size_t)start, (size_t)end);
        return 0;
    }
    size_t old_byte_len = string_buffer_edit_length(s, end_byte);
    size_t inserted;
    if (!checked_flex_size(0, fill_count, encoded_len, &inserted) ||
        inserted > SIZE_MAX - (old_byte_len - removed) - 1) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }
    char *result = string_buffer_splice(s, old_byte_len, (size_t)start,
                                        start_byte, removed, NULL, inserted);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    fill_utf8_chars(result + start_byte, fill_count, encoded, encoded_len);
    CELL_PTR(root) = result;
    string_views_refresh(root, (size_t)start, (size_t)end);
    return 0;
}

static unsigned make_filled_string(unsigned len_arg, unsigned fill_arg,
                                   bool has_fill, const char *name)
{
    int64_t len;
    if (!expect_index_fixnum(len_arg, &len, name))
        return TOK_ERROR;
    int fill = ' ';
    if (has_fill) {
        if (!expect_char_value(fill_arg, &fill, name))
            return TOK_ERROR;
    }
    char encoded[4];
    size_t encoded_len;
    if (!utf8_encode_char(fill, encoded, &encoded_len, name))
        return TOK_ERROR;
    if ((uint64_t)len > (SIZE_MAX - 1) / encoded_len) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }
    if ((uint64_t)len * encoded_len > MAX_FILLED_BYTES) {
        show_error("%s: length too large", name);
        return TOK_ERROR;
    }
    size_t total = (size_t)len * encoded_len;
    char *s = string_buffer_new(total, name, "length");
    if (!s)
        return TOK_ERROR;
    fill_utf8_chars(s, (size_t)len, encoded, encoded_len);
    s[total] = '\0';
    return make_string_owned(s);
}

static unsigned make_symbol_from_string(unsigned str, const char *name);
static unsigned make_string_from_symbol(unsigned sym, const char *name);

// The name of a symbol, or NULL after an error if sym is not one.
static const char *require_symbol_name(unsigned sym, const char *name)
{
    if (IS_SYMBOL(sym) && atom_is_valid(sym))
        return ctx.atom_table[CELL_ID(sym)];
    error_wrong_type(sym, 0, name);
    return NULL;
}

static unsigned symbol_less(unsigned a, unsigned b)
{
    const char *left = require_symbol_name(a, "symbol<?");
    const char *right = left ? require_symbol_name(b, "symbol<?") : NULL;
    if (!right)
        return TOK_ERROR;
    // Byte order is code point order in UTF-8.
    return scheme_bool(strcmp(left, right) < 0);
}

static unsigned length_value(unsigned value, const char *name)
{
    if (IS_STRING(value)) {
        char *s = require_string_ptr(value, name);
        if (!s) {
            return TOK_ERROR;
        }
        size_t len;
        if (!utf8_count_chars(s, &len, name))
            return TOK_ERROR;
        return store(len);
    }
    if (IS_VECTOR(value))
        return store(vector_len(value));
    unsigned len = 0;
    if (!list_argument_length(value, &len, 0, name))
        return TOK_ERROR;
    return store(len);
}

static unsigned eq_value(unsigned arg1, unsigned arg2)
{
    return scheme_bool(values_eq(arg1, arg2));
}

bool values_eqv(unsigned arg1, unsigned arg2)
{
    if (values_eq(arg1, arg2))
        return true;
    if (!IS_CELL(arg1) || !IS_CELL(arg2))
        return false;
    if (CELL_TYPE(arg1) != CELL_TYPE(arg2))
        return false;
    switch (CELL_TYPE(arg1)) {
    case BT_BIGNUM: {
        bignum *a = get_bignum(arg1);
        bignum *b = get_bignum(arg2);
        return a && b && bn_cmp(a, b) == 0;
    }
    case BT_INEXACT: {
        // Bit equality distinguishes 0.0 from -0.0. As in MIT, two NaNs are
        // eqv only when they are the same object (values_eq above).
        if (CELL_ID(arg1) != CELL_ID(arg2))
            return false;
        double d;
        int64_t bits = CELL_ID(arg1);
        memcpy(&d, &bits, sizeof d);
        return !isnan(d);
    }
    case BT_RATIONAL:
    case BT_COMPLEX:
        return values_eqv(CELL_CAR(arg1), CELL_CAR(arg2)) &&
               values_eqv(CELL_CDR(arg1), CELL_CDR(arg2));
    default:
        return false;
    }
}

static unsigned eqv_value(unsigned arg1, unsigned arg2)
{
    return scheme_bool(values_eqv(arg1, arg2));
}

static unsigned pair_car(unsigned pair, const char *name)
{
    CHECK_PAIR(pair, name);
    return car(pair);
}

static unsigned pair_cdr(unsigned pair, const char *name)
{
    CHECK_PAIR(pair, name);
    return cdr(pair);
}

static unsigned set_pair_car(unsigned pair, unsigned value, const char *name)
{
    CHECK_PAIR(pair, name);
    cell_set_car(pair, value);
    return value;
}

static unsigned set_pair_cdr(unsigned pair, unsigned value, const char *name)
{
    CHECK_PAIR(pair, name);
    cell_set_cdr(pair, value);
    return value;
}

// Returns the last pair of a (possibly improper) list, rejecting cycles
// MIT/GNU Scheme's string-hash: FNV-1a over each character's minimal
// little-endian byte representation (code points, not UTF-8 bytes), kept
// to 32 bits after every byte.
static unsigned string_hash_fnv(unsigned str)
{
    const char *s = require_string_ptr(str, "string-hash");
    if (!s)
        return TOK_ERROR;
    size_t len = strlen(s);
    uint32_t hash = 2166136261u;
    size_t offset = 0;
    while (offset < len) {
        uint32_t code;
        if ((unsigned char)s[offset] < 0x80) {
            code = (unsigned char)s[offset++];
        } else if (!scheme_utf8_decode_next(s, len, &offset, &code, NULL)) {
            show_error("string-hash: invalid string");
            return TOK_ERROR;
        }
        do {
            hash = (hash ^ (code & 0xFF)) * 16777619u;
            code >>= 8;
        } while (code);
    }
    return store((int64_t)hash);
}

static unsigned string_length_value(unsigned str, const char *name)
{
    char *s = require_string_ptr(str, name);
    if (!s)
        return TOK_ERROR;
    size_t len;
    if (!utf8_count_chars(s, &len, name))
        return TOK_ERROR;
    return store(len);
}

// The finite character-set index holds sorted, disjoint [start,end) pairs.
// Check each pair as it is visited, without a linear pass over the index.
static bool char_range_member(const vector_data *ranges, int ch, bool *found,
                              const char *name)
{
    unsigned lo = 0, hi = ranges->len;
    while (lo < hi) {
        unsigned mid = lo + (hi - lo) / 2;
        unsigned range = ranges->data[mid];
        int64_t start, end;
        if (!IS_PAIR(range) || !exact_int64_value(CELL_CAR(range), &start) ||
            !exact_int64_value(CELL_CDR(range), &end)) {
            show_error("%s: invalid character range", name);
            return false;
        }
        if (ch < start)
            hi = mid;
        else if (ch >= end)
            lo = mid + 1;
        else {
            *found = true;
            return true;
        }
    }
    *found = false;
    return true;
}

// Copy plain substrings at byte boundaries. For slices and custom copiers
// collect character ranges in reverse order, then let Scheme run the copier
// after the scan, when we no longer hold the UTF-8 buffer.
static unsigned string_split_fields(unsigned *argv)
{
    const char *name = "%string-split-fields";
    const char *s = require_string_ptr(argv[0], name);
    if (!s)
        return TOK_ERROR;
    const vector_data *ranges = NULL;
    int delimiter = -1; // #f selects char-whitespace?
    if (IS_VECTOR(argv[1])) {
        ranges = GET_VECTOR_PTR(argv[1]);
        if (!vector_data_well_formed(ranges)) {
            show_error("%s: invalid range vector", name);
            return TOK_ERROR;
        }
    } else if (!IS_FALSE(argv[1]) && !expect_char_value(argv[1], &delimiter, name)) {
        return TOK_ERROR;
    }
    bool allow_runs = !IS_FALSE(argv[2]);
    bool copy = !IS_FALSE(argv[3]);
    // Primitive dispatch roots both external buffers across allocations.
    GC_GUARD;
    unsigned parts = 0, tail = 0, from = 0;
    gc_protect(&parts);
    gc_protect(&tail);
    gc_protect(&from);
    size_t len = scheme_utf8_byte_length(s), offset = 0;
    size_t start_byte = 0;
    int64_t start = 0;
    for (int64_t i = 0;; i++) {
        size_t end_byte = offset;
        bool done = offset == len;
        if (!done) {
            int ch;
            if (!utf8_decode_next(s, len, &offset, &ch, name))
                return TOK_ERROR;
            bool split;
            if (ranges) {
                if (!char_range_member(ranges, ch, &split, name))
                    return TOK_ERROR;
            } else {
                split = delimiter < 0 ? unicode_is_whitespace((uint32_t)ch)
                                      : ch == delimiter;
            }
            if (!split)
                continue;
        }
        if (!allow_runs || start != i) {
            if (copy) {
                char *field = checked_string_copy_len(s + start_byte,
                                                       end_byte - start_byte);
                if (!field) {
                    show_error("%s: out of memory", name);
                    return TOK_ERROR;
                }
                unsigned value = make_string_immutable_owned(field);
                if (value == TOK_ERROR)
                    return TOK_ERROR;
                list_append(&parts, &tail, value);
            } else {
                from = store(start);
                unsigned to = store(i);
                unsigned range = alloc_cons(from, to);
                parts = alloc_cons(range, parts);
            }
        }
        if (done)
            return parts;
        start = i + 1;
        start_byte = offset;
    }
}

static unsigned string_find_char(unsigned *argv, bool in_set, bool skip)
{
    const char *name = in_set ? "%string-find-char-in-set" : "%string-find-char-ci";
    const char *s = require_string_ptr(argv[0], name);
    if (!s)
        return TOK_ERROR;
    const vector_data *ranges = NULL;
    uint32_t folded = 0;
    if (in_set) {
        if (!IS_VECTOR(argv[1]) ||
            !vector_data_well_formed(GET_VECTOR_PTR(argv[1]))) {
            show_error("%s: expected range vector", name);
            return TOK_ERROR;
        }
        ranges = GET_VECTOR_PTR(argv[1]);
    } else {
        int target;
        if (!expect_char_value(argv[1], &target, name))
            return TOK_ERROR;
        // Use char-ci=?'s simple fold to preserve character indices.
        folded = unicode_simple_foldcase((uint32_t)target);
    }
    int64_t start, end;
    size_t first, last;
    if (!expect_nonneg_int64(argv[2], &start, name) ||
        !expect_nonneg_int64(argv[3], &end, name) ||
        !utf8_range_offsets(s, start, end, &first, &last, name))
        return TOK_ERROR;
    if (ranges && !ranges->len && !skip)
        return ctx.atom_false;

    bool backward = !IS_FALSE(argv[4]);
    while (first < last) {
        size_t pos = first;
        if (backward) {
            // The range is validated. Skip only continuation bytes.
            pos = last - 1;
            while (pos > first && ((unsigned char)s[pos] & 0xc0) == 0x80)
                pos--;
        }
        size_t next = pos;
        int ch;
        if (!utf8_decode_next(s, last, &next, &ch, name))
            return TOK_ERROR;
        bool found;
        if (ranges) {
            if (!char_range_member(ranges, ch, &found, name))
                return TOK_ERROR;
        } else {
            found = unicode_simple_foldcase((uint32_t)ch) == folded;
        }
        if (found != skip)
            return store(backward ? end - 1 : start);
        if (backward) {
            last = pos;
            end--;
        } else {
            first = next;
            start++;
        }
    }
    return ctx.atom_false;
}

// Two different characters can share a leading byte or a continuation
// byte. Count only complete matches, at the boundary just crossed.
static unsigned string_match_length(unsigned *argv)
{
    const char *a = require_string_ptr(argv[0], "string-length");
    size_t chars;
    if (!a || !utf8_count_chars(a, &chars, "string-length"))
        return TOK_ERROR;
    const char *b = require_string_ptr(argv[1], "string-length");
    if (!b || !utf8_count_chars(b, &chars, "string-length"))
        return TOK_ERROR;

    size_t count = 0;
    if (IS_FALSE(argv[2])) {
        while (*a && *a == *b) {
            a++;
            b++;
            count += ((unsigned char)*a & 0xc0) != 0x80;
        }
    } else {
        const char *x = a + scheme_utf8_byte_length(a);
        const char *y = b + scheme_utf8_byte_length(b);
        while (x > a && y > b && x[-1] == y[-1]) {
            x--;
            y--;
            count += ((unsigned char)*x & 0xc0) != 0x80;
        }
    }
    return store((int64_t)count);
}

static unsigned string_ref_value(unsigned str, unsigned index,
                                 const char *name)
{
    char *s = require_string_ptr(str, name);
    if (!s)
        return TOK_ERROR;
    int64_t idx;
    if (!expect_index_fixnum(index, &idx, name))
        return TOK_ERROR;
    uint32_t character;
    if (scheme_utf8_char_at(s, (size_t)idx, &character))
        return make_char((int)character);
    size_t byte_offset;
    if (!utf8_byte_offset_for_index(s, (size_t)idx, false, &byte_offset,
                                    name))
        return TOK_ERROR;
    // One character is at most four bytes; bounding the decode there keeps
    // string-ref from measuring the whole string with strlen.
    size_t decode_offset = byte_offset;
    size_t limit = byte_offset;
    while (limit < byte_offset + 4 && s[limit])
        limit++;
    int code;
    if (!utf8_decode_next(s, limit, &decode_offset, &code, name))
        return TOK_ERROR;
    return make_char(code);
}

static unsigned string_set_value(unsigned str, unsigned index,
                                 unsigned value, const char *name)
{
    char *s = require_string_ptr(str, name);
    if (!s)
        return TOK_ERROR;
    if (string_cell_is_immutable(str)) {
        error_wrong_type(str, 0, name); // MIT: a constant string is the wrong type
        return TOK_ERROR;
    }
    int64_t idx;
    if (!expect_index_fixnum(index, &idx, name))
        return TOK_ERROR;
    int c;
    if (!expect_char_value(value, &c, name))
        return TOK_ERROR;

    if (string_cell_is_view(str)) {
        unsigned root = str;
        int64_t absolute = idx;
        unsigned depth = 0;
        while (string_cell_is_view(root) && depth++ < 1024) {
            string_view_data *view = (string_view_data *)CELL_PTR(root);
            if (absolute < 0 ||
                (uint64_t)absolute >= view->end - view->start) {
                error_bad_range_int(idx, 0, name);
                return TOK_ERROR;
            }
            absolute += (int64_t)view->start;
            root = view->parent;
        }
        if (string_cell_is_view(root) || depth >= 1024) {
            show_error("%s: invalid string view", name);
            return TOK_ERROR;
        }
        // The codepoint and index are already validated C values. Continue
        // on the root string directly; boxing an index and recursively
        // calling this function could collect the unrooted character value.
        if (string_cell_is_immutable(root)) {
            error_wrong_type(str, 0, name); // MIT: a constant string is the wrong type
            return TOK_ERROR;
        }
        str = root;
        idx = absolute;
        s = require_string_ptr(str, name);
        if (!s)
            return TOK_ERROR;
    }
    char encoded[4];
    size_t encoded_len;
    if (!utf8_encode_char(c, encoded, &encoded_len, name))
        return TOK_ERROR;
    size_t start_byte;
    if (!utf8_byte_offset_for_index(s, (size_t)idx, false, &start_byte,
                                    name))
        return TOK_ERROR;
    // A UTF-8 scalar's encoding cannot prefix a different scalar. Compare
    // just that encoding before measuring or replacing the full buffer.
    if (strncmp(s + start_byte, encoded, encoded_len) == 0)
        return 0;
    size_t removed = 1;
    unsigned char lead = (unsigned char)s[start_byte];
    if (lead == 0 || lead >= 0x80) {
        size_t available = 0;
        while (available < 4 && s[start_byte + available])
            available++;
        removed = 0;
        int old_code;
        if (!utf8_decode_next(s + start_byte, available, &removed, &old_code,
                              name))
            return TOK_ERROR;
    }
    if (encoded_len == removed) {
        // Character boundaries and the registered string's size stay valid.
        memcpy(s + start_byte, encoded, encoded_len);
        string_views_replace_char(str, (size_t)idx, encoded, encoded_len);
        return 0;
    }
    // Splice the new encoding in place: only the tail moves, and the
    // buffer keeps its cached character count, so a loop of width-changing
    // sets does not rescan the whole string each time.
    size_t end_byte = start_byte + removed;
    size_t old_byte_len = string_buffer_edit_length(s, end_byte);
    if (encoded_len > SIZE_MAX - (old_byte_len - removed) - 1) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }
    char *result = string_buffer_splice(s, old_byte_len, (size_t)idx,
                                        start_byte, removed, encoded, encoded_len);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    CELL_PTR(str) = result;
    string_views_replace_char(str, (size_t)idx, encoded, encoded_len);
    return 0;
}

static unsigned string_copy_value(unsigned argc, unsigned *argv,
                                  const char *name)
{
    char *s = require_string_ptr(argv[0], name);
    if (!s)
        return TOK_ERROR;
    size_t char_len;
    if (!utf8_count_chars(s, &char_len, name))
        return TOK_ERROR;
    int64_t start = 0;
    int64_t end = (int64_t)char_len;
    if (argc > 1 && !expect_index_fixnum(argv[1], &start, name))
        return TOK_ERROR;
    if (argc > 2 && !expect_index_fixnum(argv[2], &end, name))
        return TOK_ERROR;
    size_t start_byte, end_byte;
    if (!utf8_range_offsets_with_length(s, char_len, start, end, &start_byte,
                                       &end_byte, name))
        return TOK_ERROR;
    char *copy = checked_string_copy_len(s + start_byte,
                                         end_byte - start_byte);
    if (!copy) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    return make_string_owned(copy);
}

// The ranges have already been validated and have the same byte length.
static bool same_utf8_boundaries(const char *a, const char *b, size_t len)
{
    for (size_t i = 0; i < len;) {
        size_t width = scheme_utf8_sequence_length((unsigned char)a[i]);
        if (width != scheme_utf8_sequence_length((unsigned char)b[i]))
            return false;
        i += width;
    }
    return true;
}

static unsigned string_copy_range_into(unsigned *argv, const char *name)
{
    unsigned dst = argv[0];
    const char *src = require_string_ptr(argv[2], name);
    if (!src)
        return TOK_ERROR;
    int64_t at, start, end;
    if (!expect_nonneg_int64(argv[1], &at, name) ||
        !expect_nonneg_int64(argv[3], &start, name) ||
        !expect_nonneg_int64(argv[4], &end, name))
        return TOK_ERROR;

    size_t src_start, src_end;
    if (!utf8_range_offsets(src, start, end, &src_start, &src_end, name))
        return TOK_ERROR;
    if (end - start > INT64_MAX - at) {
        show_error("%s: invalid indices", name);
        return TOK_ERROR;
    }
    int64_t next = at + (end - start);
    int64_t dst_start = at, dst_end = next;

    char *target = require_string_ptr(dst, name);
    if (!target)
        return TOK_ERROR;
    unsigned depth = 0;
    while (string_cell_is_view(dst)) {
        string_view_data *view = (string_view_data *)CELL_PTR(dst);
        if (++depth > 1024 ||
            (uint64_t)dst_end > view->end - view->start ||
            view->start > (uint64_t)(INT64_MAX - dst_end)) {
            show_error("%s: invalid destination range", name);
            return TOK_ERROR;
        }
        if (string_cell_is_immutable(dst)) {
            error_bad_range(argv[0], 0, name); // as MIT reports it
            return TOK_ERROR;
        }
        dst_start += (int64_t)view->start;
        dst_end += (int64_t)view->start;
        dst = view->parent;
        target = require_string_ptr(dst, name);
        if (!target)
            return TOK_ERROR;
    }
    if (string_cell_is_immutable(dst)) {
        error_bad_range(argv[0], 0, name); // as MIT reports it
        return TOK_ERROR;
    }

    size_t first, last;
    if (!utf8_range_offsets(target, dst_start, dst_end, &first, &last, name))
        return TOK_ERROR;
    size_t removed = last - first;
    size_t inserted = src_end - src_start;
    if (removed == inserted &&
        memcmp(target + first, src + src_start, inserted) == 0)
        return store(next);
    if (removed == inserted &&
        (removed == (uint64_t)(end - start) ||
         same_utf8_boundaries(target + first, src + src_start, inserted))) {
        // Even overlapping moves preserve the destination's cached offsets.
        memmove(target + first, src + src_start, inserted);
        string_views_refresh(dst, (size_t)dst_start, (size_t)dst_end);
        return store(next);
    }

    size_t old_len = string_buffer_edit_length(target, last);
    if (inserted > SIZE_MAX - (old_len - removed) - 1) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }
    // A splice can move both the allocation and its suffix. Snapshot just
    // the copied bytes when the source is that buffer. Slices own separate
    // bytes and are refreshed only after the splice finishes.
    const char *bytes = src + src_start;
    char *snapshot = NULL;
    if (src == target) {
        snapshot = checked_string_copy_len(bytes, inserted);
        if (!snapshot) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        bytes = snapshot;
    }
    char *result = string_buffer_splice(target, old_len, (size_t)dst_start,
                                        first, removed, bytes, inserted);
    free(snapshot);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    CELL_PTR(dst) = result;
    string_views_refresh(dst, (size_t)dst_start, (size_t)dst_end);
    return store(next);
}

static bytevec_data *require_bytevector(unsigned value, const char *name)
{
    if (!IS_BYTEVEC(value)) {
        show_error("%s: not a bytevector", name);
        return NULL;
    }
    bytevec_data *bv = (bytevec_data *)CELL_PTR(value);
    if (!bytevec_data_well_formed(bv)) {
        show_error("%s: invalid bytevector", name);
        return NULL;
    }
    return bv;
}

static bool bytevector_range_index(unsigned arg, int64_t *out, int64_t limit,
                                   unsigned argpos, const char *name);

// The index argument of bytevector-u8-ref and bytevector-u8-set!, which MIT
// reports as their second argument.
static bool bytevector_index(unsigned value, const bytevec_data *bv,
                             int64_t *idx, const char *name)
{
    return bytevector_range_index(value, idx, (int64_t)bv->len - 1, 2, name);
}

// One optional index of bytevector_bounded_range, at most limit. MIT's
// bytevector procedures (argpos > 0) call any index out of range that is not
// an exact integer below limit; its port and utf8 procedures (argpos 0) check
// an index fixnum, so a negative index or a bignum is the wrong type there.
static bool bytevector_range_index(unsigned arg, int64_t *out, int64_t limit,
                                   unsigned argpos, const char *name)
{
    if (!exact_int64_value(arg, out)) {
        if (IS_BIGNUM(arg) && argpos > 0)
            error_bad_range(arg, argpos, name);
        else
            error_wrong_type(arg, argpos, name);
        return false;
    }
    if (*out < 0 && argpos == 0) {
        error_wrong_type(arg, argpos, name);
        return false;
    }
    if (*out < 0 || *out > limit) {
        error_bad_range(arg, argpos, name);
        return false;
    }
    return true;
}

// Optional start and end arguments (argv[start_arg], argv[end_arg]) within
// [0, default_end], defaulting to all of it. A bad one is reported as MIT
// reports it, as the argument it is (start_arg + 1 or end_arg + 1), or as
// "an argument", with MIT's index-fixnum check, when ordinal is false.
static bool bytevector_bounded_range(unsigned argc, unsigned *argv,
                                     unsigned start_arg, unsigned end_arg,
                                     unsigned default_end, int64_t *start,
                                     int64_t *end, const char *name,
                                     bool ordinal)
{
    *start = 0;
    *end = default_end;
    if (argc > end_arg &&
        !bytevector_range_index(argv[end_arg], end, default_end,
                                ordinal ? end_arg + 1 : 0, name))
        return false;
    if (argc > start_arg &&
        !bytevector_range_index(argv[start_arg], start, *end,
                                ordinal ? start_arg + 1 : 0, name))
        return false;
    return true;
}

static unsigned make_bytevector_from_args(unsigned argc, unsigned *argv,
                                          const char *name)
{
    int64_t len;
    if (!expect_nonneg_int64(argv[0], &len, name))
        return TOK_ERROR;
    // MAX_FILLED_BYTES is within bytevector_length_fits's bound.
    if ((uint64_t)len > MAX_FILLED_BYTES) {
        show_error("%s: length too large", name);
        return TOK_ERROR;
    }
    uint8_t fill = 0;
    if (argc > 1) {
        int64_t f;
        if (!expect_u8(argv[1], &f, 2, "bytevector-fill!"))
            return TOK_ERROR;
        fill = (uint8_t)f;
    }
    return make_bytevector_filled((unsigned)len, fill, name);
}

static unsigned bytevector_ref_value(unsigned bv_arg, unsigned index_arg,
                                     const char *name)
{
    bytevec_data *bv = require_bytevector(bv_arg, name);
    if (!bv)
        return TOK_ERROR;
    int64_t idx;
    if (!bytevector_index(index_arg, bv, &idx, name))
        return TOK_ERROR;
    return store(bv->data[idx]);
}

static unsigned bytevector_set_value(unsigned bv_arg, unsigned index_arg,
                                     unsigned value_arg, const char *name)
{
    bytevec_data *bv = require_bytevector(bv_arg, name);
    if (!bv)
        return TOK_ERROR;
    int64_t idx, val;
    if (!bytevector_index(index_arg, bv, &idx, name) ||
        !expect_u8(value_arg, &val, 3, name))
        return TOK_ERROR;
    bv->data[idx] = (uint8_t)val;
    return 0;
}

static unsigned bytevector_length_value(unsigned bv_arg, const char *name)
{
    bytevec_data *bv = require_bytevector(bv_arg, name);
    if (!bv)
        return TOK_ERROR;
    return store(bv->len);
}

static unsigned bytevector_copy_value(unsigned argc, unsigned *argv,
                                      const char *name)
{
    bytevec_data *src = require_bytevector(argv[0], name);
    if (!src)
        return TOK_ERROR;
    int64_t start, end;
    if (!bytevector_bounded_range(argc, argv, 1, 2, src->len, &start,
                                  &end, name, true))
        return TOK_ERROR;
    unsigned len = (unsigned)(end - start);
    return make_bytevector_copy(len ? src->data + start : NULL, len, name);
}

static unsigned bytevector_copy_to(unsigned argc, unsigned *argv,
                                   const char *name)
{
    bytevec_data *dst = require_bytevector(argv[0], name);
    if (!dst)
        return TOK_ERROR;
    bytevec_data *src = require_bytevector(argv[2], name);
    if (!src)
        return TOK_ERROR;
    int64_t at, start, end;
    if (!bytevector_bounded_range(argc, argv, 3, 4, src->len, &start,
                                  &end, name, true) ||
        !bytevector_range_index(argv[1], &at, dst->len, 2, name))
        return TOK_ERROR;
    unsigned len = (unsigned)(end - start);
    if ((uint64_t)at + len > dst->len) {
        error_bad_range_int(end, 5, name); // the end, as MIT reports it
        return TOK_ERROR;
    }
    if (len)
        memmove(dst->data + at, src->data + start, len);
    // As in MIT (and string-copy!), the index just past the copied bytes.
    return store((int64_t)at + len);
}

static unsigned string_to_utf8_value(unsigned argc, unsigned *argv,
                                     const char *name)
{
    char *s = require_string_ptr(argv[0], name);
    if (!s)
        return TOK_ERROR;
    int64_t start = 0;
    int64_t end = 0;
    if (argc > 1 && !expect_nonneg_int64(argv[1], &start, name))
        return TOK_ERROR;
    if (argc > 2 && !expect_nonneg_int64(argv[2], &end, name))
        return TOK_ERROR;
    size_t char_len;
    if (!utf8_count_chars(s, &char_len, name))
        return TOK_ERROR;
    if (argc <= 2)
        end = (int64_t)char_len;
    size_t start_byte, end_byte;
    if (!utf8_range_offsets_with_length(s, char_len, start, end, &start_byte,
                                       &end_byte, name))
        return TOK_ERROR;
    if (end_byte - start_byte > UINT_MAX) {
        show_error("%s: result too large", name);
        return TOK_ERROR;
    }
    return make_bytevector_copy((const uint8_t *)s + start_byte,
                                (unsigned)(end_byte - start_byte), name);
}

static unsigned utf8_to_string_value(unsigned argc, unsigned *argv,
                                     const char *name)
{
    bytevec_data *bv = require_bytevector(argv[0], name);
    if (!bv)
        return TOK_ERROR;
    int64_t start, end;
    if (!bytevector_bounded_range(argc, argv, 1, 2, bv->len, &start,
                                  &end, name, false))
        return TOK_ERROR;
    size_t len = (size_t)(end - start);
    const char *bytes = len ? (const char *)bv->data + start : "";
    const char *error_msg = NULL;
    if (!scheme_utf8_count_range(bytes, len, NULL, NULL, &error_msg)) {
        show_error("%s: %s", name, error_msg);
        return TOK_ERROR;
    }
    char *copy = checked_string_copy_len(bytes, len);
    if (!copy) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    return make_string_immutable_owned(copy);
}

static unsigned apply_bytevector_primitive(unsigned prim_id, unsigned argc,
                                           unsigned *argv)
{
    switch (prim_id) {
    case PMAKEBYTEVEC:
        return make_bytevector_from_args(argc, argv, "make-bytevector");
    case PBYTEVECREF:
        return bytevector_ref_value(argv[0], argv[1],
                                    "bytevector-u8-ref");
    case PBYTEVECSET:
        return bytevector_set_value(argv[0], argv[1], argv[2],
                                    "bytevector-u8-set!");
    case PBYTEVECLEN:
        return bytevector_length_value(argv[0], "bytevector-length");
    case PBYTEVECUP:
        return scheme_bool(IS_BYTEVEC(argv[0]));
    case PBYTEVEC:
        return make_bytevector_from_u8_argv(argc, argv, "bytevector");
    case PBYTEVECCOPY:
        return bytevector_copy_value(argc, argv, "bytevector-copy");
    case PBYTEVECCOPYTO:
        return bytevector_copy_to(argc, argv, "bytevector-copy!");
    case PBYTEVECAPPEND:
        return make_bytevector_append(argc, argv, "bytevector-append");
    case PBYTEVECCOLLECTCHUNKS:
        return collect_bytevector_chunks(argv[0]);
    case PBYTEVECPREPENDCHUNKS:
        return prepend_bytevector_chunks(argv[0], argv[1]);
    default:
        show_error("bytevector primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static char *object_to_string(unsigned value, const char *name)
{
    char *buf = NULL;
    size_t buf_len = 0;
    FILE *mem = open_memstream(&buf, &buf_len);
    if (!mem) {
        show_error("%s: out of memory", name);
        return NULL;
    }
    bool ok = write_obj_port_checked(value, mem);
    if (fclose(mem) != 0) {
        free(buf);
        show_error("%s: write failed", name);
        return NULL;
    }
    if (!ok) { // the writer already reported why
        free(buf);
        return NULL;
    }
    return buf;
}

typedef enum {
    BITWISE_AND,
    BITWISE_IOR,
    BITWISE_XOR,
} bitwise_op;

// The value of result, a new bignum or NULL for lack of memory.
static unsigned store_integer_or_oom(bignum *result, const char *name)
{
    if (result)
        return store_integer(result);
    show_error("%s: out of memory", name);
    return TOK_ERROR;
}

static unsigned bitwise_fold(unsigned argc, unsigned *argv, const char *name,
                             bitwise_op op)
{
    // Up to the first bignum, machine words do.
    int64_t bits = op == BITWISE_AND ? -1 : 0;
    int64_t word;
    unsigned i = 0;
    for (; i < argc && exact_int64_value(argv[i], &word); i++)
        bits = op == BITWISE_AND   ? bits & word
               : op == BITWISE_IOR ? bits | word
                                   : bits ^ word;
    if (i == argc)
        return store(bits);

    bignum *result = bn_from_int(bits);
    for (; result && i < argc; i++) {
        bignum *operand = to_bignum(argv[i]);
        if (!operand) {
            bn_free(result);
            show_error("%s: expected exact integer", name);
            return TOK_ERROR;
        }
        bignum *next = bn_bitwise(result, operand, (int)op);
        bn_free(result);
        bn_free(operand);
        result = next;
    }
    return store_integer_or_oom(result, name);
}

static unsigned bitwise_not_value(unsigned value, const char *name)
{
    int64_t word;
    if (exact_int64_value(value, &word))
        return store(~word);
    const bignum *input = IS_BIGNUM(value) ? get_bignum(value) : NULL;
    if (!input) {
        show_error("%s: expected exact integer", name);
        return TOK_ERROR;
    }
    return store_integer_or_oom(bn_bitwise_not(input), name);
}

static unsigned arithmetic_shift_value(unsigned value, unsigned count_arg,
                                       const char *name)
{
    int64_t word = 0, count;
    const bignum *large = IS_BIGNUM(value) ? get_bignum(value) : NULL;
    bool valid = large || exact_int64_value(value, &word);
    if (IS_BIGNUM(count_arg)) {
        const bignum *large_count = get_bignum(count_arg);
        valid = valid && large_count;
        count = valid && bn_sign(large_count) < 0 ? INT64_MIN : INT64_MAX;
    } else {
        valid = valid && exact_int64_value(count_arg, &count);
    }
    if (!valid) {
        show_error("%s: expected exact integer", name);
        return TOK_ERROR;
    }

    if (count < 0) {
        uint64_t shift = -(uint64_t)count;
        if (large)
            return store_integer_or_oom(
                bn_arshift(large, shift < SIZE_MAX ? (size_t)shift : SIZE_MAX),
                name);
        return store(word >> (shift < 63 ? shift : 63));
    }
    if (!large && word == 0)
        return store(0);
    if ((uint64_t)count > MAX_SHIFT_BITS) {
        show_error("%s: count too large", name);
        return TOK_ERROR;
    }
    if (large)
        return store_integer_or_oom(bn_lshift(large, (size_t)count), name);
    int64_t shifted;
    if (count < 63 &&
        !__builtin_mul_overflow(word, INT64_C(1) << count, &shifted))
        return store(shifted);
    bignum *wide = bn_from_int(word);
    bignum *result = wide ? bn_lshift(wide, (size_t)count) : NULL;
    bn_free(wide);
    return store_integer_or_oom(result, name);
}

// The greatest common divisor of two exact integers.
static unsigned gcd_value(unsigned a, unsigned b)
{
    int64_t left, right;
    if (exact_int64_value(a, &left) && exact_int64_value(b, &right)) {
        uint64_t divisor = limb_gcd(safe_abs(left), safe_abs(right));
        if (divisor <= INT64_MAX)
            return store((int64_t)divisor);
        return store_integer_or_oom(bn_from_uint(divisor), "gcd");
    }
    bignum *x = to_bignum(a);
    bignum *y = to_bignum(b);
    bignum *divisor = x && y ? bn_gcd(x, y) : NULL;
    bn_free(x);
    bn_free(y);
    return store_integer_or_oom(divisor, "gcd");
}

static unsigned number_to_string_value(unsigned num, int radix,
                                       const char *name)
{
    if (IS_FIXNUM(num) || IS_NUM(num) || IS_BIGNUM(num)) {
        char *s = exact_integer_to_string(num, radix);
        if (!s) {
            show_error("%s: %s", name,
                       IS_BIGNUM(num) && !get_bignum(num)
                           ? "invalid bignum"
                           : "out of memory");
            return TOK_ERROR;
        }
        return make_string_immutable_owned(s);
    } else if (IS_RATIONAL(num)) {
        bool too_large;
        char *s = rational_to_string(num, radix, &too_large);
        if (!s) {
            show_error("%s: %s", name,
                       too_large ? "result too large" : "out of memory");
            return TOK_ERROR;
        }
        return make_string_immutable_owned(s);
    } else if (IS_INEXACT(num)) {
        if (radix != 10) {
            show_error("%s: inexact numbers require radix 10", name);
            return TOK_ERROR;
        }
        double d = to_double(num);
        char buf[NUMBER_BUF_SIZE];
        format_double_repr(buf, sizeof(buf), d);
        return make_string_immutable_owned(checked_string_copy(buf));
    } else if (IS_COMPLEX(num)) {
        GC_GUARD;
        gc_protect(&num);
        unsigned real = number_to_string_value(CELL_CAR(num), radix, name);
        if (real == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&real);
        unsigned imag = number_to_string_value(CELL_CDR(num), radix, name);
        if (imag == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&imag);
        // Match the writer by omitting an exact zero real part, except where
        // 'i' is also a radix digit and the zero disambiguates the suffix.
        // Write an exact unit imaginary part as a bare sign.
        const char *real_text = exact_integer_equals(CELL_CAR(num), 0)
                                    ? (radix >= 19 ? "0" : "")
                                    : GET_STRING_PTR(real);
        const char *imag_text = GET_STRING_PTR(imag);
        if (exact_integer_equals(CELL_CDR(num), 1))
            imag_text = "+";
        else if (exact_integer_equals(CELL_CDR(num), -1))
            imag_text = "-";
        size_t real_len = strlen(real_text), imag_len = strlen(imag_text);
        bool needs_plus = *imag_text != '+' && *imag_text != '-';
        size_t suffix_len = needs_plus ? 3 : 2; // optional '+', 'i', and NUL
        if (imag_len > SIZE_MAX - suffix_len ||
            real_len > SIZE_MAX - imag_len - suffix_len) {
            show_error("%s: result too large", name);
            return TOK_ERROR;
        }
        char *buf = checked_malloc_size(real_len + imag_len + suffix_len);
        if (!buf) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        memcpy(buf, real_text, real_len);
        size_t pos = real_len;
        if (needs_plus)
            buf[pos++] = '+';
        memcpy(buf + pos, imag_text, imag_len);
        buf[pos + imag_len] = 'i';
        buf[pos + imag_len + 1] = '\0';
        return make_string_immutable_owned(buf);
    } else {
        show_error("%s: not a number", name);
        return TOK_ERROR;
    }
}

static unsigned string_to_number_value(unsigned str, int radix,
                                       const char *name)
{
    char *s = require_string_ptr(str, name);
    if (!s)
        return TOK_ERROR;
    // Parsing can collect between components. The UTF-8 buffer of a
    // live string or slice stays in place while its cell moves.
    GC_GUARD;
    gc_protect(&str);
    return parse_number_string(s, radix);
}

static unsigned apply_arithmetic_primitive(unsigned prim_id, unsigned argc,
                                           unsigned *argv)
{
    switch (prim_id) {
    case PPLUS:
        return prim_plus(argc, argv);
    case PMINUS:
        return prim_minus(argc, argv);
    case PTIMES:
        return prim_mult(argc, argv);
    case PDIV:
        return prim_div(argc, argv);
    case PMOD:
        return prim_divlike_inexact(prim_modulo, argc, argv, "modulo");
    case PREMAINDER:
        return prim_divlike_inexact(prim_remainder, argc, argv, "remainder");
    case PTRUNCATEDIVREM:
        return prim_divlike_inexact(prim_truncate_divrem, argc, argv,
                                    "truncate/");
    case PFLOORDIVREM:
        return prim_divlike_inexact(prim_floor_divrem, argc, argv, "floor/");
    case PQUOTIENT:
        return prim_divlike_inexact(prim_quotient, argc, argv, "quotient");
    case PABS:
        return prim_abs(argc, argv);
    default:
        show_error("arithmetic primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned apply_numeric_compare_primitive(unsigned prim_id,
                                                unsigned argc,
                                                unsigned *argv)
{
    switch (prim_id) {
    case PEQUAL:
        return numeric_compare(argc, argv, CMP_EQ);
    case PLT:
        return numeric_compare(argc, argv, CMP_LT);
    case PGT:
        return numeric_compare(argc, argv, CMP_GT);
    case PLEQ:
        return numeric_compare(argc, argv, CMP_LE);
    case PGEQ:
        return numeric_compare(argc, argv, CMP_GE);
    case PMAXMIN:
        return prim_max_min(argc, argv);
    default:
        show_error("numeric comparison primitive: unsupported id %u",
                   prim_id);
        return TOK_ERROR;
    }
}

static unsigned apply_logic_primitive(unsigned prim_id, unsigned argc,
                                      unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    switch (prim_id) {
    case PNOT:
        return scheme_bool(IS_FALSE(argv[0]));
    case PEQ:
        return eq_value(argv[0], argv[1]);
    case PEQV:
        return eqv_value(argv[0], argv[1]);
    case PEQUALP:
        return scheme_bool(deep_equal(argv[0], argv[1]));
    default:
        show_error("logic primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned apply_list_primitive(unsigned prim_id, unsigned argc,
                                     unsigned *argv)
{
    switch (prim_id) {
    case PCONS:
        return alloc_cons(argv[0], argv[1]);
    case PCAR:
        return pair_car(argv[0], "car");
    case PCDR:
        return pair_cdr(argv[0], "cdr");
    case PSETCAR:
        return set_pair_car(argv[0], argv[1], "set-car!");
    case PSETCDR:
        return set_pair_cdr(argv[0], argv[1], "set-cdr!");
    case PLIST:
        return make_list_from_argv(argc, argv);
    case PLENGTH:
        return length_value(argv[0], "length");
    case PAPPEND:
        return prim_append(argc, argv);
    case PCONCATENATE:
        return prim_concatenate(argv[0]);
    case PAPPENDREVERSE:
    case PREVERSE:
        return prim_reverse(argc, argv);
    case PSORTFIXNUMS:
        return prim_sort_fixnums(argc, argv);
    case PSORTSTRINGS:
        return prim_sort_strings(argc, argv);
    case PIOTAFIXNUMS:
        return prim_iota_fixnums(argc, argv);
    case PLISTCOPY:
        return list_copy(argv[0]);
    case PLASTPAIR:
        return last_pair(argv[0]);
    case PLISTTAIL:
        return prim_list_tail(argc, argv);
    case PLISTREF:
        return prim_list_ref(argc, argv);
    case PMEMQ:
    case PMEMV:
    case PMEMBER:
    case PASSQ:
    case PASSV:
    case PASSOC:
        return prim_member_search(prim_id, argc, argv);
    default:
        if (prim_id >= PCAAR && prim_id <= PCDDDDR)
            return prim_cxr(prim_id, argc, argv);
        show_error("list primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned string_ci_affix(unsigned *argv);

static unsigned apply_string_primitive(unsigned prim_id, unsigned argc,
                                       unsigned *argv)
{
    switch (prim_id) {
    case PSTRLEN:
        return string_length_value(argv[0], "string-length");
    case PSTRREF:
        return string_ref_value(argv[0], argv[1], "string-ref");
    case PSTRSET:
        return string_set_value(argv[0], argv[1], argv[2], "string-set!");
    case PSTRAPP:
        return prim_string_append(argc, argv);
    case PSTRINGCONCATENATE:
        return prim_string_concatenate(argv[0]);
    case PSUBSTR:
        return prim_substring(argc, argv);
    case PSTRSLICE:
        return prim_string_slice(argc, argv);
    case PSTR2SYM:
        return make_symbol_from_string(argv[0], "string->symbol");
    case PSTR2UNINTSYM: {
        char *name = require_string_ptr(argv[0], "string->uninterned-symbol");
        return name ? make_uninterned_symbol(name) : TOK_ERROR;
    }
    case PSYM2STR:
        return make_string_from_symbol(argv[0], "symbol->string");
    case PSYMLT:
        return symbol_less(argv[0], argv[1]);
    case PNUM2STR: {
        int radix;
        if (!parse_optional_radix(argc, argv, "number->string", &radix))
            return TOK_ERROR;
        return number_to_string_value(argv[0], radix, "number->string");
    }
    case PSTR2NUM: {
        int radix;
        if (!parse_optional_radix(argc, argv, "string->number", &radix))
            return TOK_ERROR;
        return string_to_number_value(argv[0], radix, "string->number");
    }
    case PMAKESTR:
        return make_filled_string(argv[0], argc > 1 ? argv[1] : 0,
                                  argc > 1, "make-string");
    case PSTRCOPY:
        return string_copy_value(argc, argv, "string-copy");
    case PSTRCOPYRANGE:
        return string_copy_range_into(argv, "string-copy!");
    case PSTR2LIST:
        return make_char_list_from_string_range(argc, argv, "string->list");
    case PSTRRANGETOVEC:
        return make_char_vector_from_string_range(argv);
    case PSTRSEARCHRANGE:
        return prim_string_search_range(argv);
    case PSTRFINDCHARCI:
        return string_find_char(argv, false, false);
    case PSTRFINDCHARSET:
        return string_find_char(argv, true, argc == 6 && !IS_FALSE(argv[5]));
    case PSTRSPLITFIELDS:
        return string_split_fields(argv);
    case PSTRMATCHLENGTH:
        return string_match_length(argv);
    case PSTRAFFIX:
        if (argc == 4 && !IS_FALSE(argv[3]))
            return string_ci_affix(argv);
        return prim_string_affix(argv);
    case PVECRANGETOSTR:
        return make_string_from_vector_range(argv);
    case PLIST2STR:
    case PREVLIST2STR:
        return make_string_from_char_list(argv[0], "list->string",
                                          prim_id == PREVLIST2STR);
    case PSTRFILL:
        return fill_string_range(argc, argv, "string-fill!");
    case PSTRNFD:
    case PSTRNFC:
    case PSTRNFKD:
    case PSTRNFKC:
    case PSTRFOLD:
    case PSTRUP:
    case PSTRDOWN:
    case PSTRTITLE:
        return prim_string_normalize(prim_id, argc, argv);
    case PSTRING: {
        // MIT: (string obj ...) concatenates the display forms of its
        // arguments, which for characters is the plain string of them.
        for (unsigned i = 0; i < argc; i++) {
            if (!IS_CHAR(argv[i]))
                return string_from_display_forms(argc, argv);
        }
        return make_string_from_chars(argc, argv, false);
    }
    case PSTRINGTOUTF8:
        return string_to_utf8_value(argc, argv, "string->utf8");
    case PUTF8TOSTRING:
        return utf8_to_string_value(argc, argv, "utf8->string");
    case PSTREQ:
    case PSTRLT:
    case PSTRGT:
    case PSTRLE:
    case PSTRGE:
    case PSTREQI:
    case PSTRLTI:
    case PSTRGTI:
    case PSTRLEI:
    case PSTRGEI: {
        unsigned offset = prim_id - PSTREQ;
        return string_compare(argc, argv, (cmp_op)(offset % 5), offset >= 5);
    }
    default:
        show_error("string primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned integer_length_value(unsigned value)
{
    if (IS_FIXNUM(value) || IS_NUM(value)) {
        int64_t n = IS_FIXNUM(value) ? FIXNUM_VALUE(value) : CELL_ID(value);
        uint64_t magnitude = (uint64_t)(n < 0 ? -(n + 1) : n);
        return store(magnitude ? 64 - __builtin_clzll(magnitude) : 0);
    }
    if (IS_BIGNUM(value)) {
        const bignum *number = get_bignum(value);
        if (number)
            return store((int64_t)bn_integer_length(number));
    }
    show_error("integer-length: expected exact integer");
    return TOK_ERROR;
}

static unsigned apply_bitwise_primitive(unsigned prim_id, unsigned argc,
                                        unsigned *argv)
{
    switch (prim_id) {
    case PBITWISEAND:
        return bitwise_fold(argc, argv, "bitwise-and", BITWISE_AND);
    case PBITWISEIOR:
        return bitwise_fold(argc, argv, "bitwise-ior", BITWISE_IOR);
    case PBITWISEXOR:
        return bitwise_fold(argc, argv, "bitwise-xor", BITWISE_XOR);
    case PBITWISENOT:
        return bitwise_not_value(argv[0], "bitwise-not");
    case PARITHSHIFT:
        return arithmetic_shift_value(argv[0], argv[1], "arithmetic-shift");
    case PGCD:
        return gcd_value(argv[0], argv[1]);
    case PINTEGERLENGTH:
        return integer_length_value(argv[0]);
    default:
        show_error("bitwise primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned current_second_value(void)
{
    time_t now = time(NULL);
    if (now == (time_t)-1) {
        show_error("current-second: time failed");
        return TOK_ERROR;
    }
    return store_inexact((double)now);
}

static unsigned current_jiffy_value(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        show_error("current-jiffy: clock_gettime failed");
        return TOK_ERROR;
    }
    if (ts.tv_nsec < 0 || ts.tv_nsec >= JIFFIES_PER_SECOND ||
        ts.tv_sec > INT64_MAX / JIFFIES_PER_SECOND ||
        (ts.tv_sec == INT64_MAX / JIFFIES_PER_SECOND &&
         ts.tv_nsec > INT64_MAX % JIFFIES_PER_SECOND) ||
        ts.tv_sec < INT64_MIN / JIFFIES_PER_SECOND) {
        show_error("current-jiffy: time out of range");
        return TOK_ERROR;
    }
    return store((int64_t)ts.tv_sec * JIFFIES_PER_SECOND + ts.tv_nsec);
}

static void prepend_stat_entry(unsigned *result, const char *key_name,
                               unsigned value)
{
    unsigned key = atom_from_string(key_name);
    gc_protect(&key);
    unsigned entry = alloc_cons(key, value);
    gc_protect(&entry);
    *result = alloc_cons(entry, *result);
    gc_unprotect(2);
}

static unsigned make_gc_stats_list(void)
{
    GC_GUARD;
    unsigned minor = store(ctx.minor_gc_count);
    gc_protect(&minor);
    unsigned major = store(ctx.major_gc_count);
    gc_protect(&major);
    unsigned heap_used = store(ctx.hptr - ctx.mmin);
    gc_protect(&heap_used);
    unsigned nursery_used = store(ctx.nursery_ptr - ctx.nursery_start);
    gc_protect(&nursery_used);
    // Symbols are never reclaimed (ids are stable references throughout the
    // heap), so this only ever grows; a workload that mints a gensym per
    // macro expansion shows up here.
    unsigned atoms = store(ctx.atom_count);
    gc_protect(&atoms);
    unsigned result = 0;
    gc_protect(&result);

    prepend_stat_entry(&result, "atoms", atoms);
    prepend_stat_entry(&result, "nursery", nursery_used);
    prepend_stat_entry(&result, "old-gen", heap_used);
    prepend_stat_entry(&result, "major-gc", major);
    prepend_stat_entry(&result, "minor-gc", minor);

    return result;
}

static bool expect_r5rs_environment_version(unsigned value, const char *name)
{
    int64_t version;
    if (!expect_exact_int64(value, &version, name))
        return false;
    if (version != 5) {
        show_error("%s: unsupported version %lld", name,
                   (long long)version);
        return false;
    }
    return true;
}

static unsigned scheme_environment(unsigned version_arg, const char *name)
{
    if (!expect_r5rs_environment_version(version_arg, name))
        return TOK_ERROR;
    // The report environment includes the standard library bindings loaded at
    // startup, not just the primitive table used to bootstrap it.  Clone the
    // pristine source so definitions made through eval do not affect later
    // calls.
    if (ctx.r7rs_environment)
        return clone_environment(ctx.r7rs_environment);
    return default_environment();
}

static unsigned null_environment(unsigned version_arg, const char *name)
{
    if (!expect_r5rs_environment_version(version_arg, name))
        return TOK_ERROR;
    // R5RS: the null environment holds every syntactic keyword, including
    // the derived forms (case, do, delay, ...) that the stdlib defines.
    if (ctx.r7rs_environment)
        return syntax_environment(ctx.r7rs_environment);
    return empty_environment();
}

static unsigned make_command_line_list(void)
{
    GC_GUARD;
    unsigned result = 0;
    gc_protect(&result);
    for (int i = saved_argc - 1; i >= 0; i--) {
        unsigned s = make_string_copy(saved_argv[i]);
        if (s == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&s);
        result = alloc_cons(s, result);
        gc_unprotect(1);
    }
    return result;
}

static unsigned file_exists_p(unsigned filename_arg, const char *name)
{
    char *filename = require_string_ptr(filename_arg, name);
    if (!filename)
        return TOK_ERROR;
    struct stat st;
    return scheme_bool(stat(filename, &st) == 0);
}

static unsigned file_type_p(unsigned filename_arg, const char *name, int type)
{
    char *filename = require_string_ptr(filename_arg, name);
    if (!filename)
        return TOK_ERROR;
    struct stat st;
    if (stat(filename, &st) != 0)
        return ctx.atom_false;
    if (type == PFILEREGULARP)
        return scheme_bool(S_ISREG(st.st_mode));
    return scheme_bool(S_ISDIR(st.st_mode));
}

static unsigned delete_file_value(unsigned filename_arg, const char *name)
{
    char *filename = require_string_ptr(filename_arg, name);
    if (!filename)
        return TOK_ERROR;
    if (remove(filename) != 0) {
        show_error("%s: cannot delete %s", name, filename);
        note_error_kind("file");
        return TOK_ERROR;
    }
    return 0;
}

static unsigned rename_file_value(unsigned old_arg, unsigned new_arg,
                                  const char *name)
{
    char *old_name = require_string_ptr(old_arg, name);
    char *new_name = require_string_ptr(new_arg, name);
    if (!old_name || !new_name)
        return TOK_ERROR;
    if (rename(old_name, new_name) != 0) {
        show_error("%s: cannot rename file", name);
        note_error_kind("file");
        return TOK_ERROR;
    }
    return 0;
}

static unsigned make_directory_value(unsigned dirname_arg, const char *name)
{
    char *dirname = require_string_ptr(dirname_arg, name);
    if (!dirname)
        return TOK_ERROR;
    if (mkdir(dirname, 0777) != 0) {
        show_error("%s: cannot create directory %s", name, dirname);
        return TOK_ERROR;
    }
    return 0;
}

static unsigned delete_directory_value(unsigned dirname_arg, const char *name)
{
    char *dirname = require_string_ptr(dirname_arg, name);
    if (!dirname)
        return TOK_ERROR;
    if (rmdir(dirname) != 0) {
        show_error("%s: cannot delete directory %s", name, dirname);
        return TOK_ERROR;
    }
    return 0;
}

static unsigned temporary_file_path_value(void)
{
    char tmpl[] = "/tmp/vesper-XXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) {
        show_error("temporary-file-path: cannot create temporary path");
        return TOK_ERROR;
    }
    int close_result = close(fd);
    int unlink_result = unlink(tmpl);
    if (close_result != 0 || unlink_result != 0) {
        show_error("temporary-file-path: cannot prepare temporary path");
        return TOK_ERROR;
    }
    return make_string_copy(tmpl);
}

static unsigned current_directory_value(unsigned argc, unsigned *argv,
                                        const char *name)
{
    if (argc == 0) {
        size_t cap = 256;
        for (;;) {
            char *cwd = checked_malloc_size(cap);
            if (!cwd) {
                show_error("%s: out of memory", name);
                return TOK_ERROR;
            }
            if (getcwd(cwd, cap))
                return make_string_owned(cwd);
            int err = errno;
            free(cwd);
            if (err != ERANGE) {
                show_error("%s: cannot read current directory", name);
                return TOK_ERROR;
            }
            size_t new_cap;
            if (!checked_grow_capacity_size(cap, 1, &new_cap)) {
                show_error("%s: path too long", name);
                return TOK_ERROR;
            }
            cap = new_cap;
        }
    }

    char *path = require_string_ptr(argv[0], name);
    if (!path)
        return TOK_ERROR;
    if (chdir(path) != 0) {
        show_error("%s: cannot change directory to %s", name, path);
        return TOK_ERROR;
    }
    return 0;
}

static unsigned directory_files_value(unsigned dirname_arg, const char *name)
{
    char *dirname = require_string_ptr(dirname_arg, name);
    if (!dirname)
        return TOK_ERROR;
    DIR *dir = opendir(dirname);
    if (!dir) {
        show_error("%s: cannot open directory %s", name, dirname);
        return TOK_ERROR;
    }

    GC_GUARD;
    unsigned result = 0;
    gc_protect(&result);
    errno = 0;
    for (struct dirent *ent = readdir(dir); ent; ent = readdir(dir)) {
        unsigned s = make_string_copy(ent->d_name);
        if (s == TOK_ERROR) {
            closedir(dir);
            return TOK_ERROR;
        }
        gc_protect(&s);
        result = alloc_cons(s, result);
        gc_unprotect(1);
        errno = 0;
    }
    if (errno != 0) {
        closedir(dir);
        show_error("%s: directory read failed", name);
        return TOK_ERROR;
    }
    if (closedir(dir) != 0) {
        show_error("%s: directory close failed", name);
        return TOK_ERROR;
    }
    return result;
}

static unsigned getenv_value(unsigned name_arg, const char *proc_name)
{
    char *var = require_string_ptr(name_arg, proc_name);
    if (!var)
        return TOK_ERROR;
    const char *value = getenv(var);
    if (!value)
        return ctx.atom_false;
    return make_string_copy(value);
}

static unsigned get_environment_variables_value(void)
{
    GC_GUARD;
    unsigned result = 0;
    gc_protect(&result);
    for (char **entry = environ; entry && *entry; entry++) {
        char *equals = strchr(*entry, '=');
        if (!equals)
            continue;
        unsigned name =
            make_string_owned(checked_string_copy_len(*entry, equals - *entry));
        if (name == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&name);
        unsigned value = make_string_copy(equals + 1);
        if (value == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&value);
        unsigned pair = alloc_cons(name, value);
        gc_protect(&pair);
        result = alloc_cons(pair, result);
        gc_unprotect(3);
    }
    return result;
}

static unsigned write_to_string_value(unsigned value, const char *name)
{
    char *buf = object_to_string(value, name);
    if (!buf)
        return TOK_ERROR;
    return make_string_immutable_owned(buf);
}

static unsigned open_binary_input_file(unsigned filename_arg,
                                       const char *name)
{
    const char *fname = require_string_ptr(filename_arg, name);
    if (!fname)
        return TOK_ERROR;
    return open_file_port(fname, "rb", BT_INPORT, name);
}

static unsigned open_binary_output_file(unsigned filename_arg,
                                        const char *name)
{
    const char *fname = require_string_ptr(filename_arg, name);
    if (!fname)
        return TOK_ERROR;
    return open_file_port(fname, "wb", BT_OUTPORT, name);
}

static FILE *writable_binary_file(unsigned port_arg, const char *name)
{
    if (!IS_OUTPORT(port_arg)) {
        show_error("%s: not an output port", name);
        return NULL;
    }
    file_port *port = GET_FILE_PORT_PTR(port_arg);
    if (!file_port_well_formed(port) || !port->binary) {
        show_error("%s: not a binary output port", name);
        return NULL;
    }
    FILE *f = file_port_file(port_arg);
    if (!f)
        show_error("%s: port is closed", name);
    return f;
}

static unsigned write_u8_to_file(unsigned byte_arg, unsigned port_arg)
{
    const char *name = "write-bytevector"; // Preserve file-port diagnostics.
    int64_t byte;
    if (!expect_u8(byte_arg, &byte, 0, name))
        return TOK_ERROR;
    FILE *f = writable_binary_file(port_arg, name);
    if (!f)
        return TOK_ERROR;
    if (fputc((int)byte, f) == EOF) {
        show_error("%s: write failed", name);
        return TOK_ERROR;
    }
    return 0;
}

static unsigned write_bytevector_to_port(unsigned argc, unsigned *argv,
                                         const char *name)
{
    bytevec_data *bv = require_bytevector(argv[0], name);
    if (!bv)
        return TOK_ERROR;
    int64_t start, end;
    if (!bytevector_bounded_range(argc, argv, 2, 3, bv->len, &start,
                                  &end, name, false))
        return TOK_ERROR;
    FILE *f = writable_binary_file(argv[1], name);
    if (!f)
        return TOK_ERROR;
    size_t len = (size_t)(end - start);
    if (len > 0 && fwrite(bv->data + start, 1, len, f) != len) {
        show_error("%s: write failed", name);
        return TOK_ERROR;
    }
    return 0;
}

static FILE *readable_binary_file(unsigned port_arg, const char *name)
{
    if (!IS_INPORT(port_arg)) {
        show_error("%s: not an input port", name);
        return NULL;
    }
    file_port *port = GET_FILE_PORT_PTR(port_arg);
    if (!file_port_well_formed(port) || !port->binary) {
        show_error("%s: not a binary input port", name);
        return NULL;
    }
    FILE *f = file_port_file(port_arg);
    if (!f)
        show_error("%s: port is closed", name);
    return f;
}

static unsigned read_u8_from_file(unsigned port_arg)
{
    const char *name = "read-bytevector"; // Preserve file-port diagnostics.
    FILE *f = readable_binary_file(port_arg, name);
    if (!f)
        return TOK_ERROR;
    int byte;
    if (reader_port_pending_bytes(f)) {
        byte = reader_port_getc(f);
    } else {
        byte = getc_unlocked(f);
        if (byte != EOF)
            reader_port_note_bytes_read(f, 1);
    }
    if (ferror(f)) {
        show_error("%s: read failed", name);
        return TOK_ERROR;
    }
    return byte == EOF ? CELL_EOF_OBJECT : store(byte);
}

static unsigned read_bytevector_into(unsigned argc, unsigned *argv,
                                     const char *name)
{
    bytevec_data *bv = require_bytevector(argv[0], name);
    if (!bv)
        return TOK_ERROR;
    FILE *f = readable_binary_file(argv[1], name);
    if (!f)
        return TOK_ERROR;
    int64_t start, end;
    if (!bytevector_bounded_range(argc, argv, 2, 3, bv->len, &start,
                                  &end, name, true))
        return TOK_ERROR;
    size_t len = (size_t)(end - start);
    if (len == 0)
        return store(0);
    size_t n = read_binary_bytes(f, bv->data + start, len);
    if (ferror(f)) {
        show_error("%s: read failed", name);
        return TOK_ERROR;
    }
    if (n == 0)
        return CELL_EOF_OBJECT;
    return store((int64_t)n);
}

static unsigned make_features_list(void)
{
    GC_GUARD;
    unsigned result = 0;
    gc_protect(&result);
    const char *const *features = feature_names();
    size_t feature_count = feature_name_count();
    for (size_t i = 0; i < feature_count; i++) {
        unsigned sym = atom_from_string(features[i]);
        gc_protect(&sym);
        result = alloc_cons(sym, result);
        gc_unprotect(1);
    }
    return result;
}

static uint64_t hash_string_bytes(const char *s)
{
    uint64_t h = PRIM_FNV_OFFSET_BASIS;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= *p;
        h *= PRIM_FNV_PRIME;
    }
    return h;
}

static uint64_t scheme_hash(unsigned key)
{
    if (IS_FIXNUM(key))
        return (uint64_t)FIXNUM_VALUE(key) * PRIM_FNV_PRIME;
    if (!IS_CELL(key))
        return key;
    switch (CELL_TYPE(key)) {
    case BT_ATOM:
        return atom_is_valid(key)
                   ? hash_string_bytes(ctx.atom_table[CELL_ID(key)])
                   : PRIM_FNV_OFFSET_BASIS;
    case BT_NUM:
    case BT_CHAR:
    // eq? compares procedure cells of these types by their payloads. Use
    // the same hash for equal payloads, including when nested in equal keys.
    case BT_FUNCTION:
    case BT_BUILTIN:
    // BT_INEXACT belongs in this group: deep_equal (the equal? used by
    // hash_key_equal) compares inexacts by CELL_ID, which holds the double's
    // bit pattern, so hashing by CELL_ID is exactly consistent with it.
    // Falling through to the default below hashed by *cell index* instead,
    // making two equal? flonums hash differently - a flonum key, or any list
    // or complex containing one, could never be found again.
    case BT_INEXACT:
        return (uint64_t)CELL_ID(key) * PRIM_FNV_PRIME;
    case BT_STRING: {
        char *s = GET_STRING_PTR(key);
        return string_is_registered(s) ? hash_string_bytes(s)
                                       : PRIM_FNV_OFFSET_BASIS;
    }
    case BT_RECORD:
    case BT_RECORD_TYPE:
        // equal? compares records by identity. Hash the payload, which never
        // moves, rather than the cell, so a record's hash survives a
        // collection.
        return (uint64_t)(uintptr_t)CELL_PTR(key) * PRIM_FNV_PRIME;
    default:
        return (uint64_t)key * PRIM_FNV_PRIME;
    }
}

static uint64_t hash_combine(uint64_t a, uint64_t b)
{
    return (a ^ (b + 0x9e3779b97f4a7c15ull + (a << 6) + (a >> 2)));
}

#define HASH_RECURSION_MARKER 0x4f1bbcdc9a1322d5ull
#define HASH_NODE_BUDGET 1024

// equal? compares cyclic objects by their unfolded contents: a one-pair
// cycle can equal a two-pair cycle. Stopping at a repeated cell would hash
// these equal keys differently. Instead, hash a bounded depth-first prefix
// of the unfolding, independent of sharing and cycle length. A node budget
// also bounds work for wide vectors and heavily shared acyclic structures.
static uint64_t hash_key_bounded(unsigned key, unsigned *remaining)
{
    if (*remaining == 0)
        return HASH_RECURSION_MARKER;
    (*remaining)--;
    if (IS_FIXNUM(key) || !IS_CELL(key))
        return scheme_hash(key);

    switch (CELL_TYPE(key)) {
    case BT_RATIONAL:
    case BT_COMPLEX:
    case BT_CONS: {
        // Sequence the visits explicitly: both consume the shared budget.
        uint64_t head = hash_key_bounded(car(key), remaining);
        uint64_t tail = hash_key_bounded(cdr(key), remaining);
        return hash_combine(head, tail);
    }
    case BT_VECTOR: {
        unsigned len = vector_len(key);
        uint64_t h = hash_combine(PRIM_FNV_OFFSET_BASIS, len);
        unsigned *data = vector_data_ptr(key);
        for (unsigned i = 0; i < len; i++) {
            if (*remaining == 0)
                return hash_combine(h, HASH_RECURSION_MARKER);
            h = hash_combine(h, hash_key_bounded(data[i], remaining));
        }
        return h;
    }
    case BT_BYTEVEC: {
        bytevec_data *bv = (bytevec_data *)CELL_PTR(key);
        if (!bytevec_data_well_formed(bv))
            return PRIM_FNV_OFFSET_BASIS;
        uint64_t h = PRIM_FNV_OFFSET_BASIS;
        for (unsigned i = 0; i < bv->len; i++) {
            h ^= bv->data[i];
            h *= PRIM_FNV_PRIME;
        }
        return h;
    }
    case BT_BIGNUM: {
        const bignum *bn = get_bignum(key);
        if (!bn)
            return (uint64_t)key * PRIM_FNV_PRIME;
        // Equal bignums have the same normalized limbs and sign. Mix
        // high bits into the low bits used by the bucket index.
        uint64_t h = hash_combine(PRIM_FNV_OFFSET_BASIS, bn_sign(bn) < 0);
        for (size_t i = 0; i < bn->len; i++)
            h = hash_combine(h, bn->limbs[i]);
        h = (h ^ (h >> 33)) * UINT64_C(0xff51afd7ed558ccd);
        return h ^ (h >> 33);
    }
    case BT_RECORD: {
        // equal? compares char-sets by kind and payload (deep_equal_seen),
        // so hash them by those too; other records by identity.
        unsigned kind, payload;
        if (!char_set_record_fields(key, &kind, &payload))
            return scheme_hash(key);
        uint64_t h = hash_key_bounded(kind, remaining);
        return hash_combine(h, hash_key_bounded(payload, remaining));
    }
    default:
        return scheme_hash(key);
    }
}

// A string's case-folded code points, one at a time, for tables and affixes.
// Folding incrementally instead of building a folded copy keeps lookups
// allocation-free, so a lookup never triggers a collection (which could
// rehash the very chain being searched).
typedef struct {
    const char *s;
    size_t len;
    size_t offset;
    const uint32_t *pending;
    size_t pending_len;
} fold_cursor;

static void fold_cursor_init(fold_cursor *c, unsigned string)
{
    const char *s = GET_STRING_PTR(string);
    if (s && !string_cell_is_view(string) && !string_is_registered(s))
        s = NULL;
    c->s = s ? s : "";
    c->len = strlen(c->s);
    c->offset = 0;
    c->pending = NULL;
    c->pending_len = 0;
}

// The next folded code point, or -1 at the end of the string.
static int64_t fold_cursor_next(fold_cursor *c, bool backward)
{
    if (!c->pending_len) {
        if (c->offset >= c->len)
            return -1;
        size_t pos = c->offset;
        if (backward) {
            pos = c->len - 1;
            while (pos && ((unsigned char)c->s[pos] & 0xc0) == 0x80)
                pos--;
        }
        size_t next = pos;
        uint32_t cp;
        if (!scheme_utf8_decode_next(c->s, c->len, &next, &cp, NULL))
            return -1;
        if (backward)
            c->len = pos;
        else
            c->offset = next;
        if (cp < 128)
            return cp >= 'A' && cp <= 'Z' ? cp + ('a' - 'A') : cp;
        if (!unicode_full_foldcase(cp, &c->pending, &c->pending_len) ||
            !c->pending_len)
            return cp;
    }
    // A suffix can start inside a multi-codepoint expansion.
    c->pending_len--;
    return backward ? c->pending[c->pending_len] : *c->pending++;
}

static unsigned string_ci_affix(unsigned *argv)
{
    if (!require_string_ptr(argv[0], "string-foldcase") ||
        !require_string_ptr(argv[1], "string-foldcase"))
        return TOK_ERROR;
    fold_cursor affix, text;
    fold_cursor_init(&affix, argv[0]);
    fold_cursor_init(&text, argv[1]);
    bool backward = !IS_FALSE(argv[2]);
    for (;;) {
        int64_t cp = fold_cursor_next(&affix, backward);
        if (cp < 0)
            return ctx.atom_true;
        if (cp != fold_cursor_next(&text, backward))
            return ctx.atom_false;
    }
}

static uint64_t hash_string_ci(unsigned key)
{
    fold_cursor c;
    fold_cursor_init(&c, key);
    uint64_t h = PRIM_FNV_OFFSET_BASIS;
    for (int64_t cp; (cp = fold_cursor_next(&c, false)) >= 0;) {
        h ^= (uint64_t)cp;
        h *= PRIM_FNV_PRIME;
    }
    return h;
}

static bool string_ci_equal(unsigned a, unsigned b)
{
    fold_cursor ca, cb;
    fold_cursor_init(&ca, a);
    fold_cursor_init(&cb, b);
    for (;;) {
        int64_t x = fold_cursor_next(&ca, false);
        int64_t y = fold_cursor_next(&cb, false);
        if (x != y)
            return false;
        if (x < 0)
            return true;
    }
}

static uint64_t hash_key_for_table(hash_table_data *ht, unsigned key)
{
    if (ht->equiv == HASH_STRING_CI && IS_STRING(key))
        return hash_string_ci(key);
    if (ht->equiv == HASH_EQ)
        return eq_compares_payload(key)
                   ? scheme_hash(key)
                   : (uint64_t)key * PRIM_FNV_PRIME;
    if (ht->equiv == HASH_EQV && !is_numeric(key))
        return eq_compares_payload(key)
                   ? scheme_hash(key)
                   : (uint64_t)key * PRIM_FNV_PRIME;

    unsigned remaining = HASH_NODE_BUDGET;
    return hash_key_bounded(key, &remaining);
}

static bool hash_key_equal(hash_table_data *ht, unsigned a, unsigned b)
{
    if (a == b)
        return true;
    switch (ht->equiv) {
    case HASH_EQ:
        return values_eq(a, b);
    case HASH_EQV:
        return values_eqv(a, b);
    case HASH_EQUAL:
    case HASH_STRING:
        return deep_equal(a, b);
    case HASH_STRING_CI:
        if (IS_STRING(a) && IS_STRING(b))
            return string_ci_equal(a, b);
        return deep_equal(a, b);
    }
    return false;
}

// String tables take only string keys, as in MIT, where hashing any other
// key fails. MIT reports the failure from the hash function it calls
// internally (string->nfc for string=? tables, string-length for
// string-ci=? ones), whichever table operation was used, so vesper names
// the same procedure.
static bool hash_table_key_ok(hash_table_data *ht, unsigned key)
{
    if ((ht->equiv != HASH_STRING && ht->equiv != HASH_STRING_CI) ||
        IS_STRING(key))
        return true;
    char message[256];
    format_wrong_type_message(
        message, sizeof(message), key, 0,
        ht->equiv == HASH_STRING ? "string->nfc" : "string-length");
    show_error("%s", message);
    return false;
}

// Hash tables whose keys may have moved during GC. eq/eqv tables hash
// compound keys by cell index, so bucket positions go stale when the copying
// collector moves a key. The GC registers affected tables here and calls
// hash_table_gc_rehash_pending() once the heap is consistent again
// (content-based hashing is unsafe mid-GC while broken hearts exist).
static hash_table_data *pending_rehash;

static void hash_relink_entries(hash_table_data *ht, hash_entry *entry,
                                hash_entry **buckets, unsigned capacity)
{
    while (entry) {
        hash_entry *next = entry->next;
        unsigned bucket =
            (unsigned)(hash_key_for_table(ht, entry->key) % capacity);
        entry->next = buckets[bucket];
        buckets[bucket] = entry;
        if (bucket >= ht->pop_limit)
            ht->pop_limit = bucket + 1;
        entry = next;
    }
}

void hash_table_gc_register_rehash(hash_table_data *ht)
{
    if (!ht || ht->rehash_pending)
        return;
    ht->rehash_next = pending_rehash;
    ht->rehash_pending = true;
    pending_rehash = ht;
}

void hash_table_gc_rehash_pending(void)
{
    while (pending_rehash) {
        hash_table_data *ht = pending_rehash;
        pending_rehash = ht->rehash_next;
        ht->rehash_next = NULL;
        ht->rehash_pending = false;

        // Weak processing may have dropped the last entry since registration.
        if (!ht->size) {
            ht->pop_limit = 0;
            continue;
        }

        // Detach every chain before inserting into the same bucket array.
        // Preserve the original traversal order through the old buckets.
        hash_entry *entries = NULL;
        hash_entry **tail = &entries;
        for (unsigned i = 0; i < ht->capacity; i++) {
            *tail = ht->buckets[i];
            ht->buckets[i] = NULL;
            while (*tail)
                tail = &(*tail)->next;
        }
        ht->pop_limit = 0;
        hash_relink_entries(ht, entries, ht->buckets, ht->capacity);
    }
}

static unsigned hash_table_capacity_for_size(uint64_t initial_size)
{
    unsigned cap = 16;
    uint64_t needed = initial_size == 0 ? 16 : initial_size;
    while (cap < UINT_MAX / 2 && (uint64_t)cap * 3 / 4 < needed)
        cap *= 2;
    return (uint64_t)cap * 3 / 4 >= needed ? cap : 0;
}

static bool parse_hash_table_initial_size(unsigned argc, unsigned *argv,
                                          const char *name,
                                          uint64_t *initial_size)
{
    *initial_size = 0;
    if (argc == 0 || IS_FALSE(argv[0]))
        return true;
    int64_t size;
    if (!expect_nonneg_int64(argv[0], &size, name))
        return false;
    *initial_size = (uint64_t)size;
    return true;
}

static hash_table_data *require_hash_table(unsigned value, const char *name)
{
    if (!IS_HASHTABLE(value)) {
        error_wrong_type(value, 1, name);
        return NULL;
    }
    hash_table_data *ht = GET_HASHTABLE_PTR(value);
    if (!hash_table_data_well_formed(ht)) {
        show_error("%s: invalid hash table", name);
        return NULL;
    }
    return ht;
}

static unsigned allocate_hash_table(hash_equiv equiv, hash_weakness weakness,
                                    uint64_t initial_size,
                                    const char *name)
{
    unsigned capacity = hash_table_capacity_for_size(initial_size);
    if (!capacity) {
        show_error("%s: hash table too large", name);
        return TOK_ERROR;
    }
    hash_table_data *ht = checked_malloc_size(sizeof(hash_table_data));
    if (!ht) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    ht->capacity = capacity;
    ht->size = 0;
    ht->equiv = equiv;
    ht->buckets = checked_calloc_array(ht->capacity, sizeof(hash_entry *));
    if (!ht->buckets) {
        free(ht);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    hash_table_register(ht);
    ht->weakness = weakness;
    return make_pointer_cell(BT_HASHTABLE, ht);
}

static unsigned make_hash_table_value(hash_equiv equiv, hash_weakness weakness,
                                      unsigned argc, unsigned *argv,
                                      const char *name)
{
    uint64_t initial_size;
    if (!parse_hash_table_initial_size(argc, argv, name, &initial_size))
        return TOK_ERROR;
    return allocate_hash_table(equiv, weakness, initial_size, name);
}

static hash_entry **hash_entry_slot_with_hash(hash_table_data *ht,
                                             unsigned key, uint64_t hash)
{
    unsigned bucket = (unsigned)(hash % ht->capacity);
    hash_entry **slot = &ht->buckets[bucket];
    while (*slot && !hash_key_equal(ht, (*slot)->key, key))
        slot = &(*slot)->next;
    return slot;
}

static hash_entry **hash_entry_slot(hash_table_data *ht, unsigned key)
{
    return hash_entry_slot_with_hash(ht, key, hash_key_for_table(ht, key));
}

static bool hash_table_resize(hash_table_data *ht, unsigned new_capacity,
                              const char *name)
{
    hash_entry **new_buckets =
        checked_calloc_array(new_capacity, sizeof(hash_entry *));
    if (!new_buckets) {
        show_error("%s: out of memory", name);
        return false;
    }

    ht->pop_limit = 0;
    for (unsigned i = 0; i < ht->capacity; i++)
        hash_relink_entries(ht, ht->buckets[i], new_buckets, new_capacity);
    free(ht->buckets);
    ht->buckets = new_buckets;
    ht->capacity = new_capacity;
    return true;
}

static bool hash_table_grow_if_needed(hash_table_data *ht, const char *name)
{
    if ((uint64_t)(ht->size + 1) * 4 <= (uint64_t)ht->capacity * 3)
        return true;
    if (ht->capacity > UINT_MAX / 2) {
        show_error("%s: hash table too large", name);
        return false;
    }
    return hash_table_resize(ht, ht->capacity * 2, name);
}

static unsigned hash_table_ref_value(unsigned argc, unsigned *argv,
                                     const char *name)
{
    hash_table_data *ht = require_hash_table(argv[0], name);
    if (!ht || !hash_table_key_ok(ht, argv[1]))
        return TOK_ERROR;
    hash_entry **slot = hash_entry_slot(ht, argv[1]);
    if (*slot)
        return (*slot)->value;
    if (argc == 3)
        return argv[2];
    error_bad_range(argv[1], 0, name);
    return TOK_ERROR;
}

static unsigned hash_table_set_value(unsigned table_arg, unsigned key,
                                     unsigned value, const char *name)
{
    hash_table_data *ht = require_hash_table(table_arg, name);
    if (!ht || !hash_table_key_ok(ht, key))
        return TOK_ERROR;
    uint64_t hash = hash_key_for_table(ht, key);
    hash_entry **slot = hash_entry_slot_with_hash(ht, key, hash);
    if (!*slot) {
        unsigned old_capacity = ht->capacity;
        if (!hash_table_grow_if_needed(ht, name))
            return TOK_ERROR;
        if (ht->capacity != old_capacity)
            slot = hash_entry_slot_with_hash(ht, key, hash);
    }
    if (*slot) {
        write_barrier(table_arg, value);
        (*slot)->value = value;
        return 0;
    }
    hash_entry *entry = checked_malloc_size(sizeof(hash_entry));
    if (!entry) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    entry->key = key;
    entry->value = value;
    entry->next = NULL;
    write_barrier(table_arg, key);
    write_barrier(table_arg, value);
    *slot = entry;
    unsigned bucket = (unsigned)(hash % ht->capacity);
    if (!ht->size || bucket >= ht->pop_limit)
        ht->pop_limit = bucket + 1;
    ht->size++;
    return 0;
}

// MIT exposes the same immutable name on every symbol->string call.
// A weak datum preserves identity as long as a caller can observe it,
// without permanently retaining a Scheme string for each atom.
static bool ensure_symbol_names(const char *name)
{
    if (!ctx.symbol_names) {
        unsigned table = allocate_hash_table(HASH_EQ, HASH_WEAK_DATUM, 0, name);
        if (table == TOK_ERROR)
            return false;
        ctx.symbol_names = table;
    }
    return true;
}

static unsigned make_symbol_from_string(unsigned str, const char *name)
{
    char *s = require_string_ptr(str, name);
    if (!s)
        return TOK_ERROR;
    GC_GUARD;
    gc_protect(&str);
    unsigned before = ctx.atom_count;
    unsigned sym = atom_from_string(s);
    // A newly interned symbol can use its immutable input directly.
    // A mutable input must remain independent of the atom name.
    if (ctx.atom_count != before && string_cell_is_immutable(str)) {
        gc_protect(&sym);
        if (!ensure_symbol_names(name) ||
            hash_table_set_value(ctx.symbol_names, sym, str, name) == TOK_ERROR)
            return TOK_ERROR;
    }
    return sym;
}

static unsigned make_string_from_symbol(unsigned sym, const char *name)
{
    const char *symbol_name = require_symbol_name(sym, name);
    if (!symbol_name)
        return TOK_ERROR;
    GC_GUARD;
    gc_protect(&sym);
    if (!ensure_symbol_names(name))
        return TOK_ERROR;
    hash_table_data *table = GET_HASHTABLE_PTR(ctx.symbol_names);
    hash_entry *entry = *hash_entry_slot(table, sym);
    if (entry)
        return entry->value;
    char *copy = checked_string_copy(symbol_name);
    if (!copy) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    unsigned result = make_string_immutable_owned(copy);
    if (result == TOK_ERROR ||
        hash_table_set_value(ctx.symbol_names, sym, result, name) == TOK_ERROR)
        return TOK_ERROR;
    return result;
}

// MIT stores each complete key/value pair in turn.
static unsigned hash_table_set_pairs(unsigned argc, unsigned *argv,
                                     const char *name)
{
    unsigned i = 1;
    for (; i + 1 < argc; i += 2) {
        if (hash_table_set_value(argv[0], argv[i], argv[i + 1], name) ==
            TOK_ERROR)
            return TOK_ERROR;
    }
    if (i < argc) {
        // MIT stores the complete pairs before it reaches an unpaired
        // trailing key, which it reports as a one-element list.
        if (!require_hash_table(argv[0], name))
            return TOK_ERROR;
        unsigned rest = alloc_cons(argv[i], 0);
        char message[256];
        format_bad_range_message(message, sizeof(message), rest, 0, name);
        show_error("%s", message);
        return TOK_ERROR;
    }
    return 0;
}

// (hash-table-delete! table key ...) returns how many keys were present.
static unsigned hash_table_delete_keys(unsigned argc, unsigned *argv,
                                       const char *name)
{
    hash_table_data *ht = require_hash_table(argv[0], name);
    if (!ht)
        return TOK_ERROR;
    unsigned deleted = 0;
    for (unsigned i = 1; i < argc; i++) {
        if (!hash_table_key_ok(ht, argv[i]))
            return TOK_ERROR;
        hash_entry **slot = hash_entry_slot(ht, argv[i]);
        if (*slot) {
            hash_entry *entry = *slot;
            *slot = entry->next;
            free(entry);
            ht->size--;
            deleted++;
        }
    }
    return store(deleted);
}

static unsigned hash_table_exists_value(unsigned table_arg, unsigned key,
                                        const char *name)
{
    hash_table_data *ht = require_hash_table(table_arg, name);
    if (!ht || !hash_table_key_ok(ht, key))
        return TOK_ERROR;
    return scheme_bool(*hash_entry_slot(ht, key) != NULL);
}

static unsigned hash_table_clear_value(unsigned table_arg, const char *name)
{
    hash_table_data *ht = require_hash_table(table_arg, name);
    if (!ht)
        return TOK_ERROR;
    hash_table_clear_entries(ht);
    return 0;
}

// Alists enumerate buckets and chains in reverse. Cache only a bucket
// bound, never an entry pointer. Explicit and weak GC deletions can leave
// holes, which a drain skips once between insertions or rehashes.
static unsigned hash_table_pop(unsigned table_arg)
{
    const char *name = "hash-table-pop!";
    hash_table_data *ht = require_hash_table(table_arg, name);
    if (!ht)
        return TOK_ERROR;
    if (!ht->size) {
        error_bad_range(table_arg, 0, name);
        return TOK_ERROR;
    }
    while (ht->pop_limit && !ht->buckets[ht->pop_limit - 1])
        ht->pop_limit--;
    if (!ht->pop_limit) {
        show_error("%s: malformed hash table", name);
        return TOK_ERROR;
    }
    hash_entry **slot = &ht->buckets[ht->pop_limit - 1];
    while ((*slot)->next)
        slot = &(*slot)->next;
    hash_entry *entry = *slot;
    unsigned pair[] = {entry->key, entry->value};
    *slot = NULL;
    free(entry);
    ht->size--;
    return values_from_argv(2, pair);
}

typedef enum { HT_KEYS, HT_VALUES, HT_ALIST, HT_ENTRIES, HT_SNAPSHOT } ht_result;

static unsigned hash_table_enumerate(unsigned table_arg, const char *name,
                                     ht_result mode)
{
    hash_table_data *ht = require_hash_table(table_arg, name);
    if (!ht)
        return TOK_ERROR;

    // Allocate before reading any entry pointers. GC may relink chains
    // and shrink weak tables. Retry only when the required size changed.
    GC_GUARD;
    gc_protect(&table_arg);
    unsigned stride = (mode == HT_KEYS || mode == HT_VALUES) ? 1 : 2;
    unsigned count, snapshot;
    do {
        count = ht->size;
        // A collection during snapshot allocation can empty a weak table.
        // Preserve each operation's result shape without scanning buckets.
        if (!count) {
            if (mode == HT_SNAPSHOT)
                return alloc_vector(0);
            if (mode == HT_ENTRIES) {
                unsigned empty[] = {0, 0};
                return values_from_argv(2, empty);
            }
            return 0;
        }
        if (count > UINT_MAX / stride) {
            show_error("%s: table too large", name);
            return TOK_ERROR;
        }
        snapshot = alloc_vector(count * stride);
        if (snapshot == TOK_ERROR)
            return TOK_ERROR;
    } while (count != ht->size);

    // Store in bucket order. Consing and descending vector loops both
    // produce the original alist order. The vector roots even weak entries.
    unsigned *data = GET_VECTOR_PTR(snapshot)->data;
    unsigned n = 0;
    for (unsigned i = 0; i < ht->capacity; i++) {
        for (hash_entry *entry = ht->buckets[i]; entry; entry = entry->next) {
            if (n >= count * stride)
                goto malformed;
            if (mode != HT_VALUES)
                vector_set_elem(snapshot, n++, entry->key);
            if (mode != HT_KEYS)
                vector_set_elem(snapshot, n++, entry->value);
        }
    }
    if (n != count * stride)
        goto malformed;
    if (mode == HT_SNAPSHOT)
        return snapshot;

    gc_protect(&snapshot);
    unsigned lists[2] = {0, 0};
    gc_protect(&lists[0]);
    gc_protect(&lists[1]);
    for (unsigned i = 0; i < n; i += stride) {
        if (mode == HT_ENTRIES)
            lists[1] = alloc_cons(data[i + 1], lists[1]);
        unsigned item = mode == HT_ALIST ? alloc_cons(data[i], data[i + 1])
                                         : data[i];
        lists[0] = alloc_cons(item, lists[0]);
    }
    if (mode == HT_ENTRIES) {
        gc_unprotect(2); // values_from_argv roots both lists.
        return values_from_argv(2, lists);
    }
    return lists[0];

malformed:
    show_error("%s: malformed hash table", name);
    return TOK_ERROR;
}

static unsigned hash_table_copy_value(unsigned argc, unsigned *argv,
                                      const char *name)
{
    unsigned table_arg = argv[0];
    hash_table_data *source = require_hash_table(table_arg, name);
    if (!source)
        return TOK_ERROR;
    // SRFI 125's optional mutable? flag. MIT 12 has no immutable tables.
    if (argc == 2 && IS_FALSE(argv[1])) {
        show_error("Immutable hash tables not supported.");
        return TOK_ERROR;
    }
    GC_GUARD;
    gc_protect(&table_arg);
    unsigned copy = allocate_hash_table(source->equiv, source->weakness,
                                        source->size < 16 ? 0 : source->size,
                                        name);
    if (copy == TOK_ERROR || source->size == 0)
        return copy;
    gc_protect(&copy);
    for (unsigned i = 0; i < source->capacity; i++) {
        for (hash_entry *entry = source->buckets[i]; entry;
             entry = entry->next) {
            if (hash_table_set_value(copy, entry->key, entry->value, name) ==
                TOK_ERROR)
                return TOK_ERROR;
        }
    }
    return copy;
}

static unsigned hash_table_hash_value(unsigned argc, unsigned *argv,
                                      const char *name)
{
    hash_table_data *ht = require_hash_table(argv[0], name);
    if (!ht || !hash_table_key_ok(ht, argv[1]))
        return TOK_ERROR;
    uint64_t bound = INT64_MAX;
    if (argc == 3) {
        int64_t requested;
        if (!expect_nonneg_int64(argv[2], &requested, name) || requested <= 0)
            return TOK_ERROR;
        bound = (uint64_t)requested;
    }
    uint64_t hash = hash_key_for_table(ht, argv[1]);
    return store((int64_t)(hash % bound));
}

static unsigned object_hash_value(unsigned argc, unsigned *argv,
                                  hash_equiv equiv, const char *name)
{
    uint64_t bound = INT64_MAX;
    if (argc == 2) {
        int64_t requested;
        if (!expect_nonneg_int64(argv[1], &requested, name) || requested <= 0)
            return TOK_ERROR;
        bound = (uint64_t)requested;
    }
    hash_table_data table = {.size = 0,
                             .capacity = 0,
                             .equiv = equiv,
                             .buckets = NULL};
    uint64_t hash = hash_key_for_table(&table, argv[0]);
    return store((int64_t)(hash % bound));
}

static unsigned make_public_gensym(void)
{
    char buf[32];
    snprintf(buf, sizeof(buf), "g%u", gensym_counter++);
    return make_uninterned_symbol(buf);
}

static unsigned transcript_on(unsigned filename_arg, const char *name)
{
    char *filename = require_string_ptr(filename_arg, name);
    if (!filename)
        return TOK_ERROR;
    if (ctx.transcript) {
        show_error("%s: transcript already active", name);
        return TOK_ERROR;
    }
    ctx.transcript = fopen(filename, "w");
    if (!ctx.transcript) {
        show_error("%s: cannot open %s", name, filename);
        return TOK_ERROR;
    }
    return 0;
}

static unsigned transcript_off(const char *name)
{
    if (!ctx.transcript) {
        show_error("%s: no transcript active", name);
        return TOK_ERROR;
    }
    if (fclose(ctx.transcript) != 0) {
        ctx.transcript = NULL;
        show_error("%s: close failed", name);
        return TOK_ERROR;
    }
    ctx.transcript = NULL;
    return 0;
}

static unsigned apply_transcript_primitive(unsigned prim_id, unsigned argc,
                                           unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    switch (prim_id) {
    case PTRANSCRIPTON:
        return transcript_on(argv[0], "transcript-on");
    case PTRANSCRIPTOFF:
        return transcript_off("transcript-off");
    default:
        show_error("transcript primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

// The kind is remembered together with the message it was noted for, so a
// stale kind can never attach to a later, unrelated error.
static const char *pending_error_kind;
static char pending_error_message[sizeof(ctx.last_error)];

void note_error_kind(const char *kind)
{
    pending_error_kind = kind;
    snprintf(pending_error_message, sizeof(pending_error_message), "%s",
             ctx.last_error);
}

// Likewise remembered with the message they were noted for.
static char pending_irritants_message[sizeof(ctx.last_error)];

void note_error_irritants(unsigned irritants)
{
    ctx.pending_error_irritants = irritants;
    snprintf(pending_irritants_message, sizeof(pending_irritants_message),
             "%s", ctx.last_error);
}

unsigned make_error_object_c(const char *msg)
{
    GC_GUARD;
    const char *kind = "error";
    if (pending_error_kind && msg &&
        strcmp(msg, pending_error_message) == 0)
        kind = pending_error_kind;
    pending_error_kind = NULL;
    unsigned irritants = 0;
    if (ctx.pending_error_irritants && msg &&
        strcmp(msg, pending_irritants_message) == 0)
        irritants = ctx.pending_error_irritants;
    ctx.pending_error_irritants = 0;
    gc_protect(&irritants);
    // Without the stdlib (the C test harnesses) there is no condition type,
    // and errors stay engine-level.
    if (!ctx.builtin_record_types[BRT_CONDITION])
        return TOK_ERROR;
    unsigned error_kind = atom_from_string(kind);
    gc_protect(&error_kind);
    unsigned msg_str = make_string_copy(msg ? msg : "unknown error");
    if (msg_str == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&msg_str);
    // Fields as in stdlib.scm's %condition-type: kind, message, irritants
    // ('() unless some were noted for this message).
    unsigned condition = make_record(ctx.builtin_record_types[BRT_CONDITION]);
    if (condition == TOK_ERROR)
        return TOK_ERROR;
    if (record_type_field_count(record_rtd(condition)) != 3) {
        show_error("error: malformed condition type");
        return TOK_ERROR;
    }
    vector_set_elem(condition, RECORD_FIELDS_START, error_kind);
    vector_set_elem(condition, RECORD_FIELDS_START + 1, msg_str);
    vector_set_elem(condition, RECORD_FIELDS_START + 2, irritants);
    return condition;
}

static unsigned report_error_primitive(unsigned argc, unsigned *argv)
{
    // Held like show_error's diagnostic: a handler that takes the error
    // drops it, so a caught (error ...) prints nothing.
    char *text = NULL;
    size_t text_len = 0;
    FILE *out = open_memstream(&text, &text_len);
    if (out) {
        fputs("error: ", out);
        for (unsigned i = 0; i < argc; i++) {
            display_obj_port(argv[i], out);
            if (i + 1 < argc)
                fputc(' ', out);
        }
        if (fclose(out) == 0 && text)
            hold_error_diagnostic(text);
        free(text);
    }
    // Refresh ctx.last_error so a later primitive failure cannot reuse a
    // stale message from an earlier error as its own (see vm_signal_error).
    if (argc > 0 && IS_STRING(argv[0])) {
        char *message = GET_STRING_PTR(argv[0]);
        if (message && string_is_registered(message)) {
            snprintf(ctx.last_error, sizeof(ctx.last_error), "%s", message);
        } else {
            snprintf(ctx.last_error, sizeof(ctx.last_error), "error");
        }
    } else {
        snprintf(ctx.last_error, sizeof(ctx.last_error), "error");
    }
    return TOK_ERROR;
}

static unsigned apply_environment_primitive(unsigned prim_id, unsigned argc,
                                            unsigned *argv)
{
    switch (prim_id) {
    case PSCHEMEENV:
        return scheme_environment(argv[0], "scheme-report-environment");
    case PNULLENV:
        return null_environment(argv[0], "null-environment");
    case PIMPORTBINDINGREF: {
        if (!IS_SYMBOL(argv[0])) {
            show_error("import: invalid binding name");
            return TOK_ERROR;
        }
        // import's expansion names user define-library bindings, which
        // live in the user environment, as well as stdlib ones beneath it.
        // A built-in library's binding is looked up where the stdlib lives,
        // passed as the optional environment, past any user shadow of it.
        unsigned from = interaction_environment(ctx.global_environment);
        if (argc > 1) {
            if (!IS_PAIR(argv[1])) {
                show_error("import: invalid environment");
                return TOK_ERROR;
            }
            from = argv[1];
        }
        unsigned target = env_find_binding_cell(CELL_ID(argv[0]), from);
        if (!target) {
            show_error("import: unbound source binding");
            return TOK_ERROR;
        }
        // References may themselves be exported under another name. Point at
        // the original value cell, so lookup needs only one indirection.
        for (unsigned depth = 0; IS_BINDING_REF(car(target)); depth++) {
            if (depth >= 128 || !IS_PAIR(CELL_CAR(car(target)))) {
                show_error("import: invalid binding reference");
                return TOK_ERROR;
            }
            target = CELL_CAR(car(target));
        }
        return make_binding_ref_cell(argv[0], target);
    }
    case PR7RSENV:
        if (!ctx.r7rs_environment) {
            show_error("%%r7rs-environment: standard environment unavailable");
            return TOK_ERROR;
        }
        if (argc == 0)
            return clone_environment(ctx.r7rs_environment);
        return environment_with_imports(ctx.r7rs_environment, argv[0]);
    case PR7RSEXPORTS:
        if (!ctx.r7rs_environment) {
            show_error("%%r7rs-library-binding-names: standard environment unavailable");
            return TOK_ERROR;
        }
        return r7rs_library_binding_names(ctx.r7rs_environment, argv[0]);
    default:
        show_error("environment primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

static unsigned apply_misc_primitive(unsigned prim_id, unsigned argc,
                                     unsigned *argv)
{
    switch (prim_id) {
    case PCURRENTSECOND:
        return current_second_value();
    case PCURRENTJIFFY:
        return current_jiffy_value();
    case PJIFFIESPERSECOND:
        return store(JIFFIES_PER_SECOND);
    case PEMERGENCYEXIT: {
        int code = 0;
        if (argc == 1 &&
            !expect_exit_code(argv[0], &code, "emergency-exit")) {
                return TOK_ERROR;
        }
        // Skip the after thunks, but not output already written: the
        // console and file ports may be holding it in stdio buffers.
        fflush(NULL);
        _Exit(code);
    }
    case PERROR:
        return report_error_primitive(argc, argv);
    case PGENSYM:
        return make_public_gensym();
    case PSYNTAXTRANSFORMERP:
        return scheme_bool(IS_SYNTAX(argv[0]) || IS_MACRO(argv[0]));
    case PGCSTATS:
        return make_gc_stats_list();
    case PVALUES:
        return values_from_argv(argc, argv);
    case PCOMMANDLINE:
        return make_command_line_list();
    case PWRITETOSTRING:
        return write_to_string_value(argv[0], "write-to-string");
    case POPENBINARYINPUT:
        return open_binary_input_file(argv[0], "open-binary-input-file");
    case PREADBYTEVEC:
        return read_bytevector_from_port(argv[0], argv[1],
                                         "read-bytevector");
    case PFILEEXISTS:
        return file_exists_p(argv[0], "file-exists?");
    case PFILEREGULARP:
        return file_type_p(argv[0], "file-regular?", PFILEREGULARP);
    case PFILEDIRECTORYP:
        return file_type_p(argv[0], "file-directory?", PFILEDIRECTORYP);
    case PDELETEFILE:
        return delete_file_value(argv[0], "delete-file");
    case PMAKEDIRECTORY:
        return make_directory_value(argv[0], "make-directory");
    case PDELETEDIRECTORY:
        return delete_directory_value(argv[0], "delete-directory");
    case PRENAMEFILE:
        return rename_file_value(argv[0], argv[1], "rename-file");
    case PCURRENTDIRECTORY:
        return current_directory_value(argc, argv, "current-directory");
    case PDIRECTORYFILES:
        return directory_files_value(argv[0], "directory-files");
    case PTEMPFILEPATH:
        return temporary_file_path_value();
    case PGETENV:
        return getenv_value(argv[0], "get-environment-variable");
    case PGETENVS:
        return get_environment_variables_value();
    case POPENBINARYOUTPUT:
        return open_binary_output_file(argv[0], "open-binary-output-file");
    case PWRITEBYTEVEC:
        return write_bytevector_to_port(argc, argv, "write-bytevector");
    case PWRITEU8FILE:
        return write_u8_to_file(argv[0], argv[1]);
    case PREADU8FILE:
        return read_u8_from_file(argv[0]);
    case PREADBYTEVECINTO:
        return read_bytevector_into(argc, argv, "read-bytevector!");
    case PFEATURES:
        return make_features_list();
    case PMAKEHASHTABLE:
        return make_hash_table_value(HASH_EQUAL, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKESTRONGEQHASHTABLE:
    case PMAKEEQHASHTABLE:
        return make_hash_table_value(HASH_EQ, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKESTRONGEQVHASHTABLE:
    case PMAKEEQVHASHTABLE:
        return make_hash_table_value(HASH_EQV, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEEQUALHASHTABLE:
        return make_hash_table_value(HASH_EQUAL, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKESTRINGHASHTABLE:
        return make_hash_table_value(HASH_STRING, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKESTRINGCIHASHTABLE:
        return make_hash_table_value(HASH_STRING_CI, HASH_STRONG, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEKEYWEAKEQHASHTABLE:
        return make_hash_table_value(HASH_EQ, HASH_WEAK_KEY, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEKEYWEAKEQVHASHTABLE:
        return make_hash_table_value(HASH_EQV, HASH_WEAK_KEY, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEDATUMWEAKEQHASHTABLE:
        return make_hash_table_value(HASH_EQ, HASH_WEAK_DATUM, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEDATUMWEAKEQVHASHTABLE:
        return make_hash_table_value(HASH_EQV, HASH_WEAK_DATUM, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEKEYEPHEMERALEQHASHTABLE:
        return make_hash_table_value(HASH_EQ, HASH_EPHEMERAL_KEY, argc, argv,
                                     primitive_table[prim_id].name);
    case PMAKEKEYEPHEMERALEQVHASHTABLE:
        return make_hash_table_value(HASH_EQV, HASH_EPHEMERAL_KEY, argc, argv,
                                     primitive_table[prim_id].name);
    case PHASHTABLEEMPTYCOPY: {
        hash_table_data *ht =
            require_hash_table(argv[0], "hash-table-empty-copy");
        if (!ht)
            return TOK_ERROR;
        return allocate_hash_table(ht->equiv, ht->weakness, 0,
                                   "hash-table-empty-copy");
    }
    case PHASHTABLEP:
        return scheme_bool(IS_HASHTABLE(argv[0]));
    case PHASHTABLEREF:
        return hash_table_ref_value(argc, argv, "hash-table-ref");
    case PHASHTABLESET:
        return hash_table_set_pairs(argc, argv, "hash-table-set!");
    case PHASHTABLEDELETE:
        return hash_table_delete_keys(argc, argv, "hash-table-delete!");
    case PHASHTABLEEXISTS:
        return hash_table_exists_value(argv[0], argv[1],
                                       "hash-table-exists?");
    case PHASHTABLESIZE: {
        hash_table_data *ht = require_hash_table(argv[0], "hash-table-size");
        return ht ? store(ht->size) : TOK_ERROR;
    }
    case PHASHTABLECLEAR:
        return hash_table_clear_value(argv[0], "hash-table-clear!");
    case PHASHTABLEKEYS:
        return hash_table_enumerate(argv[0], "hash-table-keys", HT_KEYS);
    case PHASHTABLEVALUES:
        return hash_table_enumerate(argv[0], "hash-table-values", HT_VALUES);
    case PHASHTABLEALIST:
        return hash_table_enumerate(argv[0], "hash-table->alist", HT_ALIST);
    case PHASHTABLESNAPSHOT:
        return hash_table_enumerate(argv[0], "hash-table->alist", HT_SNAPSHOT);
    case PHASHTABLEENTRIES:
        return hash_table_enumerate(argv[0], "hash-table-entries", HT_ENTRIES);
    case PHASHTABLEPOP:
        return hash_table_pop(argv[0]);
    case PHASHTABLECOPY:
        return hash_table_copy_value(argc, argv, "hash-table-copy");
    case PHASHTABLEEQUIV: {
        hash_table_data *ht =
            require_hash_table(argv[0], "hash-table-equivalence-function");
        if (!ht)
            return TOK_ERROR;
        switch (ht->equiv) {
        case HASH_EQ:
            return mk_primop(PEQ);
        case HASH_EQV:
            return mk_primop(PEQV);
        case HASH_EQUAL:
            return mk_primop(PEQUALP);
        case HASH_STRING:
            return mk_primop(PSTREQ);
        case HASH_STRING_CI:
            return mk_primop(PSTREQI);
        }
        show_error("hash-table-equivalence-function: invalid equivalence");
        return TOK_ERROR;
    }
    case PHASHTABLEHASH:
        return hash_table_hash_value(argc, argv, "%hash-table-hash");
    case PHASH:
        return object_hash_value(argc, argv, HASH_EQUAL, "hash");
    case PSTRINGHASH:
        return string_hash_fnv(argv[0]);
    case PHASHBYIDENTITY:
        return object_hash_value(argc, argv, HASH_EQ, "hash-by-identity");
    default:
        show_error("misc primitive: unsupported id %u", prim_id);
        return TOK_ERROR;
    }
}

// The control primitives (PRIM_SPECIAL) are applied by the engines
// themselves, never through apply_primitive_argv.
static unsigned unsupported_special_primitive(unsigned prim_id)
{
    show_error("%s: must be applied by the evaluator",
               primitive_table[prim_id].name);
    return TOK_ERROR;
}

// ============================================================================
// MIT library support (stdlib.scm "MIT library procedures")
// ============================================================================

// MIT's runtime: the process's CPU time in seconds, as a flonum.
static unsigned runtime_value(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts) != 0) {
        show_error("runtime: clock_gettime failed");
        return TOK_ERROR;
    }
    return store_inexact((double)ts.tv_sec + (double)ts.tv_nsec / 1e9);
}

// MIT's compound-procedure?: a closure of either engine, not a primitive or
// a continuation.
static bool compound_procedure_p(unsigned proc)
{
    return is_bytecode_closure_object(proc) || IS_FUNCTION(proc);
}

// MIT's continuation?: what call/cc hands its receiver - the stdlib's
// dynamic-wind wrapper, named %continuation (the writer prints it as
// #[continuation N] by the same test) - or a raw engine continuation.
static bool continuation_p(unsigned proc)
{
    if (IS_CONT(proc) || (IS_CELL(proc) && CELL_TYPE(proc) == BT_VMCONT))
        return true;
    if (!compound_procedure_p(proc))
        return false;
    const char *name = procedure_name(proc);
    return name && strcmp(name, "%continuation") == 0;
}

// True if a and b are closures made by evaluating the same lambda: they
// share a code object (VM) or a body list (interpreter). The stdlib's
// parameter? uses it to recognise its parameter procedures.
static bool same_procedure_code_p(unsigned a, unsigned b)
{
    if (is_bytecode_closure_object(a) && is_bytecode_closure_object(b))
        return GET_CLOSURE_CODE(a) == GET_CLOSURE_CODE(b);
    if (IS_FUNCTION(a) && IS_FUNCTION(b) && IS_PAIR(CELL_CDR(a)) &&
        IS_PAIR(CELL_CDR(b)))
        return CELL_CAR(CELL_CDR(a)) == CELL_CAR(CELL_CDR(b));
    return false;
}

// The primitive's own implementation. apply_primitive_argv has already
// checked the argument count against primitive_table, and rooted argv unless
// the primitive is PRIM_NO_ALLOC.
static unsigned dispatch_primitive(unsigned prim_id, unsigned argc,
                                   unsigned *argv)
{
    switch (prim_id) {
    // Arithmetic - delegated to prim_numeric.c
    case PPLUS:
    case PMINUS:
    case PTIMES:
    case PDIV:
    case PMOD:
    case PREMAINDER:
    case PTRUNCATEDIVREM:
    case PFLOORDIVREM:
    case PQUOTIENT:
    case PABS:
        return apply_arithmetic_primitive(prim_id, argc, argv);

    // Numeric comparison - delegated to prim_compare.c
    case PEQUAL:
    case PLT:
    case PGT:
    case PLEQ:
    case PGEQ:
    case PMAXMIN:
        return apply_numeric_compare_primitive(prim_id, argc, argv);

    // Logic
    case PNOT:
    case PEQ:
    case PEQV:
    case PEQUALP:
        return apply_logic_primitive(prim_id, argc, argv);

    // List operations
    case PCONS:
    case PCAR:
    case PCDR:
    case PSETCAR:
    case PSETCDR:
    case PLIST:
    case PLENGTH:
    case PAPPEND:
    case PCONCATENATE:
    case PAPPENDREVERSE:
    case PREVERSE:
    case PSORTFIXNUMS:
    case PSORTSTRINGS:
    case PIOTAFIXNUMS:
    case PLISTCOPY:
    case PLASTPAIR:
    case PLISTREF:
        return apply_list_primitive(prim_id, argc, argv);

    // Type predicates - delegated to prim_type.c
    case PSYMP:
    case PNUMP:
    case PINTEGERP:
    case PREALP:
    case PEXACTP:
    case PINEXACTP:
    case PCOMPLEXP:
    case PRATIONALP:
    case PPROCP:
    case PCONSP:
    case PNULLP:
    case PSTRINGP:
    case PCHARP:
    case PVECTORP:
    case PBOOLP:
    case PLISTP:
        return apply_type_predicate(prim_id, argc, argv);

    // I/O - delegated to prim_io.c
    case PDISPLAY:
    case PWRITE:
    case PWRITESHARED:
    case PWRITESIMPLE:
    case PNEWLINE:
    case PFRESHLINE:
    case PREAD:
    case PREADCHAR:
    case PREADCHARNOHANG:
    case PUNREADCHAR:
    case PPEEKCHAR:
    case PWRITECHAR:
    case PEOF:
    case PEOFOBJECT:
    case PCHARREADY:
    case PU8READY:
    case PPEEKU8:
    case PREADLINE:
    case PREADSTRING:
    case PWRITESTRING:
    case PEXIT:
        return apply_io_primitive(prim_id, argc, argv);

    // Ports - delegated to prim_port.c
    case POPENINPUT:
    case POPENOUTPUT:
    case PCLOSEINPUT:
    case PCLOSEOUTPUT:
    case PINPUTPORTP:
    case POUTPUTPORTP:
    case PCURRENTINPUT:
    case PCURRENTOUTPUT:
    case PCURRENTERROR:
    case POPENOUTPUTSTRING:
    case PGETOUTPUTSTRING:
    case POPENINPUTSTRING:
    case PSTRINGPORTP:
    case PSETCURRENTINPUT:
    case PSETCURRENTOUTPUT:
    case PSETCURRENTERROR:
    case PFLUSHOUTPUT:
    case PPORTOPENP:
    case PINPUTPORTOPENP:
    case POUTPUTPORTOPENP:
    case PTEXTUALPORTP:
    case PBINARYPORTP:
        return apply_port_primitive(prim_id, argc, argv);

    // String operations
    case PSTRLEN:
    case PSTRREF:
    case PSTRSET:
    case PSTRAPP:
    case PSTRINGCONCATENATE:
    case PSUBSTR:
    case PSTRSLICE:
    case PSTR2SYM:
    case PSTR2UNINTSYM:
    case PSYM2STR:
    case PSYMLT:
    case PNUM2STR:
    case PSTR2NUM:
    case PMAKESTR:
    case PSTRCOPY:
    case PSTRCOPYRANGE:
    case PSTR2LIST:
    case PSTRRANGETOVEC:
    case PSTRSEARCHRANGE:
    case PSTRFINDCHARCI:
    case PSTRFINDCHARSET:
    case PSTRSPLITFIELDS:
    case PSTRMATCHLENGTH:
    case PSTRAFFIX:
    case PVECRANGETOSTR:
    case PLIST2STR:
    case PREVLIST2STR:
    case PSTRFILL:
    case PSTRNFD:
    case PSTRNFC:
    case PSTRNFKD:
    case PSTRNFKC:
    case PSTRFOLD:
    case PSTRUP:
    case PSTRDOWN:
    case PSTRTITLE:
    case PSTRING:
    case PSTRINGTOUTF8:
    case PUTF8TOSTRING:
    case PSTREQ:
    case PSTRLT:
    case PSTRGT:
    case PSTRLE:
    case PSTRGE:
    case PSTREQI:
    case PSTRLTI:
    case PSTRGTI:
    case PSTRLEI:
    case PSTRGEI:
        return apply_string_primitive(prim_id, argc, argv);

    // Character operations - delegated to prim_char.c
    case PCHARCODE:
    case PCODECHAR:
    case PCHARUP:
    case PCHARDOWN:
    case PCHARFOLD:
    case PCHAREQ:
    case PCHARLT:
    case PCHARGT:
    case PCHARLE:
    case PCHARGE:
    case PCHAREQI:
    case PCHARLTI:
    case PCHARGTI:
    case PCHARLEI:
    case PCHARGEI:
    case PCHARALPHA:
    case PCHARNUMERIC:
    case PCHARWHITE:
    case PCHARUPPER:
    case PCHARLOWER:
    case PCHARCOMBINING:
    case PSTRGRAPHEMEBOUNDARIES:
    case PCHARGRAPHEME:
    case PUNICODEASSIGNED:
    case PUNICODEPUNCTUATION:
    case PUNICODESYMBOL:
        return apply_char_primitive(prim_id, argc, argv);

    case PVECTOR:
        // apply_primitive_argv already roots these slots.
        return make_vector_from_rooted_argv(argc, argv);
    case PVECAPPEND:
        return make_vector_from_rooted_vectors(argc, argv);

    // Vector operations - delegated to prim_vector.c
    case PMAKEVEC:
    case PVECREF:
    case PVECSET:
    case PVECLEN:
    case PVECFILL:
    case PLIST2VEC:
    case PREVLIST2VEC:
    case PVEC2LIST:
    case PVECSPLICE:
    case PVECCOPYRANGE:
    case PVECSLICE:
        return apply_vector_primitive(prim_id, argc, argv);

    // Records - delegated to prim_record.c
    case PMAKERECORDTYPE:
    case PRECORDTYPEP:
    case PRECORDTYPENAME:
    case PRECORDTYPEFIELDNAMES:
    case PRECORDTYPEFIELDINDEX:
    case PRECORDTYPESEALEDP:
    case PRECORDLAYOUT:
    case PMAKERECORD:
    case PRECORDP:
    case PRECORDOFP:
    case PRECORDTYPEDESCRIPTOR:
    case PRECORDREF:
    case PRECORDSET:
    case PREGISTERBUILTINRECORDTYPE:
        return apply_record_primitive(prim_id, argc, argv);

    // Math functions - delegated to prim_math.c
    case PSQRT:
    case PEXPT:
    case PSIN:
    case PCOS:
    case PTAN:
    case PASIN:
    case PACOS:
    case PATAN:
    case PLOG:
    case PEXP:
    case PLOG1P:
    case PEXPM1:
    case PSQRT1PM1:
    case PLOG1PEXP:
    case PFLOOR:
    case PCEILING:
    case PTRUNCATE:
    case PROUND:
    case PRANDOMINTEGER:
    case PRANDOMREAL:
    case PRANDOMSEED:
        return apply_math_primitive(prim_id, argc, argv);

    // Miscellaneous local primitives
    case PCURRENTSECOND:
    case PCURRENTJIFFY:
    case PJIFFIESPERSECOND:
    case PEMERGENCYEXIT:
    case PERROR:
    case PGENSYM:
    case PSYNTAXTRANSFORMERP:
    case PGCSTATS:
    case PVALUES:
    case PCOMMANDLINE:
    case PWRITETOSTRING:
    case POPENBINARYINPUT:
    case PREADBYTEVEC:
    case PFILEEXISTS:
    case PFILEREGULARP:
    case PFILEDIRECTORYP:
    case PDELETEFILE:
    case PMAKEDIRECTORY:
    case PDELETEDIRECTORY:
    case PRENAMEFILE:
    case PCURRENTDIRECTORY:
    case PDIRECTORYFILES:
    case PTEMPFILEPATH:
    case PGETENV:
    case PGETENVS:
    case POPENBINARYOUTPUT:
    case PWRITEBYTEVEC:
    case PWRITEU8FILE:
    case PREADU8FILE:
    case PREADBYTEVECINTO:
    case PFEATURES:
    case PMAKEHASHTABLE:
    case PMAKESTRONGEQHASHTABLE:
    case PMAKEEQHASHTABLE:
    case PMAKESTRONGEQVHASHTABLE:
    case PMAKEEQVHASHTABLE:
    case PMAKEEQUALHASHTABLE:
    case PMAKESTRINGHASHTABLE:
    case PMAKESTRINGCIHASHTABLE:
    case PMAKEKEYWEAKEQHASHTABLE:
    case PMAKEKEYWEAKEQVHASHTABLE:
    case PMAKEDATUMWEAKEQHASHTABLE:
    case PMAKEDATUMWEAKEQVHASHTABLE:
    case PMAKEKEYEPHEMERALEQHASHTABLE:
    case PMAKEKEYEPHEMERALEQVHASHTABLE:
    case PHASHTABLEEMPTYCOPY:
    case PHASHTABLEP:
    case PHASHTABLEREF:
    case PHASHTABLESET:
    case PHASHTABLEDELETE:
    case PHASHTABLEEXISTS:
    case PHASHTABLESIZE:
    case PHASHTABLECLEAR:
    case PHASHTABLEKEYS:
    case PHASHTABLEVALUES:
    case PHASHTABLEALIST:
    case PHASHTABLESNAPSHOT:
    case PHASHTABLEENTRIES:
    case PHASHTABLEPOP:
    case PHASHTABLECOPY:
    case PHASHTABLEEQUIV:
    case PHASHTABLEHASH:
    case PHASH:
    case PSTRINGHASH:
    case PHASHBYIDENTITY:
        return apply_misc_primitive(prim_id, argc, argv);

    case PREGISTERWINDS: {
        if (!get_active_vm() || !ctx.global_environment || ctx.wind_transfer ||
            !is_bytecode_closure_object(argv[0]))
            return ctx.atom_false;
        unsigned stack = env_find_binding_cell(intern("*wind-stack*"),
                                                ctx.global_environment);
        unsigned thunk = env_find_binding_cell(intern("%within-continuation-thunk"),
                                                ctx.global_environment);
        if (!IS_PAIR(stack) || !IS_PAIR(thunk))
            return ctx.atom_false;
        ctx.wind_stack_cell = stack;
        ctx.wind_thunk_cell = thunk;
        ctx.wind_transfer = argv[0];
        return ctx.atom_true;
    }

    // The CPS interpreter intercepts gc-flip before this dispatch (eval.c) so
    // it can pass the current environment as the collection root. The VM
    // reaches here instead, and needs no such root: gc() walks every active
    // vm_state via gc_update_vm_roots(), so the VM's stack and frames are
    // rooted independently of the argument. Without this case the VM fell
    // through to "unknown primitive" and gc-flip was simply dead in the
    // default mode.
    case PGCFLIP:
        gc(0);
        return ctx.atom_true;

    // Procedural macro transformers - macros.c
    case PMACRORENAME:
    case PMACROCOMPARE:
    case PMACROERRORHANDLER:
    case PMACRORETURN:
    case PCLOSESYNTAX:
    case PMAKESYNCLOSURE:
    case PIDENTIFIERP:
    case PIDENTIFIEREQ:
        return macros_apply_syntactic_primitive(prim_id, argc, argv);

    // Numeric tower operations - delegated to prim_numtower.c
    case PNUMERATOR:
    case PDENOMINATOR:
    case PMAKERECT:
    case PMAKEPOLAR:
    case PREALPART:
    case PIMAGPART:
    case PMAGNITUDE:
    case PANGLE:
    case PEXACT2INEXACT:
    case PINEXACT2EXACT:
    case PRATIONALIZE:
    case PFINITE:
    case PINFINITE:
    case PNAN:
        return apply_numtower_primitive(prim_id, argc, argv);

    // Transcript
    case PTRANSCRIPTON:
    case PTRANSCRIPTOFF:
        return apply_transcript_primitive(prim_id, argc, argv);

    // R5RS environment procedures
    case PSCHEMEENV:
    case PNULLENV:
    case PR7RSENV:
    case PR7RSEXPORTS:
    case PIMPORTBINDINGREF:
        return apply_environment_primitive(prim_id, argc, argv);

    // Special cases handled elsewhere
    case PAPPLY:
    case PLOAD:
    case PCALLCC:
    case PCALLWITHVALUES:
    case PEVAL:
    case PINTERACTIONENV:
    case PRAISENOW:
        return unsupported_special_primitive(prim_id);

    // ========================================================================
    // Bitwise operations
    // ========================================================================
    case PBITWISEAND:
    case PBITWISEIOR:
    case PBITWISENOT:
    case PBITWISEXOR:
    case PARITHSHIFT:
    case PGCD:
    case PINTEGERLENGTH:
        return apply_bitwise_primitive(prim_id, argc, argv);

    // ========================================================================
    // Bytevector operations
    // ========================================================================
    case PMAKEBYTEVEC:
    case PBYTEVECREF:
    case PBYTEVECSET:
    case PBYTEVECLEN:
    case PBYTEVECCOPY:
    case PBYTEVECCOPYTO:
    case PBYTEVECAPPEND:
    case PBYTEVECCOLLECTCHUNKS:
    case PBYTEVECPREPENDCHUNKS:
    case PBYTEVEC:
    case PBYTEVECUP:
        return apply_bytevector_primitive(prim_id, argc, argv);

    case PPROCARITY:
        return procedure_arity_value(argv[0]);
    // MIT library support
    case PRUNTIME:
        return runtime_value();
    case PCOMPOUNDPROCP:
        return scheme_bool(compound_procedure_p(argv[0]));
    case PCONTINUATIONP:
        return scheme_bool(continuation_p(argv[0]));
    case PSAMEPROCCODEP:
        return scheme_bool(same_procedure_code_p(argv[0], argv[1]));
    case PDISCARDBACKTRACE:
        backtrace_discard_pending();
        return CELL_UNSPECIFIC;

    default:
        // c[ad]{2,4}r, memq ... assoc, list-tail
        if (prim_id >= PCAAR && prim_id <= PLISTTAIL)
            return apply_list_primitive(prim_id, argc, argv);
        show_error("unknown primitive: %u", prim_id);
        return TOK_ERROR;
    }
}

static bool primitive_argc_ok(const primitive_info *info, unsigned argc)
{
    return argc >= info->min_args &&
           (argc <= info->max_args || info->max_args == PRIM_ARGS_ANY);
}

bool primitive_check_argc(unsigned prim_id, unsigned argc)
{
    const primitive_info *info = primitive_info_for(prim_id);
    if (!info) {
        show_error("unknown primitive: %u", prim_id);
        return false;
    }
    if (primitive_argc_ok(info, argc))
        return true;
    primitive_arity_error(prim_id, argc);
    return false;
}

bool primitive_accepts_argc(unsigned prim_id, unsigned argc)
{
    return prim_id < PRIM_COUNT &&
           primitive_argc_ok(&primitive_table[prim_id], argc);
}

unsigned primitive_arity_error(unsigned prim_id, unsigned argc)
{
    const primitive_info *info = primitive_info_for(prim_id);
    if (!info) {
        show_error("unknown primitive: %u", prim_id);
        return TOK_ERROR;
    }
    // The builtin as the writer prints it, without allocating one.
    char repr[160];
    snprintf(repr, sizeof(repr), "#[compiled-procedure %u (\"%s\") %s]",
             primitive_hash_number(prim_id), info->name, info->name);
    char message[384];
    format_arity_text(message, sizeof(message), repr, argc, info->min_args,
                      info->max_args, info->max_args != PRIM_ARGS_ANY);
    show_error("%s", message);
    return TOK_ERROR;
}

unsigned apply_primitive_rooted(unsigned prim_id, unsigned argc, unsigned *argv)
{
    if (argc > 0 && !argv) {
        show_error("primitive: null argv");
        return TOK_ERROR;
    }
    if (prim_id >= PRIM_COUNT) {
        show_error("unknown primitive: %u", prim_id);
        return TOK_ERROR;
    }

    const primitive_info *info = &primitive_table[prim_id];
    if (!primitive_argc_ok(info, argc) &&
        !(info->flags & (PRIM_OWN_ARITY | PRIM_SPECIAL)))
        return primitive_arity_error(prim_id, argc);

    // The dispatch switch has this one call, so that it is inlined here.
    unsigned result = dispatch_primitive(prim_id, argc, argv);
    if ((info->flags & PRIM_UNSPECIFIC) && result != TOK_ERROR)
        return CELL_UNSPECIFIC;
    return result;
}

unsigned apply_primitive_argv(unsigned prim_id, unsigned argc, unsigned *argv)
{
    GC_GUARD;
    // Nothing can collect under a primitive that never allocates.
    if (argv && !primitive_has_flag(prim_id, PRIM_NO_ALLOC)) {
        for (unsigned i = 0; i < argc; i++)
            gc_protect(&argv[i]);
    }
    return apply_primitive_rooted(prim_id, argc, argv);
}

unsigned apply_primitive(unsigned prim_id, unsigned args)
{
    unsigned argc = 0;
    if (!list_length_checked(args, &argc, "primitive"))
        return TOK_ERROR;

    unsigned argv_stack[8];
    unsigned *argv = argv_stack;
    if (argc > sizeof(argv_stack) / sizeof(argv_stack[0])) {
        argv = checked_malloc_array(argc, sizeof(*argv));
        if (!argv) {
            show_error("primitive: out of memory");
            return TOK_ERROR;
        }
    }

    unsigned i = 0;
    for (unsigned it = args; it; it = cdr(it))
        argv[i++] = car(it);

    unsigned result = apply_primitive_argv(prim_id, argc, argv);

    if (argv != argv_stack)
        free(argv);
    return result;
}
