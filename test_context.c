// Unit tests for context and env modules
#define _POSIX_C_SOURCE 200809L
#include "bytecode.h"
#include "compile_internal.h"
#include "compiled_pattern.h"
#include "context.h"
#include "env.h"
#include "feature_table.h"
#include "prim_internal.h"
#include "primitive_table.h"
#include "primitives.h"
#include "reader.h"
#include "test_framework.h"
#include "types.h"
#include "vm_internal.h"
#include "writer.h"
#include <errno.h>
#include <fcntl.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <limits.h>
#include <stdlib.h>
#include <signal.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static unsigned test_gc_collector_from;
static unsigned test_gc_collector_to;

static unsigned test_gc_forward_one(unsigned value)
{
    return value == test_gc_collector_from ? test_gc_collector_to : value;
}

// ============================================================================
// Context Tests - Allocation
// ============================================================================

TEST(alloc_returns_valid_cell)
{
    unsigned x = alloc();
    ASSERT(x > 0);
    ASSERT(x < SEMISPACE_SIZE);
    PASS();
}

TEST(alloc_cells_are_distinct)
{
    unsigned x = alloc();
    unsigned y = alloc();
    unsigned z = alloc();
    ASSERT(x != y);
    ASSERT(y != z);
    ASSERT(x != z);
    PASS();
}

TEST(alloc_cons_creates_pair)
{
    unsigned x = alloc_cons(store(1), store(2));
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT_EQ(CELL_ID(car(x)), 1);
    ASSERT_EQ(CELL_ID(cdr(x)), 2);
    PASS();
}

// ============================================================================
// Context Tests - Numeric Storage
// ============================================================================

TEST(store_positive)
{
    unsigned x = store(42);
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(store_negative)
{
    unsigned x = store(-123);
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), -123);
    PASS();
}

TEST(store_zero)
{
    unsigned x = store(0);
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 0);
    PASS();
}

TEST(store_inexact)
{
    unsigned x = store_inexact(3.14159);
    ASSERT(CELL_TYPE(x) == BT_INEXACT);
    double val = to_double(x);
    ASSERT(val > 3.14 && val < 3.15);
    PASS();
}

TEST(store_rational)
{
    unsigned x = store_rational(1, 2);
    ASSERT(CELL_TYPE(x) == BT_RATIONAL);
    // Rational stores num in car(x), denom in cdr(x) - both are cells
    ASSERT_EQ(CELL_ID(car(x)), 1);
    ASSERT_EQ(CELL_ID(cdr(x)), 2);
    PASS();
}

TEST(store_rational_normalized)
{
    // 4/6 should normalize to 2/3
    unsigned x = normalize_rational(4, 6);
    ASSERT(CELL_TYPE(x) == BT_RATIONAL);
    ASSERT_EQ(CELL_ID(car(x)), 2);
    ASSERT_EQ(CELL_ID(cdr(x)), 3);
    PASS();
}

TEST(normalize_owned_rational)
{
    unsigned x = normalize_rational(INT64_MIN, -1);
    ASSERT(IS_BIGNUM(x));
    ASSERT(to_double(x) == 0x1p63);
    x = normalize_rational(2, INT64_MIN);
    ASSERT(IS_RATIONAL(x));
    ASSERT(CELL_ID(car(x)) == -1);
    ASSERT(CELL_ID(cdr(x)) == (INT64_C(1) << 62));

    x = normalize_rational_bignums(bn_from_string("18446744073709551617", 10),
                                   bn_from_int(-2));
    ASSERT(IS_RATIONAL(x));
    ASSERT(IS_BIGNUM(car(x)) && is_negative_number(car(x)));
    ASSERT(CELL_ID(cdr(x)) == 2);
    PASS();
}

TEST(store_rational_to_integer)
{
    // 6/3 should normalize to integer 2
    unsigned x = normalize_rational(6, 3);
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 2);
    PASS();
}

TEST(numeric_helpers_accept_direct_fixnum)
{
    ASSERT(is_numeric(MAKE_FIXNUM(42)));
    ASSERT(is_exact(MAKE_FIXNUM(-7)));
    ASSERT(to_double(MAKE_FIXNUM(5)) == 5.0);
    PASS();
}

TEST(numeric_helpers_reject_token_sentinels)
{
    ASSERT(!is_numeric(TOK_ERROR));
    ASSERT(!is_exact(TOK_ERROR));
    ASSERT(to_double(TOK_ERROR) == 0.0);
    PASS();
}

TEST(store_complex_accepts_direct_fixnum_parts)
{
    unsigned real = MAKE_FIXNUM(3);
    unsigned zero_imag = store_complex(real, MAKE_FIXNUM(0));
    ASSERT(zero_imag == real);

    unsigned complex = store_complex(real, MAKE_FIXNUM(4));
    ASSERT(CELL_TYPE(complex) == BT_COMPLEX);
    ASSERT(CELL_CAR(complex) == real);
    ASSERT(CELL_CDR(complex) == MAKE_FIXNUM(4));
    ASSERT(to_double(complex) == 3.0);
    PASS();
}

TEST(numeric_sign_helpers_accept_direct_fixnum)
{
    ASSERT(is_negative_number(MAKE_FIXNUM(-3)));
    ASSERT(!is_negative_number(MAKE_FIXNUM(3)));
    ASSERT(negate_number(MAKE_FIXNUM(3)) == MAKE_FIXNUM(-3));
    ASSERT(negate_number(MAKE_FIXNUM(-3)) == MAKE_FIXNUM(3));

    unsigned min_negated = negate_number(MAKE_FIXNUM(FIXNUM_MIN));
    ASSERT(CELL_TYPE(min_negated) == BT_NUM);
    ASSERT_EQ(CELL_ID(min_negated), -(int64_t)FIXNUM_MIN);
    ASSERT(!is_negative_number(TOK_ERROR));
    ASSERT_EQ(negate_number(TOK_ERROR), TOK_ERROR);
    PASS();
}

TEST(bignum_helpers_accept_direct_fixnum)
{
    bignum *bn = to_bignum(MAKE_FIXNUM(-42));
    ASSERT(bn != NULL);
    ASSERT_EQ(bn_sign(bn), -1);
    ASSERT_EQ(bn->len, 1);
    ASSERT_EQ(bn->limbs[0], 42);
    bn_free(bn);

    ASSERT(get_bignum(MAKE_FIXNUM(1)) == NULL);
    ASSERT(to_bignum(TOK_ERROR) == NULL);

    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_BIGNUM;
    CELL_PTR(bad) = NULL;
    ASSERT(get_bignum(bad) == NULL);
    ASSERT(to_bignum(bad) == NULL);
    PASS();
}

TEST(malformed_bignum_payload_is_safe)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_BIGNUM;
    CELL_PTR(bad) = NULL;
    unsigned other_bad = alloc();
    CELL_TYPE(other_bad) = BT_BIGNUM;
    CELL_PTR(other_bad) = NULL;

    ASSERT(!is_negative_number(bad));
    ASSERT_EQ(negate_number(bad), bad);
    ASSERT(!deep_equal(bad, other_bad));

    unsigned args[1] = {bad};
    ASSERT_EQ(apply_primitive_argv(PNUMP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PINTEGERP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PRATIONALP, 1, args), ctx.atom_false);
    ASSERT(apply_primitive_argv(PNUM2STR, 1, args) == TOK_ERROR);
    unsigned cmp_args[2] = {bad, store(0)};
    ASSERT(apply_primitive_argv(PEQUAL, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PLT, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PMOD, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PQUOTIENT, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PREMAINDER, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PABS, 1, args) == TOK_ERROR);

    CELL_PTR(bad) = (void *)(uintptr_t)1;
    ASSERT(!is_negative_number(bad));
    ASSERT_EQ(negate_number(bad), bad);
    ASSERT(!deep_equal(bad, other_bad));
    ASSERT_EQ(apply_primitive_argv(PNUMP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PINTEGERP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PRATIONALP, 1, args), ctx.atom_false);
    ASSERT(apply_primitive_argv(PNUM2STR, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PEQUAL, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PLT, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PMOD, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PQUOTIENT, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PREMAINDER, 2, cmp_args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PABS, 1, args) == TOK_ERROR);

    FILE *mem = tmpfile();
    ASSERT(mem != NULL);
    display_obj_port(bad, mem);
    fclose(mem);

    PASS();
}

TEST(malformed_symbol_payload_is_safe)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_ATOM;
    CELL_ID(bad) = INT64_MAX;
    ASSERT(!atom_is_valid(bad));

    unsigned args[1] = {bad};
    ASSERT_EQ(apply_primitive_argv(PSYM2STR, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PEOF, 1, args), ctx.atom_false);
    ASSERT(!is_eof_object(bad));

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);
    write_obj_port(bad, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "[invalid-symbol]");
    free(buf);
    PASS();
}

TEST(out_of_range_value_is_not_a_cell)
{
    unsigned bad = 2u * SEMISPACE_SIZE;
    ASSERT(!IS_CELL(bad));
    ASSERT(!IS_PAIR(bad));
    ASSERT(!IS_ATOM(bad));
    ASSERT(!is_numeric(bad));

    unsigned args[1] = {bad};
    ASSERT_EQ(apply_primitive_argv(PNUMP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PPROCP, 1, args), ctx.atom_false);
    ASSERT_EQ(collect(bad), bad);
    ASSERT_EQ(collect_to_old(bad), bad);
    PASS();
}

TEST(equal_hash_table_handles_cyclic_numeric_payload)
{
    unsigned cyclic = alloc();
    CELL_TYPE(cyclic) = BT_RATIONAL;
    CELL_CAR(cyclic) = cyclic;
    CELL_CDR(cyclic) = store(1);

    unsigned table = apply_primitive_argv(PMAKEEQUALHASHTABLE, 0, NULL);
    ASSERT(IS_HASHTABLE(table));
    unsigned args[3] = {table, cyclic, store(1)};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
    PASS();
}

TEST(nonblocking_file_character_readiness_waits_for_utf8)
{
    int fds[2];
    ASSERT(pipe(fds) == 0);
    int flags = fcntl(fds[0], F_GETFL);
    ASSERT(flags >= 0 && fcntl(fds[0], F_SETFL, flags | O_NONBLOCK) == 0);
    FILE *input = fdopen(fds[0], "r");
    ASSERT(input != NULL);
    GC_GUARD;
    unsigned port = make_file_port_cell(input, false, true, true, BT_INPORT,
                                        "test input");
    ASSERT(port != TOK_ERROR);
    gc_protect(&port);
    unsigned args[] = {port};
    const unsigned char scalar[] = {0xF0, 0x9F, 0x98, 0x80};
    ASSERT(write(fds[1], scalar, 1) == 1);
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), ctx.atom_false);
    ASSERT(write(fds[1], scalar + 1, 2) == 2);
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), ctx.atom_false);
    ASSERT(write(fds[1], scalar + 3, 1) == 1);
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_true);
    unsigned value = apply_primitive_argv(PREADCHARNOHANG, 1, args);
    ASSERT(IS_CHAR(value) && GET_CHAR_CODE(value) == 0x1F600);
    gc_protect(&value);
    args[0] = port; // Allocating the character can move the port.
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), ctx.atom_false);
    unsigned unread_args[] = {value, port};
    ASSERT_EQ(apply_primitive_argv(PUNREADCHAR, 2, unread_args), value);
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_true);
    value = apply_primitive_argv(PREADCHARNOHANG, 1, args);
    ASSERT(IS_CHAR(value) && GET_CHAR_CODE(value) == 0x1F600);
    args[0] = port;

    const struct {
        unsigned char bytes[4];
        size_t length;
        int scalar;
    } boundaries[] = {
        {{0xE0, 0xA0, 0x80}, 3, 0x0800},
        {{0xED, 0x9F, 0xBF}, 3, 0xD7FF},
        {{0xEE, 0x80, 0x80}, 3, 0xE000},
        {{0xF0, 0x90, 0x80, 0x80}, 4, 0x10000},
        {{0xF4, 0x8F, 0xBF, 0xBF}, 4, 0x10FFFF},
    };
    for (unsigned i = 0; i < sizeof(boundaries) / sizeof(*boundaries); i++) {
        ASSERT(write(fds[1], boundaries[i].bytes, boundaries[i].length) ==
               (ssize_t)boundaries[i].length);
        ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_true);
        value = apply_primitive_argv(PREADCHARNOHANG, 1, args);
        ASSERT(IS_CHAR(value) && GET_CHAR_CODE(value) == boundaries[i].scalar);
        args[0] = port;
    }

    // Invalid prefixes are already errors even while the writer stays open.
    // They must not require more bytes, and a failed read must restore them.
    const unsigned char invalid[][2] = {
        {0xF0, '('}, {0xE0, 0x80}, {0xED, 0xA0},
        {0xF0, 0x80}, {0xF4, 0x90},
    };
    for (unsigned i = 0; i < sizeof(invalid) / sizeof(*invalid); i++) {
        ASSERT(write(fds[1], invalid[i], 2) == 2);
        ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_true);
        ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error,
                      i == 0 ? "read-char-no-hang: invalid UTF-8 continuation byte"
                             : "read-char-no-hang: invalid UTF-8 sequence");
        ASSERT_EQ(reader_port_pending_bytes(input), 2);
        ASSERT_EQ(reader_port_getc(input), invalid[i][0]);
        ASSERT_EQ(reader_port_getc(input), invalid[i][1]);
    }

    // A truncated character at EOF is ready: the read reports an error
    // without blocking and without consuming the incomplete bytes.
    ASSERT(write(fds[1], scalar, 2) == 2);
    ASSERT(close(fds[1]) == 0);
    ASSERT_EQ(apply_primitive_argv(PCHARREADY, 1, args), ctx.atom_true);
    ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "read-char-no-hang: truncated UTF-8 sequence");
    ASSERT_EQ(apply_primitive_argv(PREADCHARNOHANG, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PCLOSEINPUT, 1, args), 0);
    PASS();
}

// A string-ci table hashes folded code points without allocating, keeps the
// original key, and still finds it after a collection moves the key.
TEST(string_ci_hash_table_folds_keys_across_gc)
{
    GC_GUARD;
    unsigned table = 0, key = 0, probe = 0;
    gc_protect(&table);
    gc_protect(&key);
    gc_protect(&probe);
    table = apply_primitive_argv(PMAKESTRINGCIHASHTABLE, 0, NULL);
    ASSERT(IS_HASHTABLE(table));
    key = make_string_copy("Straße");
    unsigned args[] = {table, key, MAKE_FIXNUM(7)};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
    gc(0);
    probe = make_string_copy("STRASSE");
    args[0] = table;
    args[1] = probe;
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(7));
    probe = make_string_copy("strasse!");
    args[0] = table;
    args[1] = probe;
    args[2] = MAKE_FIXNUM(0);
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 3, args), MAKE_FIXNUM(0));
    args[0] = table;
    unsigned keys = apply_primitive_argv(PHASHTABLEKEYS, 1, args);
    ASSERT(IS_PAIR(keys) && car(keys) == key && cdr(keys) == 0);
    PASS();
}

TEST(equivalent_procedure_cells_work_as_hash_keys)
{
    GC_GUARD;
    unsigned first = mk_primop(PPLUS), second = 0, table = 0;
    gc_protect(&first);
    gc_protect(&second);
    gc_protect(&table);
    second = mk_primop(PPLUS);
    ASSERT(first != second);
    ASSERT(values_eq(first, second));
    ASSERT(deep_equal(first, second));

    const unsigned makers[] = {PMAKEEQHASHTABLE, PMAKEEQVHASHTABLE,
                               PMAKEEQUALHASHTABLE};
    for (unsigned i = 0; i < sizeof(makers) / sizeof(*makers); i++) {
        table = apply_primitive_argv(makers[i], 0, NULL);
        ASSERT(IS_HASHTABLE(table));
        unsigned args[] = {table, first, MAKE_FIXNUM(123)};
        int64_t first_hash, second_hash;
        ASSERT(exact_int64_value(apply_primitive_argv(PHASHTABLEHASH, 2, args),
                                 &first_hash));
        args[0] = table;
        args[1] = second;
        ASSERT(exact_int64_value(apply_primitive_argv(PHASHTABLEHASH, 2, args),
                                 &second_hash));
        ASSERT_EQ(first_hash, second_hash);
        args[0] = table;
        args[1] = first;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
        args[1] = second;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(123));
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEEXISTS, 2, args), ctx.atom_true);
        gc(0);
        args[0] = table;
        args[1] = second;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(123));
        int64_t deleted;
        ASSERT(exact_int64_value(apply_primitive_argv(PHASHTABLEDELETE, 2, args),
                                 &deleted));
        ASSERT_EQ(deleted, 1);
        args[0] = table;
        unsigned size = apply_primitive_argv(PHASHTABLESIZE, 1, args);
        ASSERT(IS_NUM(size) && CELL_ID(size) == 0);
    }

    // equal? and equal-keyed tables also compare procedures nested in data.
    unsigned left = alloc_cons(first, 0), right = 0;
    gc_protect(&left);
    gc_protect(&right);
    right = alloc_cons(second, 0);
    ASSERT(deep_equal(left, right));
    table = apply_primitive_argv(PMAKEEQUALHASHTABLE, 0, NULL);
    unsigned args[] = {table, left, MAKE_FIXNUM(42)};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
    args[1] = right;
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(42));

    first = make_typed_cell(BT_FUNCTION, MAKE_FIXNUM(1), MAKE_FIXNUM(2));
    second = make_typed_cell(BT_FUNCTION, MAKE_FIXNUM(1), MAKE_FIXNUM(2));
    ASSERT(values_eq(first, second));
    ASSERT(deep_equal(first, second));
    for (unsigned i = 0; i < sizeof(makers) / sizeof(*makers); i++) {
        table = apply_primitive_argv(makers[i], 0, NULL);
        args[0] = table;
        args[1] = first;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
        args[1] = second;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(42));
    }

    // Closure payloads are heap references and change when their children
    // move. Rehashing after collection must use the updated payload.
    left = alloc_cons(MAKE_FIXNUM(1), 0);
    right = alloc_cons(MAKE_FIXNUM(2), 0);
    first = make_typed_cell(BT_FUNCTION, left, right);
    second = make_typed_cell(BT_FUNCTION, left, right);
    for (unsigned i = 0; i < sizeof(makers) / sizeof(*makers); i++) {
        table = apply_primitive_argv(makers[i], 0, NULL);
        args[0] = table;
        args[1] = first;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
        gc(0);
        args[0] = table;
        args[1] = second;
        ASSERT(values_eq(first, second));
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, args), MAKE_FIXNUM(42));
    }
    PASS();
}

TEST(utf8_cursors_survive_interleaved_scans)
{
    char buffers[][11] = {"aλ中𝄞", "λ中𝄞a", "中𝄞aλ", "𝄞aλ中"};
    const size_t offsets[][5] = {
        {0, 1, 3, 6, 10}, {0, 2, 5, 9, 10},
        {0, 3, 7, 8, 10}, {0, 4, 5, 7, 10}
    };
    for (int j = 0; j < 4; j++)
        string_register(buffers[j]);

    for (int step = 0; step <= 8; step++) {
        size_t index = step <= 4 ? step : 8 - step;
        for (int j = 0; j < 4; j++) {
            size_t offset;
            ASSERT(scheme_utf8_byte_offset_for_index(buffers[j], index, true,
                                                    &offset, NULL));
            ASSERT_EQ(offset, offsets[j][index]);
        }
        // Check retention directly, without a timing threshold.
        for (int j = 0; j < 4; j++) {
            string_utf8_cache *cache = string_buffer_cache(buffers[j]);
            ASSERT(cache != NULL);
            ASSERT_EQ(cache->index, index);
            ASSERT_EQ(cache->offset, offsets[j][index]);
        }
    }
    for (int j = 0; j < 4; j++)
        string_unregister(buffers[j]);
    PASS();
}

TEST(utf8_sparse_offsets_follow_scattered_reads)
{
    char buffer[2561];
    for (size_t i = 0; i < 256; i++)
        memcpy(buffer + 10 * i, "aλ中𝄞", 10);
    buffer[2560] = 0;
    string_register(buffer);
    string_utf8_cache *cache = string_buffer_cache(buffer);
    const size_t within[] = {0, 1, 3, 6};
    size_t offset;
    for (size_t i = 0; i <= 1024; i++) {
        ASSERT(scheme_utf8_byte_offset_for_index(buffer, i, true, &offset, NULL));
        ASSERT_EQ(offset, 10 * (i / 4) + within[i % 4]);
    }
    ASSERT(!cache->indexed);
    for (size_t i = 0; i < 1024; i++) {
        size_t k = (i * 397) % 1024;
        ASSERT(scheme_utf8_byte_offset_for_index(buffer, k, false, &offset, NULL));
        ASSERT_EQ(offset, 10 * (k / 4) + within[k % 4]);
    }
    ASSERT(cache->indexed);
    ASSERT(!scheme_utf8_byte_offset_for_index(buffer, 1024, false, &offset, NULL));
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 1024, true, &offset, NULL));
    ASSERT_EQ(offset, 2560);
    string_unregister(buffer);

    memset(buffer, 'x', 2560);
    string_register(buffer);
    for (size_t i = 0; i < 1024; i++) {
        size_t k = (i * 397) % 2560;
        ASSERT(scheme_utf8_byte_offset_for_index(buffer, k, false, &offset, NULL));
        ASSERT_EQ(offset, k);
    }
    ASSERT(!string_buffer_cache(buffer)->indexed);
    string_unregister(buffer);
    PASS();
}

TEST(utf8_sparse_offsets_survive_gc_and_track_view_edits)
{
    GC_GUARD;
    char buffer[2049];
    for (size_t i = 0; i < 1024; i++)
        memcpy(buffer + 2 * i, "λ", 2);
    buffer[2048] = 0;
    unsigned root = make_string_copy(buffer);
    gc_protect(&root);
    unsigned range[] = {root, MAKE_FIXNUM(4), MAKE_FIXNUM(1020)};
    unsigned view = apply_primitive_argv(PSTRSLICE, 3, range);
    ASSERT(string_cell_is_view(view));
    gc_protect(&view);
    uint32_t code;
    for (unsigned pass = 0; pass < 3; pass++) {
        for (unsigned j = 0; j < 2; j++) {
            char *data = GET_STRING_PTR(j ? view : root);
            size_t offset;
            ASSERT(scheme_utf8_char_at(data, 256, &code));
            ASSERT(scheme_utf8_byte_offset_for_index(data, 900, false, &offset, NULL));
            ASSERT_EQ(offset, pass == 2 ? 1802 : 1800);
            ASSERT(string_buffer_cache(data)->indexed);
        }
        gc(0);
        unsigned value = make_char(pass == 0 ? 0x03BC : pass == 1 ? 0x1D11E : 'a');
        unsigned args[] = {pass == 2 ? root : view,
                           MAKE_FIXNUM(pass == 2 ? 132 : 128), value};
        ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), CELL_UNSPECIFIC);
        for (unsigned j = 0; j < 2; j++) {
            char *data = GET_STRING_PTR(j ? view : root);
            // Refreshing a view can already have rebuilt the root index.
            if (pass == 0 || j)
                ASSERT_EQ(string_buffer_cache(data)->indexed, (pass == 0));
            ASSERT(scheme_utf8_char_at(data, j ? 128 : 132, &code));
            ASSERT_EQ(code, pass == 0 ? 0x03BC : pass == 1 ? 0x1D11E : 'a');
            size_t offset;
            ASSERT(scheme_utf8_byte_offset_for_index(data, 900, false, &offset, NULL));
            ASSERT_EQ(offset, pass == 0 ? 1800 : pass == 1 ? 1802 : 1799);
        }
    }
    // Collect the view so no refresh can repopulate the root on splice.
    view = 0;
    gc(0);
    ASSERT(string_buffer_cache(GET_STRING_PTR(root))->indexed);
    unsigned replacement = make_char(0x03BB);
    unsigned edit[] = {root, MAKE_FIXNUM(132), replacement};
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, edit), CELL_UNSPECIFIC);
    ASSERT(!string_buffer_cache(GET_STRING_PTR(root))->indexed);
    // A prefix read between edits must not evict the cursor at 132.
    size_t prefix;
    ASSERT(scheme_utf8_byte_offset_for_index(GET_STRING_PTR(root), 4, false,
                                             &prefix, NULL));
    ASSERT_EQ(prefix, 8);
    ASSERT(scheme_utf8_char_at(GET_STRING_PTR(root), 133, &code));
    ASSERT_EQ(code, 0x03BB);
    ASSERT(!string_buffer_cache(GET_STRING_PTR(root))->indexed);
    ASSERT(scheme_utf8_char_at(GET_STRING_PTR(root), 901, &code));
    ASSERT_EQ(code, 0x03BB);
    root = 0;
    gc(0);
    PASS();
}

TEST(string_splice_forgets_unregistered_buffer_sizes)
{
    char *buffer = checked_string_copy_len("abcd", 4);
    ASSERT(buffer != NULL);
    string_register(buffer);
    buffer = string_buffer_splice(buffer, 4, 1, 1, 1, "λ", 2);
    ASSERT(buffer != NULL);
    ASSERT(string_is_registered(buffer));
    ASSERT_EQ(string_buffer_edit_length(buffer, 3), 5);
    string_unregister(buffer);
    ASSERT(!string_is_registered(buffer));

    // Reuse the allocation and registry slot with a shorter string.
    memcpy(buffer, "ab", 3);
    string_register(buffer);
    ASSERT_EQ(string_buffer_edit_length(buffer, 1), 2);
    string_unregister(buffer);
    free(buffer);
    PASS();
}

TEST(utf8_cursor_distinguishes_reused_buffer_addresses)
{
    char *buffer = checked_string_copy_len("a𝄞b", sizeof("a𝄞b") - 1);
    ASSERT(buffer != NULL);
    string_register(buffer);
    size_t offset;
    const char *error = NULL;
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 2, false, &offset, &error));
    ASSERT_EQ(offset, 5);

    string_unregister(buffer);
    memcpy(buffer, "λab", sizeof("λab"));
    string_register(buffer);
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 2, false, &offset, &error));
    ASSERT_EQ(offset, 3);
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 1, false, &offset, &error));
    ASSERT_EQ(offset, 2);
    string_unregister(buffer);
    free(buffer);
    PASS();
}

TEST(string_immutability_follows_registration)
{
    char buffer[] = "abc";
    string_register(buffer);
    ASSERT(!string_is_immutable(buffer));
    string_mark_immutable(buffer);
    string_register(buffer); // Repeated registration preserves the flag.
    ASSERT(string_is_immutable(buffer));
    string_unregister(buffer);
    ASSERT(!string_is_immutable(buffer));

    // Reuse both the buffer address and a recycled registry node.
    string_register(buffer);
    ASSERT(!string_is_immutable(buffer));
    string_unregister(buffer);
    PASS();
}

TEST(string_port_sync_distinguishes_reused_buffer_addresses)
{
    unsigned source = make_string_copy("a𝄞b");
    string_port *port = strport_from_string_cell(source, 0, 3);
    ASSERT(port != NULL);
    ASSERT(strport_sync_source(port));
    uint64_t generation = port->synced_generation;

    char *unrelated = checked_string_copy_len("unrelated", 9);
    ASSERT(unrelated != NULL);
    string_register(unrelated);
    string_unregister(unrelated);
    free(unrelated);
    ASSERT(strport_sync_source(port));
    ASSERT(port->synced_generation == generation);

    // Re-register the same address with different character boundaries.
    char *buffer = GET_STRING_PTR(source);
    string_unregister(buffer);
    memcpy(buffer, "λab", sizeof("λab"));
    string_register(buffer);
    port->pos = 1;
    port->source_pos_chars = 1;
    ASSERT(strport_sync_source(port));
    ASSERT(port->synced_generation != generation);
    ASSERT_EQ(port->pos, 2);
    ASSERT_EQ(strport_getc(port), 'a');
    strport_free(port);
    PASS();
}

TEST(string_set_of_existing_scalar_keeps_buffers_registered)
{
    GC_GUARD;
    unsigned original = make_string_copy("aλ𝄞");
    gc_protect(&original);
    unsigned slice_args[] = {original, MAKE_FIXNUM(1), MAKE_FIXNUM(3)};
    unsigned slice = apply_primitive_argv(PSTRSLICE, 3, slice_args);
    ASSERT(IS_STRING(slice));
    gc_protect(&slice);
    unsigned value = make_char(0x1D11E);
    unsigned args[] = {slice, MAKE_FIXNUM(1), value};
    uint64_t epoch = string_buffer_epoch;

    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), CELL_UNSPECIFIC);
    ASSERT(string_buffer_epoch == epoch);
    ASSERT_STR_EQ(GET_STRING_PTR(original), "aλ𝄞");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "λ𝄞");

    args[1] = MAKE_FIXNUM(2);
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), TOK_ERROR);
    PASS();
}

TEST(string_copy_of_existing_range_keeps_buffers_registered)
{
    GC_GUARD;
    unsigned original = make_string_copy("aλ𝄞z");
    gc_protect(&original);
    unsigned slice_args[] = {original, MAKE_FIXNUM(1), MAKE_FIXNUM(3)};
    unsigned slice = apply_primitive_argv(PSTRSLICE, 3, slice_args);
    ASSERT(IS_STRING(slice));
    gc_protect(&slice);
    unsigned source = make_string_copy("bλ𝄞x");
    unsigned args[] = {slice, MAKE_FIXNUM(0), source, MAKE_FIXNUM(1),
                       MAKE_FIXNUM(3)};
    uint64_t epoch = string_buffer_epoch;

    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(2));
    ASSERT(string_buffer_epoch == epoch);
    ASSERT_STR_EQ(GET_STRING_PTR(original), "aλ𝄞z");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "λ𝄞");

    args[2] = make_string_copy("bΩ𝄞x");
    args[0] = slice;
    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(2));
    ASSERT_STR_EQ(GET_STRING_PTR(original), "aΩ𝄞z");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "Ω𝄞");
    PASS();
}

TEST(string_copy_ascii_overlap_keeps_source_buffer_and_updates_view)
{
    GC_GUARD;
    unsigned source = make_string_copy("λabcd𝄞");
    gc_protect(&source);
    unsigned view_args[] = {source, MAKE_FIXNUM(1), MAKE_FIXNUM(5)};
    unsigned view = apply_primitive_argv(PSTRSLICE, 3, view_args);
    ASSERT(IS_STRING(view));
    gc_protect(&view);
    char *buffer = GET_STRING_PTR(source);

    unsigned args[] = {source, MAKE_FIXNUM(2), source, MAKE_FIXNUM(1),
                       MAKE_FIXNUM(4)};
    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(5));
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT_STR_EQ(buffer, "λaabc𝄞");
    ASSERT_STR_EQ(GET_STRING_PTR(view), "aabc");

    args[1] = MAKE_FIXNUM(1);
    args[3] = MAKE_FIXNUM(2);
    args[4] = MAKE_FIXNUM(5);
    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(4));
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT_STR_EQ(buffer, "λabcc𝄞");
    ASSERT_STR_EQ(GET_STRING_PTR(view), "abcc");
    PASS();
}

TEST(string_copy_reuses_buffer_only_when_utf8_boundaries_match)
{
    GC_GUARD;
    unsigned dest = make_string_copy("λa€");
    gc_protect(&dest);
    unsigned source = make_string_copy("Ωb雪");
    unsigned args[] = {dest, MAKE_FIXNUM(0), source, MAKE_FIXNUM(0),
                       MAKE_FIXNUM(3)};
    char *buffer = GET_STRING_PTR(dest);
    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(3));
    ASSERT(GET_STRING_PTR(dest) == buffer);
    ASSERT_STR_EQ(buffer, "Ωb雪");

    args[2] = make_string_copy("bΩ雪");
    args[0] = dest;
    uint64_t epoch = string_buffer_epoch;
    ASSERT_EQ(apply_primitive_argv(PSTRCOPYRANGE, 5, args), store(3));
    ASSERT(string_buffer_epoch != epoch);
    ASSERT_STR_EQ(GET_STRING_PTR(dest), "bΩ雪");
    size_t offset;
    const char *error = NULL;
    ASSERT(scheme_utf8_byte_offset_for_index(GET_STRING_PTR(dest), 1, false,
                                            &offset, &error));
    ASSERT_EQ(offset, 1);
    PASS();
}

TEST(string_set_same_width_keeps_source_buffer_and_refreshes_views)
{
    GC_GUARD;
    unsigned source = make_string_copy("aλz");
    gc_protect(&source);
    char *buffer = GET_STRING_PTR(source);
    unsigned omega = make_char(0x03A9);
    unsigned args[] = {source, MAKE_FIXNUM(1), omega};
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), CELL_UNSPECIFIC);
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT_STR_EQ(buffer, "aΩz");

    unsigned slice_args[] = {source, MAKE_FIXNUM(1), MAKE_FIXNUM(3)};
    unsigned slice = apply_primitive_argv(PSTRSLICE, 3, slice_args);
    ASSERT(IS_STRING(slice));
    gc_protect(&slice);
    char *slice_buffer = GET_STRING_PTR(slice);
    unsigned other_args[] = {source, MAKE_FIXNUM(2), MAKE_FIXNUM(3)};
    unsigned other = apply_primitive_argv(PSTRSLICE, 3, other_args);
    ASSERT(IS_STRING(other));
    gc_protect(&other);
    char *other_buffer = GET_STRING_PTR(other);
    unsigned replacement = make_char(0x03BB);
    unsigned set_args[] = {slice, MAKE_FIXNUM(0), replacement};
    uint64_t epoch = string_buffer_epoch;
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, set_args), CELL_UNSPECIFIC);
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT(GET_STRING_PTR(slice) == slice_buffer);
    ASSERT(GET_STRING_PTR(other) == other_buffer);
    ASSERT(string_buffer_epoch == epoch);
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "λz");
    ASSERT_STR_EQ(GET_STRING_PTR(other), "z");
    ASSERT_STR_EQ(buffer, "aλz");
    PASS();
}

TEST(string_fill_ascii_range_keeps_source_buffer_and_refreshes_views)
{
    GC_GUARD;
    unsigned source = make_string_copy("λabcd𝄞");
    gc_protect(&source);
    unsigned slice_args[] = {source, MAKE_FIXNUM(2), MAKE_FIXNUM(5)};
    unsigned slice = apply_primitive_argv(PSTRSLICE, 3, slice_args);
    ASSERT(IS_STRING(slice));
    gc_protect(&slice);
    char *buffer = GET_STRING_PTR(source);

    unsigned fill = make_char('x');
    unsigned args[] = {source, fill, MAKE_FIXNUM(1), MAKE_FIXNUM(4)};
    ASSERT_EQ(apply_primitive_argv(PSTRFILL, 4, args), CELL_UNSPECIFIC);
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT_STR_EQ(buffer, "λxxxd𝄞");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "xxd");
    char *slice_buffer = GET_STRING_PTR(slice);

    // Shrinking the character before the slice moves its byte offsets in
    // the parent. Its own contents and backing buffer stay valid.
    args[0] = source;
    args[2] = MAKE_FIXNUM(0);
    args[3] = MAKE_FIXNUM(1);
    ASSERT_EQ(apply_primitive_argv(PSTRFILL, 4, args), CELL_UNSPECIFIC);
    ASSERT_STR_EQ(GET_STRING_PTR(source), "xxxxd𝄞");
    ASSERT(GET_STRING_PTR(slice) == slice_buffer);
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "xxd");

    unsigned snow = make_char(0x96EA);
    unsigned set_args[] = {slice, MAKE_FIXNUM(2), snow};
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, set_args), CELL_UNSPECIFIC);
    ASSERT_STR_EQ(GET_STRING_PTR(source), "xxxx雪𝄞");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "xx雪");
    PASS();
}

TEST(string_fill_reuses_buffer_only_at_matching_utf8_widths)
{
    GC_GUARD;
    unsigned source = make_string_copy("aλΩ雪");
    gc_protect(&source);
    unsigned fill = make_char(0x00E9);
    unsigned args[] = {source, fill, MAKE_FIXNUM(1), MAKE_FIXNUM(3)};
    char *buffer = GET_STRING_PTR(source);
    ASSERT_EQ(apply_primitive_argv(PSTRFILL, 4, args), CELL_UNSPECIFIC);
    ASSERT(GET_STRING_PTR(source) == buffer);
    ASSERT_STR_EQ(buffer, "aéé雪");

    // The whole buffer is eight bytes but its first and last widths differ.
    args[2] = MAKE_FIXNUM(0);
    args[3] = MAKE_FIXNUM(4);
    uint64_t epoch = string_buffer_epoch;
    ASSERT_EQ(apply_primitive_argv(PSTRFILL, 4, args), CELL_UNSPECIFIC);
    ASSERT(string_buffer_epoch != epoch);
    ASSERT_STR_EQ(GET_STRING_PTR(source), "éééé");
    PASS();
}

TEST(string_set_width_change_splices_and_keeps_cached_count)
{
    GC_GUARD;
    unsigned source = make_string_copy("abcd");
    gc_protect(&source);
    size_t chars;
    const char *error = NULL;
    ASSERT(scheme_utf8_count_chars(GET_STRING_PTR(source), &chars, &error));
    ASSERT_EQ(chars, 4);
    uint64_t generation, after;
    ASSERT(string_buffer_generation(GET_STRING_PTR(source), &generation));
    uint64_t epoch = string_buffer_epoch;

    unsigned args[] = {source, MAKE_FIXNUM(1), make_char(0x03BB)};
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), CELL_UNSPECIFIC);
    char *buffer = GET_STRING_PTR(source);
    ASSERT_STR_EQ(buffer, "aλcd");
    ASSERT(string_is_registered(buffer));
    ASSERT(string_buffer_epoch != epoch);
    ASSERT(string_buffer_generation(buffer, &after));
    ASSERT(after != generation);
    // The count survives the splice; the buffer is no longer ASCII.
    string_utf8_cache *cache = string_buffer_cache(buffer);
    ASSERT(cache != NULL);
    ASSERT_EQ(cache->info, 5);
    ASSERT(!scheme_utf8_is_ascii(buffer));
    size_t offset;
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 3, false, &offset,
                                            &error));
    ASSERT_EQ(offset, 4);
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 1, false, &offset,
                                            &error));
    ASSERT_EQ(offset, 1);

    // Narrowing back keeps the count; offsets follow the new bytes.
    args[0] = source;
    args[2] = make_char('b');
    ASSERT_EQ(apply_primitive_argv(PSTRSET, 3, args), CELL_UNSPECIFIC);
    buffer = GET_STRING_PTR(source);
    ASSERT_STR_EQ(buffer, "abcd");
    ASSERT(string_is_registered(buffer));
    // With its last non-ASCII character gone the buffer is known ASCII
    // again, so indexing and case mapping keep their O(1) fast paths.
    ASSERT(scheme_utf8_is_ascii(buffer));
    ASSERT_EQ(scheme_utf8_byte_length(buffer), 4);
    ASSERT(scheme_utf8_count_chars(buffer, &chars, &error));
    ASSERT_EQ(chars, 4);
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 3, false, &offset,
                                            &error));
    ASSERT_EQ(offset, 3);
    ASSERT(scheme_utf8_byte_offset_for_index(buffer, 4, true, &offset,
                                            &error));
    ASSERT_EQ(offset, 4);
    PASS();
}

TEST(string_slice_set_survives_an_exhausted_nursery)
{
    GC_GUARD;
    char buffer[INT_CACHE_MAX + 16];
    memset(buffer, 'a', sizeof(buffer) - 1);
    buffer[sizeof(buffer) - 1] = '\0';
    unsigned original = make_string_copy(buffer);
    gc_protect(&original);
    unsigned slice_args[3] = {original, MAKE_FIXNUM(INT_CACHE_MAX + 1),
                             MAKE_FIXNUM(INT_CACHE_MAX + 3)};
    unsigned slice = apply_primitive_argv(PSTRSLICE, 3, slice_args);
    ASSERT(IS_STRING(slice));
    gc_protect(&slice);
    unsigned value = make_char(0x1D11E);
    gc_protect(&value);
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    unsigned args[3] = {slice, MAKE_FIXNUM(1), value};
    unsigned result = apply_primitive_argv(PSTRSET, 3, args);
    ASSERT(result != TOK_ERROR);
    ASSERT_STR_EQ(GET_STRING_PTR(original) + INT_CACHE_MAX + 1,
                  "a𝄞aaaaaaaaaaaa");
    ASSERT_STR_EQ(GET_STRING_PTR(slice), "a𝄞");
    PASS();
}

TEST(weak_tables_prune_young_entries_on_dirty_cards)
{
    GC_GUARD;
    unsigned keys = apply_primitive_argv(PMAKEKEYWEAKEQHASHTABLE, 0, NULL);
    gc_protect(&keys);
    unsigned data = apply_primitive_argv(PMAKEDATUMWEAKEQVHASHTABLE, 0, NULL);
    gc_protect(&data);
    minor_gc(0);
    ASSERT(is_in_old_gen(keys) && is_in_old_gen(data));

    unsigned live = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&live);
    unsigned dead = alloc_cons(MAKE_FIXNUM(2), 0);
    ASSERT(is_in_nursery(live) && is_in_nursery(dead));
    unsigned pairs[] = {keys, live, MAKE_FIXNUM(1), dead, MAKE_FIXNUM(2)};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 5, pairs), CELL_UNSPECIFIC);
    unsigned values[] = {data, MAKE_FIXNUM(1), live, MAKE_FIXNUM(2), dead};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 5, values), CELL_UNSPECIFIC);
    minor_gc(0);
    ASSERT(is_in_old_gen(live));
    ASSERT_EQ(GET_HASHTABLE_PTR(keys)->size, 1);
    ASSERT_EQ(GET_HASHTABLE_PTR(data)->size, 1);
    unsigned key_ref[] = {keys, live};
    unsigned data_ref[] = {data, MAKE_FIXNUM(1)};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, key_ref), MAKE_FIXNUM(1));
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, data_ref), live);

    live = 0;
    minor_gc(0);
    ASSERT_EQ(GET_HASHTABLE_PTR(keys)->size, 1);
    ASSERT_EQ(GET_HASHTABLE_PTR(data)->size, 1);
    gc(0);
    ASSERT_EQ(GET_HASHTABLE_PTR(keys)->size, 0);
    ASSERT_EQ(GET_HASHTABLE_PTR(data)->size, 0);
    PASS();
}

TEST(ephemeral_tables_trace_young_chains_from_old_keys)
{
    GC_GUARD;
    unsigned table = apply_primitive_argv(PMAKEKEYEPHEMERALEQHASHTABLE, 0, NULL);
    gc_protect(&table);
    unsigned root = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&root);
    minor_gc(0);
    ASSERT(is_in_old_gen(table) && is_in_old_gen(root));

    unsigned middle = alloc_cons(MAKE_FIXNUM(2), 0);
    unsigned link = alloc_cons(middle, 0);
    unsigned back = alloc_cons(MAKE_FIXNUM(3), 0);
    ASSERT(is_in_nursery(middle) && is_in_nursery(back));
    unsigned pairs[] = {table, root, link, middle, MAKE_FIXNUM(42), back, back};
    ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 7, pairs), CELL_UNSPECIFIC);
    minor_gc(0);
    ASSERT_EQ(GET_HASHTABLE_PTR(table)->size, 2);
    unsigned ref[] = {table, root};
    unsigned promoted = apply_primitive_argv(PHASHTABLEREF, 2, ref);
    ASSERT(IS_PAIR(promoted) && is_in_old_gen(promoted));
    ref[1] = car(promoted);
    ASSERT(IS_PAIR(ref[1]) && is_in_old_gen(ref[1]));
    ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, ref), MAKE_FIXNUM(42));
    root = 0;
    gc(0);
    ASSERT_EQ(GET_HASHTABLE_PTR(table)->size, 0);
    PASS();
}

TEST(stable_hash_keys_keep_collision_chains_across_gc)
{
    GC_GUARD;
    unsigned table = 0, first = 0, second = 0;
    gc_protect(&table);
    gc_protect(&first);
    gc_protect(&second);
    const unsigned makers[] = {PMAKEEQHASHTABLE, PMAKEEQVHASHTABLE,
                               PMAKEEQUALHASHTABLE, PMAKESTRINGHASHTABLE,
                               PMAKESTRINGCIHASHTABLE};
    for (unsigned i = 0; i < sizeof(makers) / sizeof(*makers); i++) {
        table = apply_primitive_argv(makers[i], 0, NULL);
        ASSERT(IS_HASHTABLE(table));
        hash_table_data *ht = GET_HASHTABLE_PTR(table);
        // Both pairs collide in the initial 32 buckets. Rehashing reverses
        // a chain, even when every entry stays in its original bucket.
        if (ht->equiv == HASH_STRING || ht->equiv == HASH_STRING_CI) {
            first = make_string_copy("a");
            second = make_string_copy("!");
        } else {
            first = MAKE_FIXNUM(1);
            second = make_char(129); // Heap character with a stable payload.
        }
        unsigned value = alloc_cons(MAKE_FIXNUM(7), 0);
        unsigned args[] = {table, first, value, second, MAKE_FIXNUM(8)};
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 5, args), CELL_UNSPECIFIC);
        unsigned bucket = ht->pop_limit - 1;
        ASSERT(bucket < ht->capacity);
        hash_entry *head = ht->buckets[bucket];
        ASSERT(head && head->next);
        minor_gc(0);
        ASSERT(ht->buckets[bucket] == head);
        gc(0);
        ASSERT(ht->buckets[bucket] == head);
        unsigned ref[] = {table, first};
        value = apply_primitive_argv(PHASHTABLEREF, 2, ref);
        ASSERT(IS_PAIR(value) && car(value) == MAKE_FIXNUM(7));
        ref[1] = second;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, ref), MAKE_FIXNUM(8));
    }
    PASS();
}

TEST(moved_identity_keys_rehash_directly_and_inside_equal_keys)
{
    GC_GUARD;
    unsigned table = 0, key = 0;
    gc_protect(&table);
    gc_protect(&key);
    const unsigned makers[] = {PMAKEEQHASHTABLE, PMAKEEQVHASHTABLE,
                               PMAKEEQUALHASHTABLE};
    for (unsigned i = 0; i < sizeof(makers) / sizeof(*makers); i++) {
        table = apply_primitive_argv(makers[i], 0, NULL);
        key = apply_primitive_argv(PMAKEEQHASHTABLE, 0, NULL);
        if (makers[i] == PMAKEEQUALHASHTABLE)
            key = alloc_cons(key, 0);
        unsigned args[] = {table, MAKE_FIXNUM(1), MAKE_FIXNUM(2),
                           key, MAKE_FIXNUM(3)};
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 5, args), CELL_UNSPECIFIC);
        minor_gc(0);
        unsigned ref[] = {table, key};
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, ref), MAKE_FIXNUM(3));
        gc(0);
        ref[0] = table;
        ref[1] = key;
        ASSERT_EQ(apply_primitive_argv(PHASHTABLEREF, 2, ref), MAKE_FIXNUM(3));
    }
    PASS();
}

TEST(hash_table_enumeration_survives_gc_rehash)
{
    enum { ENTRY_COUNT = 32 };
    GC_GUARD;
    unsigned table = apply_primitive_argv(PMAKEEQUALHASHTABLE, 0, NULL);
    ASSERT(IS_HASHTABLE(table));
    gc_protect(&table);

    for (unsigned i = 0; i < ENTRY_COUNT; i++) {
        unsigned key = alloc_cons(MAKE_FIXNUM((int)i),
                                  MAKE_FIXNUM((int)(i + 100)));
        unsigned args[3] = {table, key, MAKE_FIXNUM((int)i)};
        ASSERT_EQ(apply_primitive_argv(PHASHTABLESET, 3, args), CELL_UNSPECIFIC);
    }

    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }

    unsigned args[1] = {table};
    unsigned alist = apply_primitive_argv(PHASHTABLEALIST, 1, args);
    ASSERT(IS_PAIR(alist));
    bool seen[ENTRY_COUNT] = {false};
    unsigned count = 0;
    for (unsigned it = alist; IS_PAIR(it); it = cdr(it)) {
        unsigned entry = car(it);
        ASSERT(IS_PAIR(entry));
        ASSERT(IS_FIXNUM(cdr(entry)));
        int64_t value = FIXNUM_VALUE(cdr(entry));
        ASSERT(value >= 0 && value < ENTRY_COUNT);
        ASSERT(!seen[value]);
        seen[value] = true;
        count++;
    }
    ASSERT_EQ(count, ENTRY_COUNT);
    for (unsigned i = 0; i < ENTRY_COUNT; i++)
        ASSERT(seen[i]);
    PASS();
}

TEST(error_rejects_malformed_string_message)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_STRING;
    CELL_PTR(bad) = (void *)(uintptr_t)1;
    unsigned args[1] = {bad};

    ASSERT_EQ(apply_primitive_argv(PERROR, 1, args), TOK_ERROR);
    CELL_PTR(bad) = NULL;
    PASS();
}

TEST(string_port_rejects_malformed_source_string)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_STRING;
    CELL_PTR(bad) = (void *)(uintptr_t)1;

    string_port *sp = checked_calloc_array(1, sizeof(string_port));
    ASSERT(sp != NULL);
    sp->data = (char *)(uintptr_t)1;
    sp->len = 1;
    sp->cap = 2;
    sp->source_string = bad;
    sp->source_end = 1;
    string_port_register(sp);

    unsigned port = alloc();
    CELL_TYPE(port) = BT_STRINPORT;
    CELL_PTR(port) = sp;
    unsigned args[1] = {port};
    ASSERT_EQ(apply_primitive_argv(PPORTOPENP, 1, args), ctx.atom_false);

    CELL_PTR(port) = NULL;
    string_port_unregister(sp);
    free(sp);
    CELL_PTR(bad) = NULL;
    PASS();
}

TEST(malformed_rational_payload_is_not_numeric)
{
    unsigned bad_num = alloc();
    CELL_TYPE(bad_num) = BT_RATIONAL;
    CELL_CAR(bad_num) = ctx.atom_true;
    CELL_CDR(bad_num) = store(1);

    unsigned bad_den = alloc();
    CELL_TYPE(bad_den) = BT_RATIONAL;
    CELL_CAR(bad_den) = store(1);
    CELL_CDR(bad_den) = store(0);

    ASSERT(!is_numeric(bad_num));
    ASSERT(!is_exact(bad_num));
    ASSERT(!is_numeric(bad_den));
    ASSERT(!is_exact(bad_den));
    ASSERT_EQ(to_double(bad_num), 0.0);
    ASSERT_EQ(to_double(bad_den), 0.0);

    unsigned args[1] = {bad_num};
    ASSERT_EQ(apply_primitive_argv(PNUMP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PRATIONALP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PNUMERATOR, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PABS, 1, args), TOK_ERROR);

    args[0] = bad_den;
    ASSERT_EQ(apply_primitive_argv(PNUMP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PRATIONALP, 1, args), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PDENOMINATOR, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PSQRT, 1, args), TOK_ERROR);
    PASS();
}

TEST(malformed_complex_payload_is_not_numeric)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_COMPLEX;
    CELL_CAR(bad) = ctx.atom_true;
    CELL_CDR(bad) = store(0);

    unsigned nested = alloc();
    CELL_TYPE(nested) = BT_COMPLEX;
    CELL_CAR(nested) = store(1);
    CELL_CDR(nested) = bad;

    ASSERT(!is_numeric(bad));
    ASSERT(!is_exact(bad));
    ASSERT(!is_numeric(nested));
    ASSERT(!is_exact(nested));
    ASSERT_EQ(to_double(bad), 0.0);
    ASSERT_EQ(to_double(nested), 0.0);

    unsigned args[1] = {bad};
    ASSERT_EQ(apply_primitive_argv(PREALPART, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PMAGNITUDE, 1, args), TOK_ERROR);

    args[0] = nested;
    ASSERT_EQ(apply_primitive_argv(PIMAGPART, 1, args), TOK_ERROR);
    ASSERT_EQ(apply_primitive_argv(PEXACT2INEXACT, 1, args), TOK_ERROR);
    PASS();
}

TEST(store_bignum_test)
{
    bignum *bn = bn_from_string("12345678901234567890", 10);
    unsigned x = store_bignum(bn);
    ASSERT(CELL_TYPE(x) == BT_BIGNUM);
    bignum *retrieved = get_bignum(x);
    ASSERT(retrieved != NULL);
    ASSERT_EQ(bn_cmp(retrieved, bn), 0);
    PASS();
}

// ============================================================================
// Context Tests - Interning
// ============================================================================

TEST(intern_same_string)
{
    int a = intern("hello");
    int b = intern("hello");
    ASSERT_EQ(a, b);
    PASS();
}

TEST(intern_different_strings)
{
    int a = intern("foo");
    int b = intern("bar");
    ASSERT(a != b);
    PASS();
}

TEST(uninterned_symbols_keep_distinct_identities)
{
    GC_GUARD;
    unsigned first = make_uninterned_symbol("fresh-identity");
    gc_protect(&first);
    unsigned ordinary = atom_from_string("fresh-identity");
    gc_protect(&ordinary);
    unsigned second = make_uninterned_symbol("fresh-identity");
    gc_protect(&second);
    ASSERT(atom_is_uninterned(first));
    ASSERT(atom_is_uninterned(second));
    ASSERT(!atom_is_uninterned(ordinary));
    ASSERT(CELL_ID(first) != CELL_ID(second));
    ASSERT(CELL_ID(first) != CELL_ID(ordinary));
    ASSERT(CELL_ID(second) != CELL_ID(ordinary));
    ASSERT_EQ(intern("fresh-identity"), CELL_ID(ordinary));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(first)], "fresh-identity");
    ASSERT(!deep_equal(first, ordinary));
    ASSERT(!deep_equal(first, second));
    gc(0);
    ASSERT(atom_is_uninterned(first));
    ASSERT_EQ(intern("fresh-identity"), CELL_ID(ordinary));
    PASS();
}

TEST(atom_from_string_creates_atom)
{
    unsigned x = atom_from_string("test-symbol");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "test-symbol");
    PASS();
}

TEST(atom_from_string_keeps_numeric_spellings_as_symbols)
{
    unsigned x = atom_from_string("42");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "42");
    PASS();
}

// ============================================================================
// Context Tests - Characters
// ============================================================================

TEST(make_char_test)
{
    unsigned x = make_char('A');
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 'A');
    PASS();
}

TEST(make_char_special)
{
    unsigned x = make_char('\n');
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\n');
    PASS();
}

// ============================================================================
// Context Tests - Vectors
// ============================================================================

TEST(make_vector_empty)
{
    unsigned v = make_vector(0, 0);
    ASSERT(CELL_TYPE(v) == BT_VECTOR);
    ASSERT_EQ(vector_len(v), 0);
    PASS();
}

TEST(make_vector_with_fill)
{
    unsigned fill = store(42);
    unsigned v = make_vector(5, fill);
    ASSERT(CELL_TYPE(v) == BT_VECTOR);
    ASSERT_EQ(vector_len(v), 5);
    unsigned *data = vector_data_ptr(v);
    for (int i = 0; i < 5; i++) {
        ASSERT_EQ(CELL_ID(data[i]), 42);
    }
    PASS();
}

TEST(vector_data_access)
{
    unsigned v = make_vector(3, 0);
    unsigned *data = vector_data_ptr(v);
    data[0] = store(10);
    data[1] = store(20);
    data[2] = store(30);
    ASSERT_EQ(CELL_ID(data[0]), 10);
    ASSERT_EQ(CELL_ID(data[1]), 20);
    ASSERT_EQ(CELL_ID(data[2]), 30);
    PASS();
}

TEST(vector_primitive_roots_arguments_across_gc)
{
    GC_GUARD;
    for (unsigned direct = 0; direct < 2; direct++) {
        GC_GUARD;
        unsigned first = make_string_copy("first");
        gc_protect(&first);
        unsigned second = make_string_copy("second");
        unsigned args[2] = {first, second};
        if (ctx.card_table) {
            unsigned nursery_end =
                (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
            ctx.nursery_ptr = nursery_end;
        }
        unsigned v = direct ? apply_vector_primitive(PVECTOR, 2, args)
                            : apply_primitive_argv(PVECTOR, 2, args);
        ASSERT(CELL_TYPE(v) == BT_VECTOR);
        unsigned *data = vector_data_ptr(v);
        ASSERT(data != NULL);
        ASSERT_EQ(data[0], first);
        ASSERT_STR_EQ(GET_STRING_PTR(data[0]), "first");
        ASSERT_STR_EQ(GET_STRING_PTR(data[1]), "second");
    }
    unsigned empty = make_vector_from_argv(0, NULL);
    ASSERT(IS_VECTOR(empty));
    ASSERT_EQ(vector_len(empty), 0);
    PASS();
}

TEST(list_to_vector_roots_source_during_allocation)
{
    GC_GUARD;
    unsigned second = alloc_cons(make_string_copy("second"), 0);
    gc_protect(&second);
    unsigned first = make_string_copy("first");
    unsigned args[] = {alloc_cons(first, second)};
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }

    unsigned vec = apply_vector_primitive(PLIST2VEC, 1, args);
    ASSERT(IS_VECTOR(vec));
    ASSERT_EQ(vector_len(vec), 2);
    ASSERT(IS_STRING(vector_data_ptr(vec)[0]));
    ASSERT_STR_EQ(GET_STRING_PTR(vector_data_ptr(vec)[0]), "first");
    ASSERT_EQ(vector_data_ptr(vec)[1], car(second));

    cell_set_cdr(second, second);
    args[0] = second;
    ASSERT_EQ(apply_vector_primitive(PLIST2VEC, 1, args), TOK_ERROR);
    PASS();
}

TEST(vector_append_roots_each_source_during_allocation)
{
    GC_GUARD;
    unsigned first = make_vector(1, make_string_copy("left"));
    gc_protect(&first);
    unsigned empty = make_vector(0, 0);
    gc_protect(&empty);
    unsigned leading = make_vector(0, 0);
    gc_protect(&leading);
    unsigned last = make_vector(2, make_string_copy("right"));
    unsigned args[] = {leading, first, empty, last, empty};
    gc_unprotect(1); // Leading input can be collected during concatenation.
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }

    unsigned joined = apply_vector_primitive(PVECAPPEND, 5, args);
    ASSERT(IS_VECTOR(joined));
    ASSERT_EQ(vector_len(joined), 3);
    unsigned *data = vector_data_ptr(joined);
    ASSERT_EQ(data[0], vector_data_ptr(first)[0]);
    ASSERT_EQ(data[1], vector_data_ptr(args[3])[0]);
    ASSERT_EQ(data[2], data[1]);
    ASSERT_STR_EQ(GET_STRING_PTR(data[0]), "left");
    ASSERT_STR_EQ(GET_STRING_PTR(data[1]), "right");
    PASS();
}

TEST(vector_fill_preserves_young_value_in_an_old_vector)
{
    GC_GUARD;
    unsigned vec = make_vector(6, 0);
    gc_protect(&vec);
    minor_gc(0);
    ASSERT(is_in_old_gen(vec));

    unsigned young = make_string_copy("young fill");
    ASSERT(is_in_nursery(young));
    unsigned args[] = {vec, young, MAKE_FIXNUM(1), MAKE_FIXNUM(5)};
    ASSERT_EQ(apply_vector_primitive(PVECFILL, 4, args), 0);
    minor_gc(0);

    unsigned *data = vector_data_ptr(vec);
    ASSERT_EQ(data[0], 0);
    ASSERT_EQ(data[5], 0);
    ASSERT(IS_STRING(data[1]));
    ASSERT(is_in_old_gen(data[1]));
    ASSERT_STR_EQ(GET_STRING_PTR(data[1]), "young fill");
    for (unsigned i = 2; i < 5; i++)
        ASSERT_EQ(data[i], data[1]);
    PASS();
}

TEST(vector_copy_preserves_young_values_in_an_old_vector)
{
    GC_GUARD;
    unsigned dest = make_vector(5, 0);
    gc_protect(&dest);
    minor_gc(0);
    ASSERT(is_in_old_gen(dest));

    unsigned source = make_vector(4, 0);
    gc_protect(&source);
    unsigned left = make_string_copy("left");
    vector_set_elem(source, 2, left);
    unsigned right = make_string_copy("right");
    vector_set_elem(source, 3, right);
    ASSERT(is_in_nursery(right));
    unsigned args[] = {dest, MAKE_FIXNUM(1), source, MAKE_FIXNUM(1),
                       MAKE_FIXNUM(4)};
    ASSERT_EQ(apply_primitive_argv(PVECCOPYRANGE, 5, args), CELL_UNSPECIFIC);
    source = 0;
    minor_gc(0);

    unsigned *data = vector_data_ptr(dest);
    ASSERT_EQ(data[0], 0);
    ASSERT_EQ(data[1], 0);
    ASSERT_EQ(data[4], 0);
    ASSERT(IS_STRING(data[2]) && IS_STRING(data[3]));
    ASSERT_STR_EQ(GET_STRING_PTR(data[2]), "left");
    ASSERT_STR_EQ(GET_STRING_PTR(data[3]), "right");
    PASS();
}

TEST(vector_copy_between_old_cards_tracks_new_nursery_references)
{
    GC_GUARD;
    unsigned dest = make_vector(1, 0);
    gc_protect(&dest);
    minor_gc(0);
    unsigned padding = 0;
    gc_protect(&padding);
    for (unsigned i = 0; i < CARD_SIZE; i++)
        padding = alloc_cons(0, padding);
    minor_gc(0);
    unsigned source = make_vector(1, store(42));
    gc_protect(&source);
    minor_gc(0);

    ASSERT(is_in_old_gen(dest) && is_in_old_gen(source));
    ASSERT(dest / CARD_SIZE != source / CARD_SIZE);
    ASSERT(!CARD_IS_DIRTY(ctx.card_table, source / CARD_SIZE));
    unsigned args[] = {dest, MAKE_FIXNUM(0), source, MAKE_FIXNUM(0),
                       MAKE_FIXNUM(1)};
    ASSERT_EQ(apply_primitive_argv(PVECCOPYRANGE, 5, args), CELL_UNSPECIFIC);
    ASSERT_EQ(vector_data_ptr(dest)[0], store(42));
    ASSERT(!CARD_IS_DIRTY(ctx.card_table, dest / CARD_SIZE));

    unsigned young = make_string_copy("young source element");
    vector_set_elem(source, 0, young);
    ASSERT(CARD_IS_DIRTY(ctx.card_table, source / CARD_SIZE));
    ASSERT_EQ(apply_primitive_argv(PVECCOPYRANGE, 5, args), CELL_UNSPECIFIC);
    ASSERT(CARD_IS_DIRTY(ctx.card_table, dest / CARD_SIZE));
    vector_set_elem(source, 0, 0);
    minor_gc(0);
    unsigned copied = vector_data_ptr(dest)[0];
    ASSERT(IS_STRING(copied) && is_in_old_gen(copied));
    ASSERT_STR_EQ(GET_STRING_PTR(copied), "young source element");
    PASS();
}

TEST(vector_copy_into_a_dirty_card_keeps_new_nursery_references)
{
    GC_GUARD;
    unsigned dest = make_vector(3, 0);
    gc_protect(&dest);
    minor_gc(0);
    ASSERT(is_in_old_gen(dest));
    unsigned marker = make_string_copy("dirty card");
    vector_set_elem(dest, 0, marker);
    ASSERT(CARD_IS_DIRTY(ctx.card_table, dest / CARD_SIZE));

    unsigned source = make_vector(1, 0);
    gc_protect(&source);
    unsigned copied = make_string_copy("new reference");
    vector_set_elem(source, 0, copied);
    unsigned args[] = {dest, MAKE_FIXNUM(1), source, MAKE_FIXNUM(0),
                       MAKE_FIXNUM(1)};
    ASSERT_EQ(apply_primitive_argv(PVECCOPYRANGE, 5, args), CELL_UNSPECIFIC);
    vector_set_elem(dest, 0, 0);
    source = 0;
    minor_gc(0);

    unsigned result = vector_data_ptr(dest)[1];
    ASSERT(IS_STRING(result) && is_in_old_gen(result));
    ASSERT_STR_EQ(GET_STRING_PTR(result), "new reference");
    PASS();
}

TEST(vector_self_copy_keeps_the_remembered_nursery_reference)
{
    GC_GUARD;
    unsigned vec = make_vector(4, 0);
    gc_protect(&vec);
    minor_gc(0);
    ASSERT(is_in_old_gen(vec));

    unsigned value = make_string_copy("moved reference");
    ASSERT(is_in_nursery(value));
    vector_set_elem(vec, 0, value);
    unsigned args[] = {vec, MAKE_FIXNUM(1), vec, MAKE_FIXNUM(0),
                       MAKE_FIXNUM(3)};
    ASSERT_EQ(apply_primitive_argv(PVECCOPYRANGE, 5, args), CELL_UNSPECIFIC);
    vector_set_elem(vec, 0, 0);
    minor_gc(0);

    const unsigned *data = vector_data_ptr(vec);
    ASSERT_EQ(data[0], 0);
    ASSERT(IS_STRING(data[1]));
    ASSERT(is_in_old_gen(data[1]));
    ASSERT_STR_EQ(GET_STRING_PTR(data[1]), "moved reference");
    ASSERT_EQ(data[2], 0);
    ASSERT_EQ(data[3], 0);
    PASS();
}

TEST(vector_slice_keeps_source_live_and_has_independent_storage)
{
    GC_GUARD;
    unsigned source = make_vector(4, 0);
    gc_protect(&source);
    unsigned item = make_string_copy("copied");
    vector_set_elem(source, 2, item);
    unsigned args[] = {source, MAKE_FIXNUM(1), MAKE_FIXNUM(3)};
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    unsigned copy = apply_vector_primitive(PVECSLICE, 3, args);
    ASSERT(IS_VECTOR(copy));
    ASSERT_EQ(vector_len(copy), 2);
    ASSERT_EQ(vector_data_ptr(copy)[0], 0);
    ASSERT_EQ(vector_data_ptr(copy)[1], vector_data_ptr(source)[2]);
    vector_set_elem(source, 2, 0);
    ASSERT_STR_EQ(GET_STRING_PTR(vector_data_ptr(copy)[1]), "copied");
    PASS();
}

TEST(writer_handles_direct_fixnum)
{
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(MAKE_FIXNUM(-42), mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "-42");
    free(buf);
    PASS();
}

TEST(writer_handles_out_of_range_value)
{
    unsigned bad = 2u * SEMISPACE_SIZE;
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(bad, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "[invalid-value]");
    ASSERT_STR_EQ(type_name(bad), "invalid-value");
    free(buf);
    PASS();
}

TEST(writer_handles_vector_containing_direct_fixnum)
{
    unsigned v = make_vector(2, MAKE_FIXNUM(7));
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(v, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "#(7 7)");
    free(buf);
    PASS();
}

TEST(writer_handles_vm_continuation)
{
    unsigned cont = alloc();
    CELL_TYPE(cont) = BT_VMCONT;
    CELL_PTR(cont) = NULL;

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(cont, mem);
    fclose(mem);
    // MIT's form, numbered by object hash: #[continuation N]
    ASSERT(strncmp(buf, "#[continuation ", 15) == 0);
    ASSERT(buf[len - 1] == ']');
    free(buf);
    PASS();
}

TEST(writer_handles_malformed_multiple_values)
{
    unsigned values = alloc_cons(store(1), 0);
    cell_set_cdr(values, values);
    unsigned multi = alloc();
    CELL_TYPE(multi) = BT_MULTIVAL;
    CELL_CAR(multi) = values;

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(multi, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "[invalid-values]");
    free(buf);
    PASS();
}

TEST(writer_handles_cyclic_numeric_payload)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_RATIONAL;
    CELL_CAR(bad) = bad;
    CELL_CDR(bad) = store(1);

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(bad, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "[invalid-number]");
    free(buf);
    PASS();
}

TEST(writer_handles_bytecode_closure_marker)
{
    unsigned marker = alloc();
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = NULL;

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(marker, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "[bytecode-closure]");
    ASSERT_STR_EQ(type_name(marker), "bytecode-closure");
    free(buf);
    PASS();
}

TEST(writer_escapes_control_strings_with_scalar_escape)
{
    char bytes[] = {'a', 1, 0x7f, 'b', '\0'};
    unsigned s = make_string_copy(bytes);
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(s, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "\"a\\x1;\\x7f;b\""); // as MIT writes them
    free(buf);
    PASS();
}

TEST(writer_writes_unicode_character_literal)
{
    unsigned ch = make_char(0x1D11E);
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(ch, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "#\\\xF0\x9D\x84\x9E"); // written as itself, as in MIT
    free(buf);
    PASS();
}

TEST(writer_displays_unicode_character_as_utf8)
{
    unsigned ch = make_char(0x03BB);
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    display_obj_port(ch, mem);
    fclose(mem);
    ASSERT_EQ((unsigned char)buf[0], 0xCE);
    ASSERT_EQ((unsigned char)buf[1], 0xBB);
    ASSERT_EQ(buf[2], 0);
    free(buf);
    PASS();
}

TEST(writer_escapes_non_roundtripping_symbols)
{
    unsigned sym = atom_from_string("Hello World");
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(sym, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "|Hello World|");
    free(buf);

    sym = alloc();
    CELL_TYPE(sym) = BT_ATOM;
    CELL_ID(sym) = intern("123");
    buf = NULL;
    len = 0;
    mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);
    write_obj_port(sym, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "|123|");
    free(buf);
    PASS();
}

TEST(writer_escapes_symbol_bar_and_backslash)
{
    unsigned sym = atom_from_string("a|b\\c");
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    write_obj_port(sym, mem);
    fclose(mem);
    ASSERT_STR_EQ(buf, "|a\\|b\\\\c|");
    free(buf);
    PASS();
}

TEST(write_simple_rejects_cycles)
{
    unsigned cell = alloc_cons(store(1), 0);
    cell_set_cdr(cell, cell);

    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    ASSERT(mem != NULL);

    ASSERT(!write_simple_obj_port_checked(cell, mem));
    fclose(mem);
    free(buf);
    PASS();
}

TEST(write_simple_rejects_cycle_after_tracking_table_exhaustion)
{
    unsigned head = 0;
    unsigned tail = 0;
    for (unsigned i = 0; i < 8300; i++)
        list_append(&head, &tail, MAKE_FIXNUM((int)i));
    cell_set_cdr(tail, tail);

    FILE *mem = tmpfile();
    ASSERT(mem != NULL);
    ASSERT(!write_simple_obj_port_checked(head, mem));
    fclose(mem);
    PASS();
}

TEST(write_shared_handles_cycle_after_tracking_table_exhaustion)
{
    unsigned head = 0;
    unsigned tail = 0;
    for (unsigned i = 0; i < 8300; i++)
        list_append(&head, &tail, MAKE_FIXNUM((int)i));
    cell_set_cdr(tail, tail);

    FILE *mem = tmpfile();
    ASSERT(mem != NULL);
    write_shared_obj_port(head, mem);
    fclose(mem);
    PASS();
}

TEST(string_port_write_failures_return_false)
{
    string_port *sp = strport_new();
    ASSERT(sp != NULL);

    sp->cap = SIZE_MAX / 2 + 1;
    sp->len = sp->cap - 1;
    ASSERT(!strport_putc(sp, 'x'));

    sp->len = SIZE_MAX - 2;
    ASSERT(!strport_puts(sp, "xx"));

    sp->len = 0;
    sp->cap = INITIAL_STRING_CAP;
    sp->data[0] = '\0';
    strport_free(sp);
    PASS();
}

TEST(make_string_owned_rejects_null)
{
    ASSERT(make_string_owned(NULL) == TOK_ERROR);
    PASS();
}

// ============================================================================
// Context Tests - List Utilities
// ============================================================================

TEST(list_length_empty)
{
    ASSERT_EQ(list_length(0), 0);
    PASS();
}

TEST(list_length_non_pair_is_zero)
{
    ASSERT_EQ(list_length(MAKE_FIXNUM(42)), 0);
    PASS();
}

TEST(proper_list_silent_rejects_circular_list)
{
    unsigned cycle = alloc_cons(MAKE_FIXNUM(1), 0);
    cell_set_cdr(cycle, cycle);
    ASSERT(!proper_list_silent(cycle));
    PASS();
}

TEST(pair_chain_validation_preserves_lengths_and_finds_offset_cycles)
{
    GC_GUARD;
    unsigned tail = alloc_cons(0, 0);
    gc_protect(&tail);
    unsigned list = tail;
    gc_protect(&list);
    unsigned length;
    // Stop before, at and after checkpoints as well as cycling through them.
    for (unsigned i = 1; i < 129; i++) {
        ASSERT(list_length_checked(list, &length, "test"));
        ASSERT_EQ(length, i);
        list = alloc_cons(0, list);
    }
    ASSERT(list_length_checked(list, &length, "test"));
    ASSERT_EQ(length, 129);
    ASSERT(proper_list_silent(list));

    cell_set_cdr(tail, MAKE_FIXNUM(7));
    ASSERT(!proper_list_silent(list));
    ASSERT(!pair_chain_is_circular(list));
    // Try every cycle entry, including both sides of each checkpoint and
    // the last pair pointing to itself.
    unsigned entry = list;
    for (unsigned i = 0; i < length; i++) {
        cell_set_cdr(tail, entry);
        ASSERT(pair_chain_is_circular(list));
        entry = cdr(entry);
    }
    ASSERT(!list_length_checked(list, &length, "test"));
    PASS();
}

TEST(last_pair_returns_the_actual_final_pair)
{
    GC_GUARD;
    unsigned last = alloc_cons(MAKE_FIXNUM(3), 0);
    gc_protect(&last);
    unsigned list = alloc_cons(MAKE_FIXNUM(2), last);
    gc_protect(&list);
    list = alloc_cons(MAKE_FIXNUM(1), list);
    ASSERT_EQ(last_pair(list), last);
    ASSERT_EQ(last_pair(last), last);
    cell_set_cdr(last, MAKE_FIXNUM(4));
    ASSERT_EQ(last_pair(list), last);
    ASSERT_EQ(last_pair(MAKE_FIXNUM(4)), TOK_ERROR);
    PASS();
}

TEST(last_pair_rejects_circular_list)
{
    unsigned cycle = alloc_cons(MAKE_FIXNUM(1), 0);
    cell_set_cdr(cycle, cycle);
    unsigned args[1] = {cycle};
    ASSERT_EQ(apply_primitive_argv(PLASTPAIR, 1, args), TOK_ERROR);
    PASS();
}

TEST(metadata_list_helpers_reject_circular_lists)
{
    unsigned x = atom_from_string("metadata-cycle");
    unsigned cycle = alloc_cons(x, 0);
    cell_set_cdr(cycle, cycle);

    ASSERT(!binding_list_binds_id(cycle, CELL_ID(x)));
    ASSERT(!lambda_params_bind_id(cycle, CELL_ID(x)));
    ASSERT(!atom_list_contains_id(cycle, CELL_ID(x)));
    ASSERT(!assoc_list_has_atom_key_id(cycle, CELL_ID(x)));
    PASS();
}

TEST(list_length_three)
{
    unsigned lst =
        alloc_cons(store(1), alloc_cons(store(2), alloc_cons(store(3), 0)));
    ASSERT_EQ(list_length(lst), 3);
    PASS();
}

TEST(list_append_builds_list)
{
    unsigned head = 0, tail = 0;
    list_append(&head, &tail, store(1));
    list_append(&head, &tail, store(2));
    list_append(&head, &tail, store(3));
    ASSERT_EQ(list_length(head), 3);
    ASSERT_EQ(CELL_ID(car(head)), 1);
    ASSERT_EQ(CELL_ID(cadr(head)), 2);
    ASSERT_EQ(CELL_ID(caddr(head)), 3);
    PASS();
}

TEST(list_append_copy_preserves_old_to_young_link)
{
    GC_GUARD;
    unsigned head = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&head);
    minor_gc(0);
    ASSERT(is_in_old_gen(head));

    unsigned tail = head;
    unsigned items[] = {MAKE_FIXNUM(2), MAKE_FIXNUM(3)};
    unsigned prefix = make_list_from_argv(2, items);
    ASSERT(list_append_copy(&head, &tail, prefix, "append"));
    ASSERT(cdr(head) != prefix);
    ASSERT(tail != cdr(prefix));
    ASSERT(is_in_nursery(cdr(head)));
    ASSERT_EQ(tail, cdr(cdr(head)));

    minor_gc(0);
    unsigned copy = cdr(head);
    ASSERT(is_in_old_gen(copy));
    ASSERT_EQ(car(copy), items[0]);
    ASSERT_EQ(car(cdr(copy)), items[1]);
    ASSERT_EQ(cdr(cdr(copy)), 0);
    PASS();
}

TEST(numeric_comparison_roots_middle_argument_across_gc)
{
    GC_GUARD;
    unsigned args[3] = {0, 0, 0};
    for (unsigned i = 0; i < 3; i++)
        gc_protect(&args[i]);
    args[0] = normalize_rational(1, 2);
    args[1] = store_inexact(0.5);
    args[2] = normalize_rational(1, 2);
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    ASSERT(numeric_compare(3, args, CMP_EQ) == ctx.atom_true);
    PASS();
}

TEST(large_binding_lists_preserve_validation_order)
{
    GC_GUARD;
    unsigned bindings = 0, binding = 0, symbol = 0;
    gc_protect(&bindings);
    gc_protect(&binding);
    gc_protect(&symbol);
    for (int i = 39; i >= 0; i--) {
        char name[32];
        snprintf(name, sizeof(name), "binding-validation-%d", i);
        int id = intern(name);
        symbol = alloc();
        CELL_TYPE(symbol) = BT_ATOM;
        CELL_ID(symbol) = id;
        binding = alloc_cons(MAKE_FIXNUM(i), 0);
        binding = alloc_cons(symbol, binding);
        bindings = alloc_cons(binding, bindings);
    }
    ASSERT(binding_list_valid(bindings, "let"));
    unsigned last = bindings;
    for (unsigned i = 0; i < 39; i++)
        last = cdr(last);
    unsigned first_binding = car(bindings), last_binding = car(last);
    cell_set_car(last_binding, car(first_binding));
    ASSERT(!binding_list_valid(bindings, "let"));
    ASSERT_STR_EQ(ctx.last_error, "let: duplicate binding");
    ASSERT(binding_list_valid(bindings, "let*"));

    // A duplicate at the first binding precedes a malformed later binding.
    cell_set_cdr(last_binding, MAKE_FIXNUM(7));
    ASSERT(!binding_list_valid(bindings, "let"));
    ASSERT_STR_EQ(ctx.last_error, "let: duplicate binding");
    // But a malformed first binding takes precedence over that duplicate.
    cell_set_cdr(first_binding, MAKE_FIXNUM(7));
    ASSERT(!binding_list_valid(bindings, "let"));
    ASSERT_STR_EQ(ctx.last_error, "let: invalid binding syntax");
    PASS();
}

TEST(numeric_comparison_streams_the_slow_suffix_after_an_integer_prefix)
{
    GC_GUARD;
    unsigned args[] = {MAKE_FIXNUM(-1), MAKE_FIXNUM(0), 0, 0, 0};
    for (unsigned i = 0; i < sizeof(args) / sizeof(*args); i++)
        gc_protect(&args[i]);
    args[2] = store_inexact(0.5);
    unsigned num = store_bignum(bn_from_string("1000000000000000000000000000001", 10));
    gc_protect(&num);
    unsigned den = store_bignum(bn_from_string("1000000000000000000000000000002", 10));
    gc_protect(&den);
    args[3] = normalize_rational_cells(num, den);
    num = store_bignum(bn_from_string("1000000000000000000000000000002", 10));
    den = store_bignum(bn_from_string("1000000000000000000000000000003", 10));
    args[4] = normalize_rational_cells(num, den);
    gc_unprotect(2);
    gc_unprotect(sizeof(args) / sizeof(*args));
    ASSERT(ctx.card_table != NULL);
    unsigned collections = ctx.minor_gc_count;
    ctx.nursery_ptr =
        (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
    ASSERT_EQ(numeric_compare(5, args, CMP_LT), ctx.atom_true);
    ASSERT_EQ(ctx.minor_gc_count, collections);
    ASSERT(IS_INEXACT(args[2]));
    ASSERT(IS_RATIONAL(args[3]));
    ASSERT(IS_RATIONAL(args[4]));
    PASS();
}

TEST(exact_rational_comparison_keeps_small_cross_products_off_the_heap)
{
    GC_GUARD;
    unsigned args[2] = {0, 0};
    gc_protect(&args[0]);
    gc_protect(&args[1]);
    args[0] = normalize_rational(2, 3);
    args[1] = normalize_rational(3, 4);
    unsigned nursery = ctx.nursery_ptr;
    ASSERT_EQ(numeric_compare(2, args, CMP_LT), ctx.atom_true);
    ASSERT_EQ(numeric_compare(2, args, CMP_EQ), ctx.atom_false);
    ASSERT_EQ(ctx.nursery_ptr, nursery);

    args[0] = normalize_rational(INT64_MAX, 7);
    args[1] = normalize_rational(INT64_MAX - 1, 9);
    nursery = ctx.nursery_ptr;
    ASSERT_EQ(numeric_compare(2, args, CMP_GT), ctx.atom_true);
#if defined(__SIZEOF_INT128__)
    ASSERT_EQ(ctx.nursery_ptr, nursery);
#endif
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned fraction = code_add_const(code, normalize_rational(4, 3));
    unsigned one = code_add_const(code, store(1));
    const unsigned words[] = {
        OP_CONST, one, OP_CONST, fraction, OP_LT, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    unsigned env = empty_environment();
    vm_state vm;
    vm_init(&vm);
    nursery = ctx.nursery_ptr;
    ASSERT_EQ(vm_run(&vm, code, env), ctx.atom_true);
    ASSERT_EQ(ctx.nursery_ptr, nursery);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(large_rational_pairs_stream_cross_products)
{
    GC_GUARD;
    const char *numerators[] = {
        "340282366920938463463374607431768211455",
        "340282366920938463463374607431768211454",
        "-340282366920938463463374607431768211455",
        "99999999999999999999999999999999999999999999999999999999999999999999",
        "1",
        "340282366920938463463374607431768211453"
    };
    const char *denominators[] = {
        "340282366920938463463374607431768211457",
        "340282366920938463463374607431768211455",
        "340282366920938463463374607431768211457",
        "100000000000000000000000000000000000001",
        "99999999999999999999999999999999999999999999999999999999999999999999",
        "340282366920938463463374607431768211457"
    };
    unsigned values[6] = {0};
    for (unsigned i = 0; i < 6; i++)
        gc_protect(&values[i]);
    unsigned n = 0, d = 0, left = 0, right = 0;
    gc_protect(&n);
    gc_protect(&d);
    gc_protect(&left);
    gc_protect(&right);
    for (unsigned i = 0; i < 6; i++) {
        n = store_bignum(bn_from_string(numerators[i], 10));
        d = store_bignum(bn_from_string(denominators[i], 10));
        values[i] = normalize_rational_cells(n, d);
        ASSERT(IS_RATIONAL(values[i]));
    }
    for (unsigned i = 0; i < 6; i++) {
        for (unsigned j = 0; j < 6; j++) {
            left = multiply_cells(CELL_CAR(values[i]), CELL_CDR(values[j]));
            right = multiply_cells(CELL_CAR(values[j]), CELL_CDR(values[i]));
            int cmp;
            ASSERT(compare_exact_integers(left, right, &cmp));
            for (unsigned op = CMP_EQ; op <= CMP_GE; op++) {
                unsigned args[] = {values[i], values[j]};
                unsigned nursery = ctx.nursery_ptr;
                unsigned minor = ctx.minor_gc_count, major = ctx.major_gc_count;
                bool expected = APPLY_CMP_OP((cmp_op)op, cmp, 0);
                ASSERT_EQ(numeric_compare(2, args, (cmp_op)op),
                          expected ? ctx.atom_true : ctx.atom_false);
                ASSERT_EQ(ctx.nursery_ptr, nursery);
                ASSERT_EQ(ctx.minor_gc_count, minor);
                ASSERT_EQ(ctx.major_gc_count, major);
            }
        }
    }
    PASS();
}

TEST(rational_common_denominator_handles_noncanonical_signs)
{
    GC_GUARD;
    unsigned values[4] = {0};
    for (unsigned i = 0; i < 4; i++)
        gc_protect(&values[i]);
    const int nums[] = {2, -3, -2, 3};
    const int dens[] = {5, -5, 5, -5};
    for (unsigned i = 0; i < 4; i++) {
        values[i] = alloc();
        CELL_TYPE(values[i]) = BT_RATIONAL;
        CELL_CAR(values[i]) = MAKE_FIXNUM(nums[i]);
        CELL_CDR(values[i]) = MAKE_FIXNUM(dens[i]);
    }
    const int ranks[] = {2, 3, 1, 0};
    for (unsigned i = 0; i < 4; i++) {
        for (unsigned j = 0; j < 4; j++) {
            unsigned args[] = {values[i], values[j]};
            unsigned nursery = ctx.nursery_ptr;
            ASSERT_EQ(numeric_compare(2, args, CMP_LT),
                      ranks[i] < ranks[j] ? ctx.atom_true : ctx.atom_false);
            ASSERT_EQ(numeric_compare(2, args, CMP_EQ),
                      ranks[i] == ranks[j] ? ctx.atom_true : ctx.atom_false);
            ASSERT_EQ(ctx.nursery_ptr, nursery);
        }
    }
    PASS();
}

TEST(mixed_numeric_comparisons_are_exact_and_allocation_free)
{
    GC_GUARD;
    unsigned exacts[5] = {MAKE_FIXNUM(0), MAKE_FIXNUM(-1), 0, 0, 0};
    for (unsigned i = 0; i < 5; i++)
        gc_protect(&exacts[i]);
    exacts[2] = store_bignum(bn_from_string("9007199254740993", 10));
    exacts[3] = normalize_rational(INT64_MAX, 7);
    unsigned num = store_bignum(bn_from_string("-1000000000000000000000000000001", 10));
    gc_protect(&num);
    unsigned den = store_bignum(bn_from_string("3000000000000000000000000000000", 10));
    gc_protect(&den);
    exacts[4] = normalize_rational_cells(num, den);
    unsigned inexact = 0, converted = 0;
    gc_protect(&inexact);
    gc_protect(&converted);
    const double values[] = {0.0, -0.0, 0.1, -0.5, 1.0, 9007199254740992.0,
                             DBL_MIN, DBL_TRUE_MIN, DBL_MAX, -DBL_MAX};
    for (unsigned i = 0; i < 5; i++) {
        for (unsigned j = 0; j < sizeof(values) / sizeof(*values); j++) {
            inexact = store_inexact(values[j]);
            converted = prim_inexact_to_exact(inexact);
            ASSERT(converted != TOK_ERROR);
            for (unsigned op = CMP_EQ; op <= CMP_GE; op++) {
                for (unsigned reversed = 0; reversed < 2; reversed++) {
                    unsigned reference[] = {reversed ? converted : exacts[i],
                                            reversed ? exacts[i] : converted};
                    unsigned expected = numeric_compare(2, reference, (cmp_op)op);
                    ASSERT(expected != TOK_ERROR);
                    unsigned args[] = {reversed ? inexact : exacts[i],
                                       reversed ? exacts[i] : inexact};
                    unsigned nursery = ctx.nursery_ptr;
                    unsigned minor = ctx.minor_gc_count, major = ctx.major_gc_count;
                    ASSERT_EQ(numeric_compare(2, args, (cmp_op)op), expected);
                    ASSERT_EQ(ctx.nursery_ptr, nursery);
                    ASSERT_EQ(ctx.minor_gc_count, minor);
                    ASSERT_EQ(ctx.major_gc_count, major);
                }
            }
        }
    }
    unsigned exact_args[] = {exacts[3], exacts[2]};
    unsigned exact_nursery = ctx.nursery_ptr;
    ASSERT_EQ(numeric_compare(2, exact_args, CMP_GT), ctx.atom_true);
    ASSERT_EQ(ctx.nursery_ptr, exact_nursery);
    exact_args[0] = exacts[2];
    exact_args[1] = exacts[3];
    ASSERT_EQ(numeric_compare(2, exact_args, CMP_LT), ctx.atom_true);
    ASSERT_EQ(ctx.nursery_ptr, exact_nursery);
    num = store_bignum(bn_from_string(
        "1000000000000000000000000000000000000000000000000000000000001", 10));
    den = store_bignum(bn_from_string("1000000000000000000000000000000", 10));
    unsigned wide_fraction = normalize_rational_cells(num, den);
    gc_protect(&wide_fraction);
    unsigned wide_integer = store_bignum(bn_from_string("1000000000000000000000000000000", 10));
    gc_protect(&wide_integer);
    unsigned wide_args[] = {wide_fraction, wide_integer};
    exact_nursery = ctx.nursery_ptr;
    ASSERT_EQ(numeric_compare(2, wide_args, CMP_GT), ctx.atom_true);
    ASSERT_EQ(ctx.nursery_ptr, exact_nursery);
    inexact = store_inexact(9007199254740992.0);
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned wide = code_add_const(code, exacts[2]);
    unsigned rounded = code_add_const(code, inexact);
    const unsigned words[] = {OP_CONST, wide, OP_CONST, rounded, OP_GT, OP_HALT};
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    unsigned env = empty_environment();
    vm_state vm;
    vm_init(&vm);
    unsigned nursery = ctx.nursery_ptr;
    ASSERT_EQ(vm_run(&vm, code, env), ctx.atom_true);
    ASSERT_EQ(ctx.nursery_ptr, nursery);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(append_primitive_roots_arguments_across_gc)
{
    unsigned first = alloc_cons(store(1), alloc_cons(store(2), 0));
    unsigned second = alloc_cons(store(3), alloc_cons(store(4), 0));
    unsigned args[2] = {first, second};
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    unsigned result = apply_primitive_argv(PAPPEND, 2, args);
    ASSERT(result != TOK_ERROR);
    ASSERT(CELL_TYPE(result) == BT_CONS);
    ASSERT_EQ(CELL_ID(car(result)), 1);
    result = cdr(result);
    ASSERT_EQ(CELL_ID(car(result)), 2);
    result = cdr(result);
    ASSERT_EQ(CELL_ID(car(result)), 3);
    result = cdr(result);
    ASSERT_EQ(CELL_ID(car(result)), 4);
    ASSERT_EQ(cdr(result), 0);
    PASS();
}

// ============================================================================
// Context Tests - Deep Equality
// ============================================================================

TEST(deep_equal_numbers)
{
    ASSERT(deep_equal(store(42), store(42)));
    ASSERT(!deep_equal(store(42), store(43)));
    PASS();
}

TEST(deep_equal_fixnum_and_boxed_integer)
{
    ASSERT(deep_equal(MAKE_FIXNUM(-42), MAKE_FIXNUM(-42)));
    ASSERT(!deep_equal(MAKE_FIXNUM(-42), MAKE_FIXNUM(42)));
    ASSERT(deep_equal(MAKE_FIXNUM(42), store(42)));
    ASSERT(deep_equal(store(-7), MAKE_FIXNUM(-7)));
    ASSERT(!deep_equal(MAKE_FIXNUM(42), store(43)));
    GC_GUARD;
    unsigned first = store(12345);
    gc_protect(&first);
    unsigned second = store(12345);
    gc_protect(&second);
    ASSERT(first != second);
    ASSERT(deep_equal(first, second));
    unsigned different = store(12346);
    ASSERT(!deep_equal(first, different));
    PASS();
}

TEST(deep_equal_rejects_token_sentinels)
{
    ASSERT(!deep_equal(MAKE_FIXNUM(42), TOK_ERROR));
    ASSERT(!deep_equal(TOK_ERROR, store(42)));
    PASS();
}

TEST(primitive_eq_handles_fixnum_and_boxed_integer)
{
    unsigned argv_same[2] = {MAKE_FIXNUM(42), store(42)};
    unsigned argv_diff[2] = {MAKE_FIXNUM(42), store(43)};
    unsigned argv_nil[2] = {MAKE_FIXNUM(42), 0};
    ASSERT(apply_primitive_argv(PEQ, 2, argv_same) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PEQ, 2, argv_diff) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PEQ, 2, argv_nil) == ctx.atom_false);
    PASS();
}

TEST(primitive_arithmetic_handles_direct_fixnums)
{
    unsigned plus_args[2] = {MAKE_FIXNUM(2), MAKE_FIXNUM(3)};
    unsigned plus = apply_primitive_argv(PPLUS, 2, plus_args);
    ASSERT(CELL_TYPE(plus) == BT_NUM);
    ASSERT_EQ(CELL_ID(plus), 5);

    unsigned minus_args[2] = {MAKE_FIXNUM(7), MAKE_FIXNUM(4)};
    unsigned minus = apply_primitive_argv(PMINUS, 2, minus_args);
    ASSERT(CELL_TYPE(minus) == BT_NUM);
    ASSERT_EQ(CELL_ID(minus), 3);

    unsigned times_args[2] = {MAKE_FIXNUM(6), MAKE_FIXNUM(7)};
    unsigned times = apply_primitive_argv(PTIMES, 2, times_args);
    ASSERT(CELL_TYPE(times) == BT_NUM);
    ASSERT_EQ(CELL_ID(times), 42);

    unsigned divide_args[2] = {MAKE_FIXNUM(21), MAKE_FIXNUM(7)};
    unsigned divide = apply_primitive_argv(PDIV, 2, divide_args);
    ASSERT(CELL_TYPE(divide) == BT_NUM);
    ASSERT_EQ(CELL_ID(divide), 3);

    unsigned abs_args[1] = {MAKE_FIXNUM(-8)};
    unsigned abs_result = apply_primitive_argv(PABS, 1, abs_args);
    ASSERT(CELL_TYPE(abs_result) == BT_NUM);
    ASSERT_EQ(CELL_ID(abs_result), 8);

    unsigned modulo_args[2] = {MAKE_FIXNUM(17), MAKE_FIXNUM(5)};
    unsigned modulo = apply_primitive_argv(PMOD, 2, modulo_args);
    ASSERT(CELL_TYPE(modulo) == BT_NUM);
    ASSERT_EQ(CELL_ID(modulo), 2);

    unsigned remainder_args[2] = {MAKE_FIXNUM(17), MAKE_FIXNUM(5)};
    unsigned remainder = apply_primitive_argv(PREMAINDER, 2, remainder_args);
    ASSERT(CELL_TYPE(remainder) == BT_NUM);
    ASSERT_EQ(CELL_ID(remainder), 2);

    unsigned quotient_args[2] = {MAKE_FIXNUM(17), MAKE_FIXNUM(5)};
    unsigned quotient = apply_primitive_argv(PQUOTIENT, 2, quotient_args);
    ASSERT(CELL_TYPE(quotient) == BT_NUM);
    ASSERT_EQ(CELL_ID(quotient), 3);
    PASS();
}

TEST(primitive_arithmetic_roots_arguments_across_gc)
{
    unsigned args[2] = {store_rational(1, 2), store_rational(1, 3)};
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    unsigned result = apply_primitive_argv(PPLUS, 2, args);
    ASSERT(result != TOK_ERROR);
    ASSERT(CELL_TYPE(result) == BT_RATIONAL);
    ASSERT_EQ(CELL_ID(car(result)), 5);
    ASSERT_EQ(CELL_ID(cdr(result)), 6);
    PASS();
}

TEST(numeric_compare_roots_previous_operand_across_gc)
{
    unsigned args[3] = {store_rational(1, 2), store_rational(1, 2),
                        store_rational(1, 2)};
    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }
    ASSERT(apply_primitive_argv(PEQUAL, 3, args) == ctx.atom_true);
    PASS();
}

TEST(bytevector_primitives_reject_direct_fixnum)
{
    unsigned args[1] = {MAKE_FIXNUM(1)};
    ASSERT(apply_primitive_argv(PBYTEVECUP, 1, args) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PBYTEVECLEN, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PBYTEVECCOPY, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PBYTEVECAPPEND, 1, args) == TOK_ERROR);
    PASS();
}

TEST(bytevector_primitives_reject_malformed_payload)
{
    unsigned bytevec = alloc();
    CELL_TYPE(bytevec) = BT_BYTEVEC;
    CELL_PTR(bytevec) = NULL;

    unsigned args[1] = {bytevec};
    ASSERT(apply_primitive_argv(PBYTEVECUP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PBYTEVECLEN, 1, args) == TOK_ERROR);

    CELL_PTR(bytevec) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PBYTEVECUP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PBYTEVECLEN, 1, args) == TOK_ERROR);

    bytevec_data *bv = checked_malloc_flex(sizeof(bytevec_data), 4, 1);
    ASSERT(bv != NULL);
    bv->len = 4;
    bytevec_register(bv);
    bv->len = UINT_MAX;
    CELL_PTR(bytevec) = bv;
    ASSERT(apply_primitive_argv(PBYTEVECLEN, 1, args) == TOK_ERROR);

    CELL_PTR(bytevec) = NULL;
    bytevec_unregister(bv);
    free(bv);
    PASS();
}

TEST(string_primitives_reject_malformed_payload)
{
    unsigned string = alloc();
    CELL_TYPE(string) = BT_STRING;
    CELL_PTR(string) = NULL;

    unsigned args[1] = {string};
    ASSERT(apply_primitive_argv(PSTRINGP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PSTRLEN, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PDISPLAY, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PLOAD, 1, args) == TOK_ERROR);

    CELL_PTR(string) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PSTRINGP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PSTRLEN, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PDISPLAY, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PLOAD, 1, args) == TOK_ERROR);

    PASS();
}

TEST(vector_primitives_reject_malformed_payload)
{
    unsigned vector = alloc();
    CELL_TYPE(vector) = BT_VECTOR;
    CELL_PTR(vector) = NULL;

    unsigned args[1] = {vector};
    ASSERT(apply_primitive_argv(PVECTORP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PVECLEN, 1, args) == TOK_ERROR);

    CELL_PTR(vector) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PVECTORP, 1, args) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PVECLEN, 1, args) == TOK_ERROR);

    vector_data *vd = checked_malloc_flex(sizeof(vector_data), 4,
                                          sizeof(unsigned));
    ASSERT(vd != NULL);
    vd->len = 4;
    vector_register(vd);
    vd->len = UINT_MAX;
    CELL_PTR(vector) = vd;
    ASSERT(apply_primitive_argv(PVECLEN, 1, args) == TOK_ERROR);

    CELL_PTR(vector) = NULL;
    vector_unregister(vd);
    free(vd);
    PASS();
}

TEST(read_bytevector_drains_pushback_before_file_bytes)
{
    FILE *file = tmpfile();
    ASSERT(file != NULL);
    ASSERT(fputs("abcde", file) != EOF);
    rewind(file);

    GC_GUARD;
    unsigned port = alloc();
    CELL_TYPE(port) = BT_INPORT;
    CELL_PTR(port) = file_port_new(file, true, true, true);
    gc_protect(&port);
    ASSERT(CELL_PTR(port) != NULL);
    ASSERT_EQ(reader_port_getc(file), 'a');
    ASSERT_EQ(reader_port_getc(file), 'b');
    ASSERT_EQ(reader_port_getc(file), 'c');
    ASSERT(reader_port_ungetc(file, 'c'));
    ASSERT(reader_port_ungetc(file, 'b'));
    ASSERT(reader_port_ungetc(file, 'a'));

    unsigned args[] = {MAKE_FIXNUM(1), port};
    unsigned first = apply_primitive_argv(PREADBYTEVEC, 2, args);
    ASSERT(IS_BYTEVEC(first));
    const bytevec_data *bytes = CELL_PTR(first);
    ASSERT_EQ(bytes->len, 1);
    ASSERT_EQ(bytes->data[0], 'a');
    ASSERT_EQ(reader_port_pending_bytes(file), 2);

    unsigned byte = apply_primitive_argv(PREADU8FILE, 1, &port);
    ASSERT(IS_NUM(byte));
    ASSERT_EQ(CELL_ID(byte), 'b');
    ASSERT_EQ(reader_port_pending_bytes(file), 1);

    args[0] = MAKE_FIXNUM(3);
    args[1] = port;
    unsigned rest = apply_primitive_argv(PREADBYTEVEC, 2, args);
    ASSERT(IS_BYTEVEC(rest));
    bytes = CELL_PTR(rest);
    ASSERT_EQ(bytes->len, 3);
    ASSERT(memcmp(bytes->data, "cde", 3) == 0);
    ASSERT_EQ(reader_port_pending_bytes(file), 0);
    ASSERT_EQ(apply_primitive_argv(PREADU8FILE, 1, &port), CELL_EOF_OBJECT);

    // Reader pushback is independent of the FILE stream's EOF indicator.
    rewind(file);
    for (int expected = 'a'; expected <= 'e'; expected++)
        ASSERT_EQ(reader_port_getc(file), expected);
    ASSERT_EQ(reader_port_getc(file), EOF);
    ASSERT(reader_port_ungetc(file, 'e'));
    ASSERT(feof(file));
    args[1] = port;
    rest = apply_primitive_argv(PREADBYTEVEC, 2, args);
    ASSERT(IS_BYTEVEC(rest));
    bytes = CELL_PTR(rest);
    ASSERT_EQ(bytes->len, 1);
    ASSERT_EQ(bytes->data[0], 'e');
    args[1] = port;
    ASSERT_EQ(apply_primitive_argv(PREADBYTEVEC, 2, args), CELL_EOF_OBJECT);
    PASS();
}

TEST(port_primitives_reject_malformed_file_payload)
{
    unsigned port = alloc();
    CELL_TYPE(port) = BT_INPORT;
    CELL_PTR(port) = NULL;

    unsigned pred_args[1] = {port};
    ASSERT(apply_primitive_argv(PPORTOPENP, 1, pred_args) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PINPUTPORTOPENP, 1, pred_args) ==
           ctx.atom_false);

    unsigned read_args[2] = {MAKE_FIXNUM(1), port};
    ASSERT(apply_primitive_argv(PREADBYTEVEC, 2, read_args) == TOK_ERROR);

    CELL_PTR(port) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PPORTOPENP, 1, pred_args) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PINPUTPORTOPENP, 1, pred_args) ==
           ctx.atom_false);
    ASSERT(apply_primitive_argv(PREADBYTEVEC, 2, read_args) == TOK_ERROR);
    CELL_PTR(port) = NULL;

    PASS();
}

TEST(port_primitives_reject_malformed_string_payload)
{
    string_port *sp = checked_calloc_array(1, sizeof(string_port));
    ASSERT(sp != NULL);
    sp->data = NULL;
    sp->len = 0;
    sp->cap = 1;
    sp->pos = 0;

    unsigned port = alloc();
    CELL_TYPE(port) = BT_STROUTPORT;
    CELL_PTR(port) = sp;

    unsigned args[1] = {port};
    ASSERT(apply_primitive_argv(PPORTOPENP, 1, args) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PGETOUTPUTSTRING, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PSETCURRENTOUTPUT, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PFLUSHOUTPUT, 1, args) == TOK_ERROR);

    CELL_PTR(port) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PPORTOPENP, 1, args) == ctx.atom_false);
    ASSERT(apply_primitive_argv(PGETOUTPUTSTRING, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PSETCURRENTOUTPUT, 1, args) == TOK_ERROR);
    ASSERT(apply_primitive_argv(PFLUSHOUTPUT, 1, args) == TOK_ERROR);

    CELL_PTR(port) = NULL;
    free(sp);
    PASS();
}

TEST(hash_table_primitives_reject_malformed_payload)
{
    hash_table_data *ht = checked_malloc_size(sizeof(hash_table_data));
    ASSERT(ht != NULL);
    ht->size = 0;
    ht->capacity = 16;
    ht->equiv = HASH_EQUAL;
    ht->buckets = NULL;
    hash_table_register(ht);

    unsigned table = alloc();
    CELL_TYPE(table) = BT_HASHTABLE;
    CELL_PTR(table) = ht;

    unsigned args[1] = {table};
    ASSERT(apply_primitive_argv(PHASHTABLESIZE, 1, args) == TOK_ERROR);

    CELL_PTR(table) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PHASHTABLESIZE, 1, args) == TOK_ERROR);

    CELL_PTR(table) = NULL;
    hash_table_unregister(ht);
    free(ht);
    PASS();
}

TEST(numtower_primitives_handle_direct_fixnums)
{
    unsigned positive_arg[1] = {MAKE_FIXNUM(9)};
    unsigned negative_arg[1] = {MAKE_FIXNUM(-9)};

    ASSERT(apply_primitive_argv(PINTEGERP, 1, positive_arg) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PRATIONALP, 1, positive_arg) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PFINITE, 1, positive_arg) == ctx.atom_true);
    ASSERT(apply_primitive_argv(PINFINITE, 1, positive_arg) ==
           ctx.atom_false);
    ASSERT(apply_primitive_argv(PNAN, 1, positive_arg) == ctx.atom_false);

    unsigned numerator = apply_primitive_argv(PNUMERATOR, 1, positive_arg);
    ASSERT(IS_FIXNUM(numerator));
    ASSERT_EQ(FIXNUM_VALUE(numerator), 9);

    unsigned denominator =
        apply_primitive_argv(PDENOMINATOR, 1, positive_arg);
    ASSERT(CELL_TYPE(denominator) == BT_NUM);
    ASSERT_EQ(CELL_ID(denominator), 1);

    unsigned magnitude = apply_primitive_argv(PMAGNITUDE, 1, negative_arg);
    ASSERT(CELL_TYPE(magnitude) == BT_NUM);
    ASSERT_EQ(CELL_ID(magnitude), 9);

    unsigned real = apply_primitive_argv(PREALPART, 1, positive_arg);
    ASSERT(IS_FIXNUM(real));
    ASSERT_EQ(FIXNUM_VALUE(real), 9);

    unsigned imag = apply_primitive_argv(PIMAGPART, 1, positive_arg);
    ASSERT(CELL_TYPE(imag) == BT_NUM);
    ASSERT_EQ(CELL_ID(imag), 0);

    PASS();
}

TEST(math_primitives_handle_direct_fixnums)
{
    unsigned square_arg[1] = {MAKE_FIXNUM(9)};
    unsigned negative_arg[1] = {MAKE_FIXNUM(-9)};
    unsigned exponent_args[2] = {MAKE_FIXNUM(2), MAKE_FIXNUM(10)};

    unsigned sqrt_result = apply_primitive_argv(PSQRT, 1, square_arg);
    ASSERT(CELL_TYPE(sqrt_result) == BT_NUM);
    ASSERT_EQ(CELL_ID(sqrt_result), 3);

    unsigned expt_result = apply_primitive_argv(PEXPT, 2, exponent_args);
    ASSERT(CELL_TYPE(expt_result) == BT_NUM);
    ASSERT_EQ(CELL_ID(expt_result), 1024);

    unsigned floor_result = apply_primitive_argv(PFLOOR, 1, negative_arg);
    ASSERT(IS_FIXNUM(floor_result));
    ASSERT_EQ(FIXNUM_VALUE(floor_result), -9);

    ASSERT(apply_primitive_argv(PRANDOMSEED, 1, square_arg) ==
           CELL_UNSPECIFIC);
    PASS();
}

TEST(random_seed_rejects_malformed_bignum)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_BIGNUM;
    CELL_PTR(bad) = NULL;

    unsigned args[1] = {bad};
    ASSERT_EQ(apply_primitive_argv(PRANDOMSEED, 1, args), TOK_ERROR);
    CELL_PTR(bad) = (void *)(uintptr_t)1;
    ASSERT_EQ(apply_primitive_argv(PRANDOMSEED, 1, args), TOK_ERROR);
    args[0] = ctx.atom_true;
    ASSERT_EQ(apply_primitive_argv(PRANDOMSEED, 1, args), TOK_ERROR);
    args[0] = store_inexact(1.5);
    ASSERT_EQ(apply_primitive_argv(PRANDOMSEED, 1, args), TOK_ERROR);
    PASS();
}

TEST(number_to_string_handles_direct_fixnum)
{
    unsigned args[1] = {MAKE_FIXNUM(-123)};
    unsigned result = apply_primitive_argv(PNUM2STR, 1, args);
    ASSERT(IS_STRING(result));
    ASSERT_STR_EQ(GET_STRING_PTR(result), "-123");
    PASS();
}

TEST(procedure_predicate_rejects_pair_with_fixnum_car)
{
    unsigned pair = alloc_cons(MAKE_FIXNUM(1), 0);
    unsigned args[1] = {pair};
    ASSERT(apply_primitive_argv(PPROCP, 1, args) == ctx.atom_false);
    PASS();
}

TEST(procedure_predicate_rejects_malformed_bytecode_closure)
{
    unsigned marker = alloc();
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = NULL;
    unsigned closure = alloc_cons(marker, empty_environment());

    unsigned args[1] = {closure};
    ASSERT(apply_primitive_argv(PPROCP, 1, args) == ctx.atom_false);
    ASSERT_EQ(vm_call_closure(closure, 0), TOK_ERROR);

    code_object *unregistered = checked_calloc_array(1, sizeof(code_object));
    ASSERT(unregistered != NULL);
    CELL_PTR(marker) = unregistered;
    ASSERT(apply_primitive_argv(PPROCP, 1, args) == ctx.atom_false);
    ASSERT_EQ(vm_call_closure(closure, 0), TOK_ERROR);
    free(unregistered);
    CELL_PTR(marker) = NULL;
    PASS();
}

TEST(procedure_predicate_rejects_malformed_vm_continuation)
{
    unsigned cont = alloc();
    CELL_TYPE(cont) = BT_VMCONT;
    CELL_PTR(cont) = NULL;

    unsigned args[1] = {cont};
    ASSERT(apply_primitive_argv(PPROCP, 1, args) == ctx.atom_false);

    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned cont_idx = code_add_const(code, cont);
    code_emit(code, OP_CONST);
    code_emit(code, cont_idx);
    code_emit(code, OP_CALL);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    ASSERT_EQ(result, TOK_ERROR);

    CELL_PTR(cont) = (void *)(uintptr_t)1;
    ASSERT(apply_primitive_argv(PPROCP, 1, args) == ctx.atom_false);

    code = code_new();
    ASSERT(code != NULL);
    cont_idx = code_add_const(code, cont);
    code_emit(code, OP_CONST);
    code_emit(code, cont_idx);
    code_emit(code, OP_CALL);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_init(&vm);
    result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    ASSERT_EQ(result, TOK_ERROR);
    CELL_PTR(cont) = NULL;

    PASS();
}

TEST(deep_equal_atoms)
{
    unsigned a = atom_from_string("foo");
    unsigned b = atom_from_string("foo");
    unsigned c = atom_from_string("bar");
    ASSERT(deep_equal(a, b));
    ASSERT(!deep_equal(a, c));
    PASS();
}

TEST(deep_equal_lists)
{
    unsigned l1 = alloc_cons(store(1), alloc_cons(store(2), 0));
    unsigned l2 = alloc_cons(store(1), alloc_cons(store(2), 0));
    unsigned l3 = alloc_cons(store(1), alloc_cons(store(3), 0));
    ASSERT(deep_equal(l1, l2));
    ASSERT(!deep_equal(l1, l3));
    PASS();
}

TEST(deep_equal_rejects_immediate_pair_mismatches)
{
    GC_GUARD;
    unsigned a = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&a);
    unsigned b = alloc_cons(MAKE_FIXNUM(2), 0);
    gc_protect(&b);
    ASSERT(!deep_equal(a, b));
    cell_set_car(b, MAKE_FIXNUM(1));
    ASSERT(deep_equal(a, b));
    cell_set_cdr(b, b);
    ASSERT(!deep_equal(a, b));
    ASSERT(!deep_equal(b, a));
    PASS();
}

TEST(deep_equal_handles_large_lists_without_recursion)
{
    const unsigned count = 100000;
    GC_GUARD;
    unsigned left = 0, right = 0;
    gc_protect(&left);
    gc_protect(&right);
    for (unsigned i = 0; i < count; i++) {
        left = alloc_cons(MAKE_FIXNUM(i), left);
        right = alloc_cons(MAKE_FIXNUM(i), right);
    }
    ASSERT(deep_equal(left, right));
    PASS();
}

TEST(deep_equal_revisits_pairs_after_seen_table_growth)
{
    GC_GUARD;
    unsigned left_tail = alloc_cons(MAKE_FIXNUM(0), 0);
    gc_protect(&left_tail);
    unsigned right_tail = alloc_cons(MAKE_FIXNUM(0), 0);
    gc_protect(&right_tail);
    unsigned left = left_tail, right = right_tail;
    gc_protect(&left);
    gc_protect(&right);
    for (unsigned i = 1; i < 200; i++) {
        left = alloc_cons(MAKE_FIXNUM(i), left);
        right = alloc_cons(MAKE_FIXNUM(i), right);
    }
    cell_set_cdr(left_tail, left);
    cell_set_cdr(right_tail, right);
    ASSERT(deep_equal(left, right));
    cell_set_car(right_tail, MAKE_FIXNUM(200));
    ASSERT(!deep_equal(left, right));
    PASS();
}

TEST(deep_equal_tracks_small_cycles_and_resets_between_calls)
{
    GC_GUARD;
    unsigned left = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&left);
    unsigned right = alloc_cons(store(1), 0);
    gc_protect(&right);
    cell_set_cdr(left, left);
    cell_set_cdr(right, right);
    ASSERT(deep_equal(left, right));
    cell_set_car(right, MAKE_FIXNUM(2));
    ASSERT(!deep_equal(left, right));
    cell_set_car(right, MAKE_FIXNUM(1));
    ASSERT(deep_equal(left, right));
    PASS();
}

TEST(deep_equal_nested)
{
    unsigned inner1 = alloc_cons(store(1), alloc_cons(store(2), 0));
    unsigned inner2 = alloc_cons(store(1), alloc_cons(store(2), 0));
    unsigned outer1 = alloc_cons(inner1, 0);
    unsigned outer2 = alloc_cons(inner2, 0);
    ASSERT(deep_equal(outer1, outer2));
    PASS();
}

TEST(deep_equal_compares_wide_vectors_through_cycles)
{
    GC_GUARD;
    const unsigned count = 100;
    unsigned left = make_vector(count, 0);
    gc_protect(&left);
    unsigned right = make_vector(count, 0);
    gc_protect(&right);
    for (unsigned i = 0; i < count; i++) {
        unsigned item = make_string_copy("item");
        vector_set_elem(left, i, item);
        item = make_string_copy("item");
        vector_set_elem(right, i, item);
    }
    vector_set_elem(left, 0, left);
    vector_set_elem(right, 0, right);
    ASSERT(deep_equal(left, right));
    vector_set_elem(right, count / 2, MAKE_FIXNUM(1));
    ASSERT(!deep_equal(left, right));
    PASS();
}

TEST(deep_equal_compares_vectors_with_shared_slots)
{
    GC_GUARD;
    unsigned shared = alloc_cons(MAKE_FIXNUM(7), 0);
    gc_protect(&shared);
    cell_set_cdr(shared, shared);
    unsigned left = make_vector(256, shared);
    gc_protect(&left);
    unsigned right = make_vector(256, shared);
    gc_protect(&right);
    ASSERT(left != right);
    ASSERT(deep_equal(left, right));

    unsigned other = alloc_cons(store(7), 0);
    gc_protect(&other);
    cell_set_cdr(other, other);
    vector_set_elem(right, 255, other);
    ASSERT(deep_equal(left, right));
    vector_set_elem(left, 0, MAKE_FIXNUM(3));
    vector_set_elem(right, 0, store(3));
    ASSERT(deep_equal(left, right));
    vector_set_elem(right, 127, MAKE_FIXNUM(9));
    ASSERT(!deep_equal(left, right));
    vector_set_elem(right, 127, shared);
    ASSERT(deep_equal(left, right));
    unsigned left_outer = make_vector(2, left);
    gc_protect(&left_outer);
    unsigned right_outer = make_vector(2, right);
    gc_protect(&right_outer);
    vector_set_elem(right, 0, MAKE_FIXNUM(3));
    vector_set_elem(right, 255, shared);
    ASSERT(deep_equal(left_outer, right_outer));
    vector_set_elem(right, 255, other);
    cell_set_car(other, MAKE_FIXNUM(8));
    ASSERT(!deep_equal(left, right));
    PASS();
}

TEST(deep_equal_resumes_deeply_nested_vectors)
{
    GC_GUARD;
    unsigned left = make_string_copy("leaf");
    gc_protect(&left);
    unsigned right = make_string_copy("leaf");
    gc_protect(&right);
    for (unsigned i = 0; i < 128; i++) {
        unsigned lvec = make_vector(2, left);
        gc_protect(&lvec);
        unsigned rvec = make_vector(2, right);
        vector_set_elem(lvec, 1, MAKE_FIXNUM(i));
        vector_set_elem(rvec, 1, store(i));
        left = lvec;
        right = rvec;
        gc_unprotect(1);
    }
    ASSERT(deep_equal(left, right));
    vector_set_elem(right, 1, MAKE_FIXNUM(999));
    ASSERT(!deep_equal(left, right));
    PASS();
}

// ============================================================================
// Context Tests - Continuations
// ============================================================================

TEST(make_cont_test)
{
    unsigned k = make_cont(CONT_IF, store(42), 0, 0);
    ASSERT_EQ(cont_type(k), CONT_IF);
    ASSERT_EQ(CELL_ID(cont_data(k)), 42);
    PASS();
}

TEST(make_halt_cont_test)
{
    unsigned k = make_halt_cont();
    ASSERT_EQ(cont_type(k), CONT_HALT);
    PASS();
}

TEST(code_free_unregisters_tree)
{
    code_object *parent = code_new();
    code_object *child = code_new();
    ASSERT(parent != NULL);
    ASSERT(child != NULL);
    code_add_child(parent, child);

    code_free(parent);

    for (code_object *code = code_object_registry; code; code = code->gc_next) {
        ASSERT(code != parent);
        ASSERT(code != child);
    }
    PASS();
}

TEST(code_register_is_idempotent)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_register(code);
    code_free(code);
    ASSERT(!code_object_is_registered(code));
    PASS();
}

TEST(adding_constants_keeps_the_instruction_boundary_cache)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned first = code_add_const(code, store(42));
    code_emit(code, OP_CONST);
    code_emit(code, first);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), store(42));
    ASSERT(code->verified);
    ASSERT(code->instruction_boundaries != NULL);
    for (unsigned i = 0; i < 128; i++)
        ASSERT_EQ(code_add_const(code, MAKE_FIXNUM(i)), i + 1);
    ASSERT(code->verified);
    ASSERT_EQ(code_add_const(code, store(42)), first);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), store(42));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(adding_child_code_keeps_the_parent_instruction_boundary_cache)
{
    code_object *parent = code_new();
    code_object *child = code_new();
    ASSERT(parent && child);
    code_emit(parent, OP_CLOSURE);
    code_emit(parent, 0);
    code_emit(parent, OP_HALT);
    code_emit(child, OP_HALT);

    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, parent, env), TOK_ERROR);
    ASSERT(parent->verified);

    ASSERT_EQ(code_add_child(parent, child), 0);
    ASSERT(parent->verified);
    unsigned result = vm_run(&vm, parent, env);
    ASSERT(is_bytecode_closure_object(result));
    ASSERT(GET_CLOSURE_CODE(result) == child);
    vm_free(&vm);
    code_free(parent);
    code_free(child);
    PASS();
}

TEST(code_constant_index_tracks_moving_constants)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    ASSERT_EQ(code_add_const(code, 0), 0);
    for (unsigned i = 0; i < 256; i++)
        ASSERT_EQ(code_add_const(code, MAKE_FIXNUM(i)), i + 1);
    for (unsigned i = 0; i < 256; i++)
        ASSERT_EQ(code_add_const(code, MAKE_FIXNUM(i)), i + 1);

    unsigned vec = make_vector(1, 0);
    ASSERT(vec != TOK_ERROR);
    unsigned index = code_add_const(code, vec);
    minor_gc(0);
    ASSERT(code->constants[index] != vec);
    ASSERT_EQ(code_add_const(code, code->constants[index]), index);
    gc(0);
    ASSERT_EQ(code_add_const(code, code->constants[index]), index);
    ASSERT_EQ(code_add_const(code, 0), 0);
    ASSERT_EQ(code->const_len, 258);

    code_release_const_index(code);
    ASSERT_EQ(code_add_const(code, code->constants[index]), index);
    code_free(code);
    PASS();
}

TEST(gc_collect_code_handles_cyclic_children)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_add_child(code, code);

    ASSERT_EQ(gc_collect_code(code), 0);
    code_free(code);
    ASSERT(!code_object_is_registered(code));
    PASS();
}

TEST(minor_gc_code_update_ignores_inconsistent_storage_metadata)
{
    code_object *code = code_new();
    ASSERT(code != NULL);

    unsigned saved_const_len = code->const_len;
    code->const_len = code->const_cap + 1;
    minor_gc_update_all_code_objects();
    code->const_len = saved_const_len;

    code_free(code);
    PASS();
}

TEST(code_free_handles_cyclic_and_duplicate_children)
{
    code_object *parent = code_new();
    code_object *child = code_new();
    ASSERT(parent != NULL);
    ASSERT(child != NULL);

    code_add_child(parent, parent);
    code_add_child(parent, child);
    code_add_child(parent, child);
    code_free(parent);

    ASSERT(!code_object_is_registered(parent));
    ASSERT(!code_object_is_registered(child));
    PASS();
}

TEST(code_free_preserves_shared_child)
{
    code_object *left = code_new();
    code_object *right = code_new();
    code_object *child = code_new();
    ASSERT(left != NULL && right != NULL && child != NULL);

    code_add_child(left, child);
    code_add_child(right, child);
    code_free(left);

    ASSERT(!code_object_is_registered(left));
    ASSERT(code_object_is_registered(right));
    ASSERT(code_object_is_registered(child));

    code_free(right);
    ASSERT(!code_object_is_registered(child));
    PASS();
}

static bool code_registry_contains(code_object *needle)
{
    for (code_object *code = code_object_registry; code; code = code->gc_next) {
        if (code == needle)
            return true;
    }
    return false;
}

static bool context_pattern_registry_contains(compiled_pattern *needle)
{
    for (compiled_pattern *pat = compiled_pattern_registry; pat;
         pat = pat->gc_next) {
        if (pat == needle)
            return true;
    }
    return false;
}

TEST(code_sweep_marks_vm_continuation_code)
{
    code_object *code = code_new();
    code_object *child = code_new();
    code_object *frame_code = code_new();
    ASSERT(code != NULL);
    ASSERT(child != NULL);
    ASSERT(frame_code != NULL);
    code_add_child(code, child);

    unsigned cont_cell = alloc();
    size_t block_size = sizeof(vm_continuation) + sizeof(vm_frame);
    vm_continuation *cont = checked_calloc_array(1, block_size);
    ASSERT(cont != NULL);
    cont->code = code;
    cont->fp = 1;
    cont->frames = (vm_frame *)((char *)cont + sizeof(vm_continuation));
    cont->frames[0].code = frame_code;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    gc_sweep_code_objects();
    ASSERT(code_registry_contains(code));
    ASSERT(code_registry_contains(child));
    ASSERT(code_registry_contains(frame_code));

    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(code);
    code_free(frame_code);
    PASS();
}

TEST(code_sweep_ignores_unregistered_closure_pointer)
{
    code_object *unreferenced = code_new();
    ASSERT(unreferenced != NULL);

    unsigned marker = alloc();
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = (void *)(uintptr_t)1;

    gc_sweep_code_objects();

    ASSERT(!code_registry_contains(unreferenced));
    CELL_TYPE(marker) = BT_FREE;
    CELL_PTR(marker) = NULL;
    PASS();
}

// The sweep frees a dead code object without code_unregister. Its address
// must leave every membership cache, the recently-confirmed table included:
// malloc reuses addresses, and a new code object allocated there that still
// looked registered would never be added to the registry, so the collector
// would never trace its constants. (The pointer is only compared below.)
TEST(code_sweep_forgets_a_swept_object_it_had_confirmed)
{
    code_object *dead = code_new();
    ASSERT(dead != NULL);
    ASSERT(code_object_is_registered(dead)); // now a recent confirmation
    ASSERT(code_object_is_registered(dead));
    uintptr_t dead_addr = (uintptr_t)dead;

    gc_sweep_code_objects();

    ASSERT(!code_object_is_registered((const code_object *)dead_addr));
    PASS();
}

TEST(code_sweep_ignores_unregistered_vm_continuation_pointer)
{
    code_object *unreferenced = code_new();
    ASSERT(unreferenced != NULL);

    unsigned cont_cell = alloc();
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = (void *)(uintptr_t)1;

    gc_sweep_code_objects();

    ASSERT(!code_registry_contains(unreferenced));
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    PASS();
}

TEST(gc_ignores_unregistered_vm_continuation_payload)
{
    unsigned cont_cell = alloc();
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = (void *)(uintptr_t)1;

    unsigned preserved = gc(cont_cell);
    ASSERT(CELL_TYPE(preserved) == BT_VMCONT);
    ASSERT(CELL_PTR(preserved) == (void *)(uintptr_t)1);

    CELL_TYPE(preserved) = BT_FREE;
    CELL_PTR(preserved) = NULL;
    PASS();
}

TEST(pattern_sweep_ignores_unregistered_pattern_pointer)
{
    compiled_pattern *unreferenced = compiled_pattern_new();
    ASSERT(unreferenced != NULL);

    unsigned cell = alloc();
    CELL_TYPE(cell) = BT_COMPILED_PATTERN;
    CELL_PTR(cell) = (void *)(uintptr_t)1;

    gc_sweep_patterns();

    ASSERT(!context_pattern_registry_contains(unreferenced));
    CELL_TYPE(cell) = BT_FREE;
    CELL_PTR(cell) = NULL;
    PASS();
}

TEST(gc_mark_pattern_ignores_unregistered_pointer)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    ASSERT(context_pattern_registry_contains(pat));

    gc_mark_pattern((compiled_pattern *)(uintptr_t)1);
    ASSERT(!pat->gc_marked);

    compiled_pattern_free(pat);
    PASS();
}

TEST(code_sweep_ignores_malformed_vm_continuation_frames)
{
    code_object *code = code_new();
    ASSERT(code != NULL);

    unsigned cont_cell = alloc();
    vm_continuation *cont = checked_calloc_array(1, sizeof(vm_continuation));
    ASSERT(cont != NULL);
    cont->code = code;
    cont->fp = UINT_MAX;
    cont->frames = NULL;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    gc_sweep_code_objects();
    ASSERT(code_registry_contains(code));

    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(code);
    PASS();
}

TEST(peephole_optimize_ignores_truncated_instruction)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned constant = code_add_const(code, ctx.atom_true);
    code_emit(code, OP_CONST);
    code_emit(code, constant);
    code_emit(code, OP_CONST);
    code_emit(code, constant);
    code_emit(code, OP_JUMP);

    peephole_optimize(code);

    ASSERT_EQ(code->code_len, 5);
    ASSERT_EQ(code->code[0], OP_CONST);
    ASSERT_EQ(code->code[1], constant);
    ASSERT_EQ(code->code[2], OP_CONST);
    ASSERT_EQ(code->code[3], constant);
    ASSERT_EQ(code->code[4], OP_JUMP);

    code_free(code);
    PASS();
}

TEST(peephole_optimize_ignores_truncated_child_instruction)
{
    code_object *parent = code_new();
    code_object *child = code_new();
    ASSERT(parent != NULL);
    ASSERT(child != NULL);
    code_add_child(parent, child);
    code_emit(parent, OP_HALT);
    code_emit(child, OP_CONST);

    peephole_optimize(parent);

    ASSERT_EQ(parent->code_len, 1);
    ASSERT_EQ(parent->code[0], OP_HALT);
    ASSERT_EQ(child->code_len, 1);
    ASSERT_EQ(child->code[0], OP_CONST);

    code_free(parent);
    PASS();
}

TEST(peephole_optimize_handles_cyclic_children)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, 0);
    code_emit(code, OP_HALT);
    code_add_child(code, code);

    peephole_optimize(code);

    ASSERT(!code->optimizing);
    ASSERT_EQ(code->code_len, 3);
    ASSERT_EQ(code->code[0], OP_CONST);
    ASSERT_EQ(code->code[2], OP_HALT);
    code_free(code);
    PASS();
}

TEST(disassemble_handles_cyclic_children)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_HALT);
    code_add_child(code, code);

    disassemble(code, "cyclic-code");

    ASSERT(!code->disassembling);
    code_free(code);
    PASS();
}

TEST(peephole_optimize_preserves_recursive_call_operands)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, 0);
    code_emit(code, OP_POP);
    code_emit(code, OP_RECURSE);
    code_emit(code, 7);
    code_emit(code, OP_JUMP); // argument count happens to equal an opcode
    code_emit(code, 7);       // lexical depth must not be relocated
    code_emit(code, OP_HALT);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 5);
    ASSERT_EQ(code->code[0], OP_RECURSE);
    ASSERT_EQ(code->code[1], 4);
    ASSERT_EQ(code->code[2], OP_JUMP);
    ASSERT_EQ(code->code[3], 7);
    ASSERT_EQ(code->code[4], OP_HALT);
    code_free(code);
    PASS();
}

TEST(peephole_optimize_preserves_primitive_guard_operands)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, 0);
    code_emit(code, OP_POP);
    code_note_line(code, 21);
    code_emit(code, OP_GUARD_PRIMITIVE);
    code_emit(code, 11);
    code_emit(code, OP_JUMP); // symbol and primitive IDs are not instructions
    code_emit(code, OP_JUMP);
    code_emit(code, 2);
    code_emit(code, 1);
    code_emit(code, 0xFFFFFFFF);
    code_emit(code, 0xFFFFFFFF);
    code_note_line(code, 22);
    code_emit(code, OP_HALT);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 9);
    ASSERT_EQ(code->code[0], OP_GUARD_PRIMITIVE);
    ASSERT_EQ(code->code[1], 8);
    ASSERT_EQ(code->code[2], OP_JUMP);
    ASSERT_EQ(code->code[3], OP_JUMP);
    ASSERT_EQ(code->code[4], 2);
    ASSERT_EQ(code->code[5], 1);
    ASSERT_EQ(code->code[6], 0xFFFFFFFF);
    ASSERT_EQ(code->code[7], 0xFFFFFFFF);
    ASSERT_EQ(code->code[8], OP_HALT);
    ASSERT_EQ(code_line_at(code, 0), 21);
    ASSERT_EQ(code_line_at(code, 8), 22);
    code_free(code);
    PASS();
}

TEST(peephole_optimize_does_not_thread_into_operand)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_JUMPIF);
    code_emit(code, 3);
    code_emit(code, OP_CONST);
    code_emit(code, OP_JUMP);

    peephole_optimize(code);

    ASSERT_EQ(code->code_len, 4);
    ASSERT_EQ(code->code[0], OP_JUMPIF);
    ASSERT_EQ(code->code[1], 3);
    ASSERT_EQ(code->code[2], OP_CONST);
    ASSERT_EQ(code->code[3], OP_JUMP);

    code_free(code);
    PASS();
}

TEST(peephole_threads_a_long_acyclic_jump_chain)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_JUMPIF);
    code_emit(code, 3 + 2 * 31);
    code_emit(code, OP_HALT);
    unsigned previous = 2;
    for (unsigned i = 0; i < 32; i++) {
        unsigned here = code->code_len;
        code_emit(code, OP_JUMP);
        code_emit(code, previous);
        previous = here;
    }

    peephole_optimize(code);
    ASSERT_EQ(code->code[0], OP_JUMPIF);
    ASSERT_EQ(code->code[1], 2);
    ASSERT_EQ(code->code[2], OP_HALT);
    code_free(code);
    PASS();
}

TEST(peephole_leaves_jump_cycles_intact)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    const unsigned targets[] = {4, 0, 2};
    for (unsigned i = 0; i < sizeof(targets) / sizeof(*targets); i++) {
        code_emit(code, OP_JUMP);
        code_emit(code, targets[i]);
    }

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 6);
    for (unsigned i = 0; i < sizeof(targets) / sizeof(*targets); i++) {
        ASSERT_EQ(code->code[2 * i], OP_JUMP);
        ASSERT_EQ(code->code[2 * i + 1], targets[i]);
    }
    code_free(code);
    PASS();
}

TEST(peephole_removes_unreachable_jump_cycles)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value = code_add_const(code, ctx.atom_true);
    const unsigned words[] = {
        OP_JUMP, 6,             // Jump over an unreachable cycle.
        OP_JUMP, 4,
        OP_JUMP, 2,
        OP_CONST, value,
        OP_HALT,
        OP_JUMP, 9,             // Unreachable self-loop after HALT.
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 5);
    ASSERT_EQ(code->code[0], OP_JUMP);
    ASSERT_EQ(code->code[1], 2);
    ASSERT_EQ(code->code[2], OP_CONST);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_preserves_conditionally_reachable_cycle)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned condition = code_add_const(code, ctx.atom_false);
    unsigned value = code_add_const(code, ctx.atom_true);
    const unsigned words[] = {
        OP_CONST, condition, OP_JUMPIF, 7,
        OP_CONST, value, OP_HALT,
        OP_JUMP, 7,
        OP_JUMP, 9,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 9);
    ASSERT_EQ(code->code[3], 7);
    ASSERT_EQ(code->code[7], OP_JUMP);
    ASSERT_EQ(code->code[8], 7);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_threads_jumps_without_shrinking_the_code)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 10);
    code_emit(code, OP_JUMPIF);
    code_emit(code, 4);
    code_emit(code, OP_JUMP);
    code_emit(code, 6);
    code_emit(code, OP_JUMP);
    code_emit(code, 0);
    code_note_line(code, 20);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT(code->verified); // Valid instruction layout, missing stack operand.
    unsigned char *boundaries = code->instruction_boundaries;
    peephole_optimize(code);
    ASSERT(code->verified);
    ASSERT(code->instruction_boundaries == boundaries);
    vm_free(&vm);
    ASSERT_EQ(code->code_len, 7);
    ASSERT_EQ(code->code[0], OP_JUMPIF);
    ASSERT_EQ(code->code[1], 0);
    ASSERT_EQ(code->code[3], 6);
    ASSERT_EQ(code->code[6], OP_HALT);
    ASSERT_EQ(code->source->line_table_len, 4);
    ASSERT_EQ(code_line_at(code, 5), 10);
    ASSERT_EQ(code_line_at(code, 6), 20);
    code_free(code);
    PASS();
}

TEST(peephole_relocates_two_branches_to_the_same_instruction)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value = code_add_const(code, ctx.atom_true);
    const unsigned words[] = {
        OP_CONST, value, OP_JUMPIF, 11,
        OP_CONST, value, OP_JUMPIFNOT, 11,
        OP_RESERVE_LOCALS, 0, OP_HALT,
        OP_CONST, value, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 12);
    ASSERT_EQ(code->code[3], 9);
    ASSERT_EQ(code->code[7], 9);
    ASSERT_EQ(code->code[9], OP_CONST);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_relocates_a_branch_to_the_end_of_compacted_code)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned condition = code_add_const(code, ctx.atom_true);
    const unsigned words[] = {
        OP_CONST, condition, OP_JUMPIF, 11,
        OP_CONST, condition, OP_JUMPIFNOT, 11,
        OP_RESERVE_LOCALS, 0, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 9);
    ASSERT_EQ(code->code[3], code->code_len);
    ASSERT_EQ(code->code[7], code->code_len);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT(code->verified);
    ASSERT_STR_EQ(ctx.last_error, "VM error: instruction pointer out of bounds");
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_relocates_an_unthreaded_jump_after_dead_code_removal)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned prefix = code_add_const(code, ctx.atom_false);
    unsigned live = code_add_const(code, ctx.atom_true);
    const unsigned words[] = {
        OP_CONST, prefix, OP_JUMP, 5, OP_HALT, OP_CONST, live, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 7);
    ASSERT_EQ(code->code[0], OP_CONST);
    ASSERT_EQ(code->code[1], prefix);
    ASSERT_EQ(code->code[2], OP_JUMP);
    ASSERT_EQ(code->code[3], 4);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), ctx.atom_true);
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], ctx.atom_false);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_threads_live_jumps_across_removed_blocks)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned dead = code_add_const(code, store(42));
    unsigned live = code_add_const(code, store(84));
    code_emit(code, OP_JUMP);
    code_emit(code, 4);
    code_emit(code, OP_CONST);
    code_emit(code, dead);
    code_emit(code, OP_JUMP);
    code_emit(code, 8);
    code_emit(code, OP_CONST);
    code_emit(code, dead);
    code_emit(code, OP_CONST);
    code_emit(code, live);
    code_emit(code, OP_HALT);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 7);
    ASSERT_EQ(code->code[0], OP_JUMP);
    ASSERT_EQ(code->code[1], 4);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    ASSERT_EQ(result, store(84));
    PASS();
}

TEST(peephole_removes_unreachable_code_after_a_local_return)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(42)));
    code_note_line(code, 10);
    code_emit(code, OP_RETURN_LOCALS);
    code_emit(code, 0);
    code_note_line(code, 20);
    code_emit(code, OP_PRIM);
    code_emit(code, PPLUS);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 4);
    ASSERT_EQ(code->code[2], OP_RETURN_LOCALS);
    ASSERT_EQ(code->source->line_table_len, 2);
    ASSERT_EQ(code_line_at(code, 2), 10);
    vm_state vm;
    vm_init(&vm);
    ASSERT(deep_equal(vm_run(&vm, code, empty_environment()), MAKE_FIXNUM(42)));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_drops_source_lines_for_removed_trailing_instructions)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 10);
    code_emit(code, OP_HALT);
    code_note_line(code, 20);
    code_emit(code, OP_POP);
    code_note_line(code, 30);
    code_emit(code, OP_HALT);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 1);
    ASSERT_EQ(code->source->line_table_len, 2);
    ASSERT_EQ(code_line_at(code, 0), 10);
    ASSERT_EQ(code_line_at(code, 1), 10);
    code_free(code);
    PASS();
}

TEST(peephole_relocates_a_branch_past_removed_dead_code)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 30);
    code_emit(code, OP_CONST);
    unsigned condition = code_add_const(code, ctx.atom_true);
    code_emit(code, condition);
    code_emit(code, OP_JUMPIF);
    code_emit(code, 7);
    code_emit(code, OP_HALT);
    code_note_line(code, 20);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(42)));
    code_note_line(code, 30);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(84)));
    code_emit(code, OP_HALT);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 8);
    ASSERT_EQ(code->code[3], 5);
    ASSERT_EQ(code->source->line_table_len, 2);
    ASSERT_EQ(code_line_at(code, 0), 30);
    ASSERT_EQ(code_line_at(code, 5), 30);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(deep_equal(result, MAKE_FIXNUM(84)));
    code->constants[condition] = ctx.atom_false;
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), 0);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_fused_comparison_keeps_the_comparison_source_line)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 12);
    code_emit(code, OP_LT);
    code_note_line(code, 13);
    code_emit(code, OP_JUMPIFNOT);
    code_emit(code, 3);
    code_note_line(code, 14);
    code_emit(code, OP_HALT);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 3);
    ASSERT_EQ(code->code[0], OP_LT_JUMPIFNOT);
    ASSERT_EQ(code->code[1], 2);
    ASSERT_EQ(code_line_at(code, 0), 12);
    ASSERT_EQ(code_line_at(code, 2), 14);
    code_free(code);
    PASS();
}

TEST(peephole_uses_relocated_jump_targets_after_cse)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned n = code_add_const(code, store(42));
    const unsigned words[] = {
        OP_CONST, n, OP_CONST, n, OP_ADD,
        OP_JUMP, 8, OP_HALT, OP_JUMP, 11, OP_HALT,
        OP_CONST, n, OP_ADD, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    peephole_optimize(code);
    ASSERT_EQ(code->code[2], OP_DUP);
    ASSERT_EQ(code->code[code->code[5]], OP_CONST);
    vm_state vm;
    vm_init(&vm);
    ASSERT(deep_equal(vm_run(&vm, code, empty_environment()), MAKE_FIXNUM(126)));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(peephole_still_fuses_duplicate_constants_without_branches)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned sentinel = code_add_const(code, ctx.atom_true);
    code_emit(code, OP_CONST);
    code_emit(code, sentinel);
    unsigned idx = code_add_const(code, store_inexact(42.5));
    code_emit(code, OP_CONST);
    code_emit(code, idx);
    code_emit(code, OP_CONST);
    code_emit(code, idx);
    code_note_line(code, 42);
    code_emit(code, OP_ADD);
    code_emit(code, OP_HALT);
    vm_state vm;
    vm_init(&vm);
    ASSERT(deep_equal(vm_run(&vm, code, empty_environment()), store_inexact(85.0)));
    ASSERT(code->verified);
    peephole_optimize(code);
    ASSERT(!code->verified);
    ASSERT_EQ(code->code_len, 7);
    ASSERT_EQ(code->code[0], OP_CONST);
    ASSERT_EQ(code->code[1], sentinel);
    ASSERT_EQ(code->code[4], OP_DUP);
    ASSERT_EQ(code_line_at(code, 5), 42);

    vm.sp = 0;
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    ASSERT(deep_equal(result, store_inexact(85.0)));
    PASS();
}

TEST(peephole_preserves_an_out_of_range_branch_for_vm_validation)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_JUMP);
    code_emit(code, UINT_MAX);
    code_emit(code, OP_HALT);
    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 3);
    ASSERT_EQ(code->code[1], UINT_MAX);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: invalid bytecode");
    PASS();
}

TEST(peephole_fuses_local_assignment_when_the_result_is_discarded)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(10)));
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(42)));
    code_emit(code, OP_LOCAL_SET);
    code_emit(code, 0);
    code_emit(code, OP_POP);
    code_emit(code, OP_LOCAL_GET0);
    code_emit(code, OP_HALT);

    peephole_optimize(code);
    ASSERT_EQ(code->code_len, 8);
    ASSERT_EQ(code->code[4], OP_LOCAL_SET_VOID);
    ASSERT_EQ(code->code[5], 0);
    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    ASSERT_EQ(result, store(42));
    PASS();
}

TEST(peephole_optimize_keeps_cdr_of_cadr)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CADR);
    code_emit(code, OP_CDR);
    code_emit(code, OP_HALT);

    peephole_optimize(code);

    ASSERT_EQ(code->code_len, 3);
    ASSERT_EQ(code->code[0], OP_CADR);
    ASSERT_EQ(code->code[1], OP_CDR);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_truncated_bytecode)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_inconsistent_code_storage_metadata)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_HALT);

    unsigned saved_children_len = code->children_len;
    code->children_len = code->children_cap + 1;

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    code->children_len = saved_children_len;
    ASSERT_EQ(result, TOK_ERROR);

    unsigned *saved_code = code->code;
    code->code = NULL;
    vm_init(&vm);
    result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code->code = saved_code;

    code_free(code);
    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(vm_run_rejects_invalid_constant_index)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, 99);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_unknown_opcode)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_COUNT);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_verification_accepts_a_backward_branch_to_an_opcode_boundary)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, ctx.atom_false));
    code_emit(code, OP_JUMPIF);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), 0);
    ASSERT(code->verified);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_verification_checks_a_late_branch_after_a_straight_line_prefix)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value = code_add_const(code, store(42));
    for (unsigned i = 0; i < 32; i++) {
        code_emit(code, OP_CONST);
        code_emit(code, value);
        code_emit(code, OP_POP);
    }
    code_emit(code, OP_JUMP);
    unsigned target_slot = code->code_len;
    code_emit(code, 1); // an operand near the beginning of the prefix
    code_emit(code, OP_HALT);

    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: invalid bytecode");
    code_patch(code, target_slot, target_slot + 1);
    ASSERT_EQ(vm_run(&vm, code, env), 0);
    ASSERT(code->verified);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_jump_into_operand)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value_idx = code_add_const(code, store(1));
    code_emit(code, OP_JUMP);
    code_emit(code, 3);
    code_emit(code, OP_CONST);
    code_emit(code, value_idx);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_invalid_closure_child_index)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CLOSURE);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_calls_report_a_missing_callee_as_stack_underflow)
{
    const unsigned opcodes[] = {OP_CALL, OP_TAILCALL};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, opcodes[i]);
        code_emit(code, 0);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
    }
    PASS();
}

TEST(vm_calls_preserve_the_callee_when_arguments_are_missing)
{
    const unsigned opcodes[] = {OP_CALL, OP_TAILCALL, OP_TAILCALL_TRMC, OP_RECURSE};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_false));
        code_emit(code, opcodes[i]);
        if (opcodes[i] == OP_RECURSE)
            code_emit(code, 0); // target
        code_emit(code, UINT_MAX);
        if (opcodes[i] == OP_RECURSE)
            code_emit(code, 0); // environment depth
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned stack_size = vm.sp;
        unsigned callee = stack_size ? vm.stack[0] : 0;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
        ASSERT_EQ(stack_size, 1);
        ASSERT_EQ(callee, ctx.atom_false);
    }
    PASS();
}

TEST(vm_return_underflow_leaves_the_operand_stack_empty)
{
    const unsigned opcodes[] = {OP_RETURN, OP_RETURN_LOCALS};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, opcodes[i]);
        if (opcodes[i] == OP_RETURN_LOCALS)
            code_emit(code, 0);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned stack_size = vm.sp;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
        ASSERT_EQ(stack_size, 0);
    }
    PASS();
}

TEST(vm_stack_operations_preserve_operands_on_underflow)
{
    const unsigned opcodes[] = {OP_DUP, OP_SWAP, OP_CONS, OP_SETCAR, OP_SETCDR,
                                OP_VECTORLEN, OP_VECTORREF, OP_VECTORSET,
                                OP_RECORDOF, OP_RECORDREF, OP_ADD, OP_SUB,
                                OP_MUL, OP_DIV, OP_MOD, OP_EQ, OP_LT, OP_GT,
                                OP_LE, OP_GE, OP_NUMEQ, OP_NUMEQ_JUMPIFNOT,
                                OP_LT_JUMPIFNOT, OP_GT_JUMPIFNOT,
                                OP_LE_JUMPIFNOT, OP_GE_JUMPIFNOT, OP_CWV_FINISH};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        unsigned expected_size =
            opcodes[i] == OP_DUP || opcodes[i] == OP_VECTORLEN ? 0 : 1;
        if (expected_size) {
            code_emit(code, OP_CONST);
            code_emit(code, code_add_const(code, store(42)));
        }
        code_emit(code, opcodes[i]);
        if (instruction_size(opcodes[i]) == 2)
            code_emit(code, code->code_len + 1); // branch target is HALT
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned stack_size = vm.sp;
        unsigned first = stack_size ? vm.stack[0] : 0;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
        ASSERT_EQ(stack_size, expected_size);
        if (expected_size)
            ASSERT_EQ(first, MAKE_FIXNUM(42));
    }
    PASS();
}

TEST(vm_pair_mutators_reuse_the_operand_slots)
{
    const unsigned opcodes[] = {OP_SETCAR, OP_SETCDR};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        unsigned initial = code_add_const(code, ctx.atom_false);
        unsigned value = code_add_const(code, store(42));
        const unsigned words[] = {
            OP_CONST, initial, OP_CONST, initial, OP_CONS, OP_DUP,
            OP_CONST, value, opcodes[i], OP_HALT,
        };
        for (unsigned j = 0; j < sizeof(words) / sizeof(*words); j++)
            code_emit(code, words[j]);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT_EQ(result, CELL_UNSPECIFIC);
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[1], result);
        unsigned pair = vm.stack[0];
        ASSERT(IS_PAIR(pair));
        unsigned stored = opcodes[i] == OP_SETCAR ? car(pair) : cdr(pair);
        ASSERT_EQ(stored, MAKE_FIXNUM(42)); // unboxed, as cons leaves it
        ASSERT_EQ(opcodes[i] == OP_SETCAR ? cdr(pair) : car(pair),
                  ctx.atom_false);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_pair_accessors_reuse_the_operand_slot)
{
    GC_GUARD;
    unsigned left = alloc_cons(ctx.atom_true, ctx.atom_false);
    gc_protect(&left);
    unsigned right = alloc_cons(ctx.atom_false, ctx.atom_true);
    gc_protect(&right);
    unsigned pair = alloc_cons(left, right);
    gc_protect(&pair);
    const struct {
        unsigned op;
        unsigned *expected;
    } cases[] = {
        {OP_CAR, &left}, {OP_CDR, &right},
        {OP_CAAR, &ctx.atom_true}, {OP_CDAR, &ctx.atom_false},
        {OP_CADR, &ctx.atom_false}, {OP_CDDR, &ctx.atom_true},
    };

    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_false));
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, pair));
        code_emit(code, cases[i].op);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT_EQ(result, *cases[i].expected);
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[0], ctx.atom_false);
        ASSERT_EQ(vm.stack[1], result);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_pair_accessors_keep_the_stack_underflow_diagnostic)
{
    const unsigned opcodes[] = {OP_CAR, OP_CDR, OP_CAAR, OP_CADR, OP_CDAR,
                                OP_CDDR};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, opcodes[i]);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
    }
    PASS();
}

TEST(vm_conditional_branches_test_the_expected_values)
{
    GC_GUARD;
    struct {
        unsigned branch_if, branch_unless, value;
        bool test_result;
    } cases[] = {
        {OP_JUMPIF, OP_JUMPIFNOT, ctx.atom_false, false},
        {OP_JUMPIF, OP_JUMPIFNOT, ctx.atom_true, true},
        {OP_JUMPIF, OP_JUMPIFNOT, 0, true},
        {OP_JUMPIF, OP_JUMPIFNOT, MAKE_FIXNUM(0), true},
        {OP_JUMPIFNULL, OP_JUMPIFNOTNULL, 0, true},
        {OP_JUMPIFNULL, OP_JUMPIFNOTNULL, MAKE_FIXNUM(0), false},
        {OP_JUMPIFZERO, OP_JUMPIFNOTZERO, MAKE_FIXNUM(0), true},
        {OP_JUMPIFZERO, OP_JUMPIFNOTZERO, MAKE_FIXNUM(FIXNUM_MIN), false},
        {OP_JUMPIFZERO, OP_JUMPIFNOTZERO, MAKE_FIXNUM(FIXNUM_MAX), false},
        {OP_JUMPIFZERO, OP_JUMPIFNOTZERO, store(INT64_MIN), false},
    };
    gc_protect(&cases[sizeof(cases) / sizeof(*cases) - 1].value);
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        unsigned opcodes[] = {cases[i].branch_if, cases[i].branch_unless};
        for (unsigned j = 0; j < sizeof(opcodes) / sizeof(*opcodes); j++) {
            code_object *code = code_new();
            ASSERT(code != NULL);
            unsigned input = code_add_const(code, cases[i].value);
            unsigned yes = code_add_const(code, ctx.atom_true);
            unsigned no = code_add_const(code, ctx.atom_false);
            const unsigned words[] = {
                OP_CONST, input, opcodes[j], 7,
                OP_CONST, no, OP_HALT, OP_CONST, yes, OP_HALT,
            };
            for (unsigned k = 0; k < sizeof(words) / sizeof(*words); k++)
                code_emit(code, words[k]);

            vm_state vm;
            vm_init(&vm);
            bool taken = j == 0 ? cases[i].test_result : !cases[i].test_result;
            ASSERT_EQ(vm_run(&vm, code, empty_environment()),
                      taken ? ctx.atom_true : ctx.atom_false);
            ASSERT_EQ(vm.sp, 1);
            vm_free(&vm);
            code_free(code);
        }
    }
    PASS();
}

TEST(vm_conditional_jumps_do_not_branch_on_underflow)
{
    const unsigned opcodes[] = {OP_JUMPIF, OP_JUMPIFNOT, OP_JUMPIFNULL,
                                OP_JUMPIFNOTNULL, OP_JUMPIFZERO,
                                OP_JUMPIFNOTZERO};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, opcodes[i]);
        code_emit(code, 3);
        code_emit(code, OP_HALT);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned ip = vm.ip;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
        ASSERT_EQ(ip, 2);
    }
    PASS();
}

TEST(vm_unary_operations_do_not_produce_a_value_on_underflow)
{
    const unsigned opcodes[] = {
        OP_NULLP, OP_PAIRP, OP_ADD1, OP_SUB1, OP_ZEROP, OP_NOT, OP_SYMBOLP,
        OP_NUMBERP, OP_STRINGP, OP_VECTORP, OP_BOOLEANP, OP_LISTP,
        OP_INTEGERP, OP_ABS, OP_CALLCC, OP_DEFSYNTAX,
    };
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, opcodes[i]);
        if (opcodes[i] == OP_DEFSYNTAX)
            code_emit(code, (unsigned)intern("vm-underflow-transformer"));
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned stack_size = vm.sp;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack underflow");
        ASSERT_EQ(stack_size, 0);
    }
    PASS();
}

TEST(vm_type_predicates_replace_the_operand)
{
    GC_GUARD;
    unsigned pair = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&pair);
    unsigned str = make_string_copy("test");
    gc_protect(&str);
    unsigned vec = make_vector(0, 0);
    gc_protect(&vec);
    unsigned integer = store(7);
    gc_protect(&integer);
    unsigned fraction = store_inexact(1.5);
    gc_protect(&fraction);

    const struct {
        unsigned op, operand;
        bool expected;
    } cases[] = {
        {OP_NULLP, 0, true}, {OP_NULLP, pair, false},
        {OP_PAIRP, pair, true}, {OP_PAIRP, 0, false},
        {OP_NOT, ctx.atom_false, true}, {OP_NOT, 0, false},
        {OP_SYMBOLP, ctx.atom_true, false},
        {OP_NUMBERP, integer, true}, {OP_NUMBERP, fraction, true},
        {OP_NUMBERP, 0, false},
        {OP_STRINGP, str, true}, {OP_STRINGP, vec, false},
        {OP_VECTORP, vec, true}, {OP_VECTORP, str, false},
        {OP_BOOLEANP, ctx.atom_true, true}, {OP_BOOLEANP, 0, false},
        {OP_LISTP, pair, true}, {OP_LISTP, integer, false},
        {OP_INTEGERP, integer, true}, {OP_INTEGERP, fraction, false},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_false));
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, cases[i].operand));
        code_emit(code, cases[i].op);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT_EQ(result, cases[i].expected ? ctx.atom_true : ctx.atom_false);
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[0], ctx.atom_false);
        ASSERT_EQ(vm.stack[1], result);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_run_clears_letrec_state_after_a_failed_run)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_LETREC_MARK);
    code_emit(code, 1);
    code_emit(code, OP_POP);
    code_emit(code, OP_HALT);
    code_object *next = code_new();
    ASSERT(next != NULL);
    code_emit(next, OP_LETREC_DONE);
    code_emit(next, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
    ASSERT_EQ(vm.letrec_depth, 1);
    unsigned result = vm_run(&vm, next, env);
    vm_free(&vm);
    code_free(next);
    code_free(code);

    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: letrec initialization stack underflow");
    PASS();
}

TEST(vm_load_does_not_enter_the_driver_on_stack_overflow)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    unsigned path = code_add_const(code, make_string_copy("/dev/null"));
    const unsigned words[] = {
        OP_RESERVE_LOCALS, VM_MAX_STACK_SIZE - 1,
        OP_CONST, path, OP_PRIM, PLOAD, 1, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE - 1);
    ASSERT_EQ(vm.fp, 0);
    ASSERT(vm.code == code);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_load_driver_completion_preserves_the_stack_prefix)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, ctx.atom_true));
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, 0));
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(42)));
    code_emit(code, OP_LOAD_STEP);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(deep_equal(result, MAKE_FIXNUM(42)));
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], ctx.atom_true);
    ASSERT_EQ(vm.stack[1], MAKE_FIXNUM(42));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_load_driver_rejects_a_non_list_pending_form_value)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code_emit(code, OP_LOAD_STEP);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    vm_push(&vm, ctx.atom_false);
    vm_push(&vm, MAKE_FIXNUM(42));
    unsigned result = vm_run(&vm, code, empty_environment());
    unsigned size = vm.sp;
    unsigned pending = size ? vm.stack[0] : 0;
    unsigned last = size > 1 ? vm.stack[1] : 0;
    vm_free(&vm);
    code_free(code);

    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: load: corrupt driver state");
    ASSERT_EQ(size, 2);
    ASSERT_EQ(pending, ctx.atom_false);
    ASSERT_EQ(last, MAKE_FIXNUM(42));
    PASS();
}

TEST(vm_arithmetic_reuses_the_freed_stack_slot)
{
    const struct {
        unsigned op;
        int64_t left, right, expected;
    } cases[] = {
        {OP_ADD1, FIXNUM_MAX, 0, (int64_t)FIXNUM_MAX + 1},
        {OP_ADD1, -1, 0, 0},
        {OP_SUB1, FIXNUM_MIN, 0, (int64_t)FIXNUM_MIN - 1},
        {OP_SUB1, 1, 0, 0},
        {OP_ABS, FIXNUM_MIN, 0, -(int64_t)FIXNUM_MIN},
        {OP_ABS, FIXNUM_MIN + 1, 0, FIXNUM_MAX},
        {OP_ABS, FIXNUM_MAX, 0, FIXNUM_MAX},
        {OP_ABS, 0, 0, 0},
        {OP_ABS, INT64_MAX, 0, INT64_MAX},
        {OP_ABS, -INT64_MAX, 0, INT64_MAX},
        {OP_ADD, FIXNUM_MAX, 1, (int64_t)FIXNUM_MAX + 1},
        {OP_SUB, FIXNUM_MIN, 1, (int64_t)FIXNUM_MIN - 1},
        {OP_MUL, FIXNUM_MAX, 2, (int64_t)FIXNUM_MAX * 2},
        {OP_DIV, FIXNUM_MIN, -1, -(int64_t)FIXNUM_MIN},
        {OP_MOD, 8, -3, -1},
        {OP_MOD, -8, 3, 1},
        {OP_ADD, INT64_MIN, 1, INT64_MIN + 1},
        {OP_ADD, (int64_t)FIXNUM_MAX + 1, -1, FIXNUM_MAX},
        {OP_ADD, 1, (int64_t)FIXNUM_MIN - 1, FIXNUM_MIN},
        {OP_SUB, INT64_MAX, 1, INT64_MAX - 1},
        {OP_SUB, (int64_t)FIXNUM_MAX + 1, 1, FIXNUM_MAX},
        {OP_SUB, -2, (int64_t)FIXNUM_MIN - 1, FIXNUM_MAX},
        {OP_MUL, INT64_MIN, 1, INT64_MIN},
        {OP_MUL, (int64_t)FIXNUM_MAX + 1, -1, FIXNUM_MIN},
        {OP_MUL, 0, INT64_MAX, 0},
        {OP_DIV, INT64_MIN, 2, INT64_MIN / 2},
        {OP_DIV, (int64_t)FIXNUM_MAX + 1, 2, ((int64_t)FIXNUM_MAX + 1) / 2},
        {OP_DIV, 0, INT64_MIN, 0},
        {OP_MOD, INT64_MAX, -3, -2},
        {OP_MOD, INT64_MIN, -1, 0},
        {OP_MOD, 1, INT64_MIN, INT64_MIN + 1},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_true));
        code_emit(code, OP_CONST);
        unsigned left = code_add_const(code, store(cases[i].left));
        code_emit(code, left);
        unsigned op = cases[i].op;
        if (op != OP_ADD1 && op != OP_SUB1 && op != OP_ABS) {
            code_emit(code, OP_CONST);
            code_emit(code, code_add_const(code, store(cases[i].right)));
        }
        code_emit(code, op);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        for (unsigned run = 0; run < 2; run++) {
            unsigned result = vm_run(&vm, code, empty_environment());
            ASSERT(IS_NUM(result));
            ASSERT_EQ(CELL_ID(result), cases[i].expected);
            ASSERT_EQ(vm.sp, 2);
            ASSERT_EQ(vm.stack[0], ctx.atom_true);
            if (op == OP_ABS && cases[i].left == INT64_MAX)
                ASSERT_EQ(result, code->constants[left]);
            if ((op == OP_ADD || op == OP_SUB || op == OP_MUL ||
                 op == OP_DIV || op == OP_MOD) &&
                FITS_FIXNUM(cases[i].expected))
                ASSERT_EQ(vm.stack[1], MAKE_FIXNUM(cases[i].expected));
        }
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_abs_of_a_boxed_negative_integer_feeds_fixnum_arithmetic)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned one = code_add_const(code, store(1));
    unsigned three = code_add_const(code, store(3));
    const unsigned words[] = {
        OP_CONST, one, OP_CONST, three, OP_PRIM, PMINUS, 2,
        OP_ABS, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(deep_equal(result, MAKE_FIXNUM(2)));
    ASSERT_EQ(vm.stack[vm.sp - 1], MAKE_FIXNUM(2)); // unboxed
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_abs_promotes_the_smallest_boxed_integer)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, ctx.atom_true));
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(INT64_MIN)));
    code_emit(code, OP_ABS);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(IS_BIGNUM(result));
    bignum *expected = bn_from_int(INT64_MIN);
    ASSERT(expected != NULL);
    bn_neg_ip(expected);
    ASSERT_EQ(bn_cmp(get_bignum(result), expected), 0);
    bn_free(expected);
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], ctx.atom_true);
    ASSERT_EQ(vm.stack[1], result);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_fused_comparison_branches_preserve_operand_order)
{
    const struct {
        unsigned op;
        bool expected;
    } cases[] = {
        {OP_LT_JUMPIFNOT, true}, {OP_GT_JUMPIFNOT, false},
        {OP_LE_JUMPIFNOT, true}, {OP_GE_JUMPIFNOT, false},
        {OP_NUMEQ_JUMPIFNOT, false},
    };
    const int64_t left_values[] = {FIXNUM_MIN, 1, FIXNUM_MAX, INT64_MIN};
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        for (unsigned j = 0; j < sizeof(left_values) / sizeof(*left_values); j++) {
            code_object *code = code_new();
            ASSERT(code != NULL);
            unsigned left = code_add_const(code, store(left_values[j]));
            unsigned right = code_add_const(code, store(2));
            unsigned yes = code_add_const(code, ctx.atom_true);
            unsigned no = code_add_const(code, ctx.atom_false);
            const unsigned words[] = {
                OP_CONST, left, OP_CONST, right, cases[i].op, 9,
                OP_CONST, yes, OP_HALT, OP_CONST, no, OP_HALT,
            };
            for (unsigned k = 0; k < sizeof(words) / sizeof(*words); k++)
                code_emit(code, words[k]);

            vm_state vm;
            vm_init(&vm);
            unsigned result = vm_run(&vm, code, empty_environment());
            bool expected = cases[i].expected;
            if (left_values[j] > 2 && cases[i].op != OP_NUMEQ_JUMPIFNOT)
                expected = !expected;
            ASSERT_EQ(result, expected ? ctx.atom_true : ctx.atom_false);
            ASSERT_EQ(vm.sp, 1);
            vm_free(&vm);
            code_free(code);
        }
    }
    PASS();
}

TEST(vm_comparisons_reuse_the_freed_stack_slot)
{
    const struct {
        unsigned op;
        int64_t left, right;
        bool expected;
    } cases[] = {
        {OP_ZEROP, 0, 0, true}, {OP_ZEROP, -3, 0, false},
        {OP_ZEROP, INT64_MIN, 0, false}, {OP_ZEROP, INT64_MAX, 0, false},
        {OP_LT, -3, 2, true}, {OP_LT, 2, -3, false},
        {OP_GT, 2, -3, true}, {OP_GT, -3, 2, false},
        {OP_LE, -3, -3, true}, {OP_LE, 2, -3, false},
        {OP_GE, -3, -3, true}, {OP_GE, -3, 2, false},
        {OP_NUMEQ, -3, -3, true}, {OP_NUMEQ, -3, 2, false},
        {OP_EQ, -3, -3, true}, {OP_EQ, -3, 2, false},
        {OP_EQ, INT64_MAX, INT64_MAX, true}, {OP_EQ, INT64_MAX, -3, false},
        {OP_LT, INT64_MIN, -3, true},
        {OP_GT, -3, INT64_MAX, false},
        {OP_LE, INT64_MAX, INT64_MAX, true},
        {OP_GE, INT64_MIN, -3, false},
        {OP_GE, -3, INT64_MIN, true},
        {OP_LE, -3, INT64_MAX, true},
        {OP_NUMEQ, INT64_MIN, INT64_MIN, true},
        {OP_NUMEQ, INT64_MIN, 2, false},
        {OP_NUMEQ, 2, INT64_MAX, false},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_true));
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, store(cases[i].left)));
        if (cases[i].op != OP_ZEROP) {
            code_emit(code, OP_CONST);
            code_emit(code, code_add_const(code, store(cases[i].right)));
        }
        code_emit(code, cases[i].op);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT_EQ(result, cases[i].expected ? ctx.atom_true : ctx.atom_false);
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[0], ctx.atom_true);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_result_only_operations_check_stack_space_before_allocating)
{
    const struct {
        unsigned opcode, primitive;
    } cases[] = {
        {OP_PRIM, PVALUES}, {OP_PRIM, PVECTOR}, {OP_PRIM, PVECAPPEND},
        {OP_PUSHCONT, 0},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code->use_locals = true;
        code_emit(code, OP_RESERVE_LOCALS);
        code_emit(code, VM_MAX_STACK_SIZE);
        code_emit(code, cases[i].opcode);
        if (cases[i].opcode == OP_PRIM) {
            code_emit(code, cases[i].primitive);
            code_emit(code, 0);
        }
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned env = empty_environment();
        unsigned nursery = ctx.nursery_ptr;
        ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
        ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE);
        ASSERT_EQ(ctx.nursery_ptr, nursery);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_vector_construction_reuses_nonempty_argument_slots)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned one = code_add_const(code, store(1));
    unsigned two = code_add_const(code, store(2));
    const unsigned words[] = {
        OP_PRIM, PVECTOR, 0,
        OP_CONST, one, OP_PRIM, PVECTOR, 1,
        OP_CONST, two, OP_PRIM, PVECTOR, 1,
        OP_PRIM, PVECAPPEND, 2,
        OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(vm.sp, 2);
    ASSERT(IS_VECTOR(vm.stack[0]));
    ASSERT_EQ(vector_len(vm.stack[0]), 0);
    ASSERT_EQ(vm.stack[1], result);
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 2);
    ASSERT(deep_equal(vector_data_ptr(result)[0], MAKE_FIXNUM(1)));
    ASSERT(deep_equal(vector_data_ptr(result)[1], MAKE_FIXNUM(2)));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_vector_length_feeds_fixnum_arithmetic)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned vec = code_add_const(code, make_vector(2, 0));
    const unsigned words[] = {OP_CONST, vec, OP_VECTORLEN, OP_HALT};
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(IS_NUM(result));
    ASSERT_EQ(CELL_ID(result), 2);
    ASSERT_EQ(vm.stack[vm.sp - 1], MAKE_FIXNUM(2)); // unboxed
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_vector_access_reuses_the_operand_slots)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned sentinel = code_add_const(code, ctx.atom_true);
    unsigned vec = code_add_const(code, make_vector(2, 0));
    unsigned index = code_add_const(code, store(1));
    unsigned value = code_add_const(code, store(42));
    const unsigned words[] = {
        OP_CONST, sentinel,
        OP_CONST, vec, OP_CONST, index, OP_CONST, value, OP_VECTORSET,
        OP_CONST, vec, OP_CONST, index, OP_VECTORREF,
        OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(IS_NUM(result));
    ASSERT_EQ(CELL_ID(result), 42);
    ASSERT_EQ(vm.sp, 3);
    ASSERT_EQ(vm.stack[0], ctx.atom_true);
    ASSERT_EQ(vm.stack[1], CELL_UNSPECIFIC);
    ASSERT(deep_equal(vm.stack[2], result));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_list_construction_reuses_nonempty_argument_slots)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned one = code_add_const(code, store(1));
    unsigned two = code_add_const(code, store(2));
    const unsigned words[] = {
        OP_LISTN, 0,
        OP_CONST, one, OP_CONST, two, OP_LIST2,
        OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], 0);
    ASSERT_EQ(vm.stack[1], result);
    ASSERT(IS_PAIR(result));
    ASSERT(IS_PAIR(cdr(result)));
    ASSERT(deep_equal(car(result), MAKE_FIXNUM(1)));
    ASSERT(deep_equal(cadr(result), MAKE_FIXNUM(2)));
    ASSERT_EQ(cddr(result), 0);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_list_primitive_results_reuse_the_argument_slots)
{
    GC_GUARD;
    unsigned items[] = {MAKE_FIXNUM(1), MAKE_FIXNUM(2)};
    unsigned list = make_list_from_argv(2, items);
    gc_protect(&list);
    const unsigned opcodes[] = {OP_LENGTH, OP_REVERSE, OP_APPEND};

    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_true));
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, list));
        if (opcodes[i] == OP_APPEND) {
            code_emit(code, OP_CONST);
            code_emit(code, code_add_const(code, store(3)));
        }
        code_emit(code, opcodes[i]);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[0], ctx.atom_true);
        ASSERT(deep_equal(vm.stack[1], result));
        if (opcodes[i] == OP_LENGTH) {
            ASSERT(deep_equal(result, MAKE_FIXNUM(2)));
            ASSERT_EQ(vm.stack[1], MAKE_FIXNUM(2)); // unboxed
        } else {
            ASSERT(IS_PAIR(result));
            ASSERT(IS_PAIR(cdr(result)));
            ASSERT(deep_equal(car(result),
                              items[opcodes[i] == OP_REVERSE ? 1 : 0]));
            ASSERT(deep_equal(cadr(result),
                              items[opcodes[i] == OP_REVERSE ? 0 : 1]));
            ASSERT(deep_equal(cddr(result),
                              opcodes[i] == OP_APPEND ? MAKE_FIXNUM(3) : 0));
        }
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_mixed_operands_keep_their_order)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned left = code_add_const(code, store_inexact(9.5));
    unsigned right = code_add_const(code, store(2));
    code_emit(code, OP_CONST);
    code_emit(code, left);
    code_emit(code, OP_CONST);
    code_emit(code, right);
    code_emit(code, OP_SUB);
    code_emit(code, OP_CONST);
    code_emit(code, right);
    code_emit(code, OP_LT_JUMPIFNOT);
    code_emit(code, 10); // 7.5 < 2 is false, so skip POP.
    code_emit(code, OP_POP);
    code_emit(code, OP_CONST);
    code_emit(code, right);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    ASSERT_EQ(result, store(2));
    code_free(code);
    PASS();
}

TEST(vm_callcc_captures_the_stack_without_its_procedure_operand)
{
    for (unsigned first_class = 0; first_class < 2; first_class++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, ctx.atom_true));
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, mk_primop(PVALUES)));
        if (first_class) {
            code_emit(code, OP_CONST);
            code_emit(code, code_add_const(code, mk_primop(PCALLCC)));
            code_emit(code, OP_CALL);
            code_emit(code, 1);
        } else {
            code_emit(code, OP_CALLCC);
        }
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        ASSERT(IS_CELL(result));
        ASSERT_EQ(CELL_TYPE(result), BT_VMCONT);
        vm_continuation *cont = CELL_PTR(result);
        ASSERT_EQ(cont->sp, 1);
        ASSERT_EQ(cont->stack[0], ctx.atom_true);
        ASSERT_EQ(vm.sp, 2);
        ASSERT_EQ(vm.stack[1], result);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_regular_primitive_calls_preserve_the_stack_prefix)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned plus = code_add_const(code, mk_primop(PPLUS));
    unsigned two = code_add_const(code, store(2));
    unsigned five = code_add_const(code, store(5));
    const unsigned words[] = {
        OP_PRIM, PPLUS, 0,
        OP_CONST, two, OP_CONST, five, OP_PRIM, PPLUS, 2,
        OP_CONST, two, OP_CONST, five, OP_CONST, plus, OP_CALL, 2,
        OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(vm.sp, 3);
    ASSERT(deep_equal(vm.stack[0], MAKE_FIXNUM(0)));
    ASSERT(deep_equal(vm.stack[1], MAKE_FIXNUM(7)));
    ASSERT(deep_equal(result, MAKE_FIXNUM(7)));
    ASSERT_EQ(vm.stack[2], result);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_audited_primitives_receive_unboxed_fixnums)
{
    // values returns its argument unchanged, so the result shows whether the
    // engine boxed a tagged fixnum before the primitive saw it.
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned arg = code_add_const(code, MAKE_FIXNUM(17));
    unsigned values = code_add_const(code, mk_primop(PVALUES));
    const unsigned words[] = {
        OP_CONST, arg, OP_PRIM, PVALUES, 1,
        OP_CONST, arg, OP_CONST, values, OP_CALL, 1,
        OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(vm.sp, 2);
    ASSERT(IS_FIXNUM(vm.stack[0]));
    ASSERT_EQ(FIXNUM_VALUE(vm.stack[0]), 17);
    ASSERT(IS_FIXNUM(vm.stack[1]));
    ASSERT_EQ(FIXNUM_VALUE(vm.stack[1]), 17);
    // vm_dispatch boxes only its final return value.
    ASSERT(deep_equal(result, MAKE_FIXNUM(17)));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_first_class_list_keeps_fixnums_unboxed)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned arg = code_add_const(code, MAKE_FIXNUM(17));
    unsigned list = code_add_const(code, mk_primop(PLIST));
    const unsigned words[] = {
        OP_CONST, arg, OP_CONST, list, OP_CALL, 1, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT(IS_FIXNUM(car(result)));
    ASSERT_EQ(FIXNUM_VALUE(car(result)), 17);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_apply_preserves_operands_if_argument_expansion_overflows)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    unsigned proc = code_add_const(code, mk_primop(PPLUS));
    unsigned one = code_add_const(code, store(1));
    unsigned items[] = {MAKE_FIXNUM(1), MAKE_FIXNUM(1), MAKE_FIXNUM(1)};
    unsigned list = code_add_const(code, make_list_from_argv(3, items));
    const unsigned words[] = {
        OP_RESERVE_LOCALS, VM_MAX_STACK_SIZE - 3,
        OP_CONST, proc, OP_CONST, one, OP_CONST, list,
        OP_PRIM, PAPPLY, 3, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE);
    ASSERT_EQ(vm.stack[vm.sp - 3], code->constants[proc]);
    ASSERT(deep_equal(vm.stack[vm.sp - 2], MAKE_FIXNUM(1)));
    ASSERT_EQ(list_length(vm.stack[vm.sp - 1]), 3);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_primitive_stack_underflow)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_PRIM);
    code_emit(code, PPLUS);
    code_emit(code, 1);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_set_and_set_void_preserve_stack_effects)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned name = atom_from_string("vm-set-test");
    gc_protect(&name);
    ASSERT(defvar(name, ctx.atom_false, env) != TOK_ERROR);
    unsigned sym = (unsigned)CELL_ID(name);

    // Two copies: each runs in one top-level environment, as compiled code
    // does, so the set! caches (vm.c, ic_set) are never asked to tell two
    // unrelated environments apart.
    code_object *codes[2];
    for (unsigned c = 0; c < 2; c++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        unsigned first = code_add_const(code, store(17));
        unsigned second = code_add_const(code, store(42));
        const unsigned words[] = {
            OP_CONST, first, OP_SET, sym, 0xFFFFFFFF, 0xFFFFFFFF,
            OP_CONST, second, OP_SET_VOID, sym, 0xFFFFFFFF, 0xFFFFFFFF,
            OP_HALT,
        };
        for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
            code_emit(code, words[i]);
        codes[c] = code;
    }

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, codes[0], env);
    ASSERT_EQ(vm.sp, 1);
    ASSERT_EQ(result, ctx.atom_false); // set! returns the previous value
    ASSERT(deep_equal(lookup(sym, env), MAKE_FIXNUM(42)));
    ASSERT_EQ(vm_run(&vm, codes[1], empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: Unbound variable: vm-set-test");
    ASSERT_EQ(vm.sp, 0);
    vm_free(&vm);
    code_free(codes[0]);
    code_free(codes[1]);
    PASS();
}

TEST(vm_stack_underflow_does_not_mutate_environment)
{
    unsigned env = empty_environment();
    unsigned existing = atom_from_string("underflow-existing");
    unsigned new_name = atom_from_string("underflow-new");
    defvar(existing, store(17), env);

    code_object *set_code = code_new();
    ASSERT(set_code != NULL);
    code_emit(set_code, OP_SET);
    code_emit(set_code, (unsigned)CELL_ID(existing));
    code_emit(set_code, 0xFFFFFFFF);
    code_emit(set_code, 0xFFFFFFFF);
    code_emit(set_code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, set_code, env), TOK_ERROR);
    vm_free(&vm);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(existing), env)), 17);
    code_free(set_code);

    code_object *define_code = code_new();
    ASSERT(define_code != NULL);
    code_emit(define_code, OP_DEFINE);
    code_emit(define_code, (unsigned)CELL_ID(new_name));
    code_emit(define_code, OP_HALT);

    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, define_code, env), TOK_ERROR);
    vm_free(&vm);
    ASSERT_EQ(lookup(CELL_ID(new_name), env), TOK_ERROR);
    code_free(define_code);
    PASS();
}

TEST(vm_trmc_instructions_preserve_the_stack_when_the_operand_is_missing)
{
    const struct {
        unsigned op, mode;
    } cases[] = {
        {OP_TRMC_PUSH, TRMC_MODE_FOLD},
        {OP_TRMC_APPEND, TRMC_MODE_HOLE},
        {OP_TRMC_SPLICE, TRMC_MODE_HOLE},
        {OP_RETURN_LOCALS, TRMC_MODE_FOLD},
        {OP_RETURN_LOCALS, TRMC_MODE_HOLE},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code->use_locals = true;
        unsigned op = cases[i].op;
        code->trmc_mode = cases[i].mode;
        code->trmc_slot = 0;
        code_emit(code, OP_TRMC_INIT);
        code_emit(code, op);
        if (op == OP_TRMC_PUSH)
            code_emit(code, code_add_const(code, atom_from_string("+")));
        if (op == OP_RETURN_LOCALS)
            code_emit(code, 0);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: local slot out of bounds");
        ASSERT_EQ(vm.sp, cases[i].mode == TRMC_MODE_FOLD ? 1 : 2);
        for (unsigned j = 0; j < vm.sp; j++)
            ASSERT_EQ(vm.stack[j], 0);
        vm_free(&vm);
        code_free(code);
    }
    PASS();
}

TEST(vm_trmc_replay_preserves_pending_work_on_stack_overflow)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned name = atom_from_string("vm-trmc-add");
    gc_protect(&name);
    unsigned plus = mk_primop(PPLUS);
    ASSERT(defvar(name, plus, env) != TOK_ERROR);

    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code->trmc_mode = TRMC_MODE_FOLD;
    unsigned op = code_add_const(code, name);
    unsigned one = code_add_const(code, store(1));
    unsigned two = code_add_const(code, store(2));
    const unsigned words[] = {
        OP_TRMC_INIT, OP_CONST, one, OP_TRMC_PUSH, op,
        OP_RESERVE_LOCALS, VM_MAX_STACK_SIZE - 2,
        OP_CONST, two, OP_RETURN_LOCALS, 0,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE);
    ASSERT(IS_PAIR(vm.stack[0]));
    ASSERT_EQ(vm.stack[vm.sp - 1], MAKE_FIXNUM(2));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_trmc_init_reserves_both_accumulator_slots_before_writing)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code->trmc_mode = TRMC_MODE_HOLE;
    code_emit(code, OP_RESERVE_LOCALS);
    code_emit(code, VM_MAX_STACK_SIZE - 1);
    code_emit(code, OP_TRMC_INIT);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE - 1);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_reserve_locals_clears_slots_without_overwriting_existing_values)
{
    const unsigned count = 3000;
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code_emit(code, OP_RESERVE_LOCALS);
    code_emit(code, count);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    for (unsigned i = 0; i < vm.stack_cap; i++)
        vm.stack[i] = MAKE_FIXNUM(42);
    vm.sp = 1;

    ASSERT_EQ(vm_run(&vm, code, empty_environment()), 0);
    ASSERT_EQ(vm.sp, count + 1);
    ASSERT_EQ(vm.stack[0], MAKE_FIXNUM(42));
    for (unsigned i = 1; i < vm.sp; i++)
        ASSERT_EQ(vm.stack[i], 0);

    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_run_rejects_local_get_out_of_bounds)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_LOCAL_GET);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_fixed_local_reads_select_the_expected_slot)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    const unsigned opcodes[] = {OP_LOCAL_GET0, OP_LOCAL_GET1,
                                OP_LOCAL_GET2, OP_LOCAL_GET3};
    for (unsigned slot = 0; slot < sizeof(opcodes) / sizeof(*opcodes); slot++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code->use_locals = true;
        code_emit(code, opcodes[slot]);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        for (unsigned i = 0; i <= slot; i++)
            vm_push(&vm, MAKE_FIXNUM(42 + i));
        unsigned result = vm_run(&vm, code, env);
        vm_free(&vm);
        ASSERT_EQ(result, store(42 + slot));

        vm_init(&vm);
        ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
        vm_free(&vm);
        code_free(code);
        ASSERT_STR_EQ(ctx.last_error, "VM error: local slot out of bounds");
    }
    PASS();
}

TEST(vm_local_set_rejects_the_operand_slot_as_a_destination)
{
    const unsigned opcodes[] = {OP_LOCAL_SET, OP_LOCAL_SET_VOID};
    for (unsigned i = 0; i < sizeof(opcodes) / sizeof(*opcodes); i++) {
        code_object *code = code_new();
        ASSERT(code != NULL);
        code_emit(code, OP_CONST);
        code_emit(code, code_add_const(code, store(42)));
        code_emit(code, opcodes[i]);
        code_emit(code, 0);
        code_emit(code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        unsigned result = vm_run(&vm, code, empty_environment());
        unsigned size = vm.sp;
        unsigned operand = size ? vm.stack[0] : 0;
        vm_free(&vm);
        code_free(code);

        ASSERT_EQ(result, TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "VM error: local slot out of bounds");
        ASSERT_EQ(size, 1);
        ASSERT_EQ(operand, MAKE_FIXNUM(42));
    }
    PASS();
}

TEST(vm_run_rejects_local_set_out_of_bounds)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value_idx = code_add_const(code, store(1));
    code_emit(code, OP_CONST);
    code_emit(code, value_idx);
    code_emit(code, OP_LOCAL_SET);
    code_emit(code, 1);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

#define TEST_IC_UNCACHED 0xFFFFFFFF

static code_object *make_test_lookup_code(int64_t sym_id, unsigned depth,
                                          unsigned offset)
{
    code_object *code = code_new();
    if (!code)
        return NULL;
    code_emit(code, OP_LOOKUP);
    code_emit(code, (unsigned)sym_id);
    code_emit(code, depth);
    code_emit(code, offset);
    code_emit(code, OP_HALT);
    return code;
}

static unsigned run_unary_opcode_on_const(unsigned opcode, unsigned value)
{
    code_object *code = code_new();
    if (!code)
        return TOK_ERROR;
    unsigned idx = code_add_const(code, value);
    code_emit(code, OP_CONST);
    code_emit(code, idx);
    code_emit(code, opcode);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    vm_free(&vm);
    code_free(code);
    return result;
}

TEST(vm_zero_tests_a_rational_numerator_after_validating_the_denominator)
{
    GC_GUARD;
    unsigned numerator = store(0);
    gc_protect(&numerator);
    unsigned denominator = store(3);
    gc_protect(&denominator);
    unsigned rational = alloc();
    gc_protect(&rational);
    CELL_TYPE(rational) = BT_RATIONAL;
    CELL_CAR(rational) = numerator;
    CELL_CDR(rational) = denominator;
    ASSERT_EQ(run_unary_opcode_on_const(OP_ZEROP, rational), ctx.atom_true);

    cell_set_car(rational, denominator);
    ASSERT_EQ(run_unary_opcode_on_const(OP_ZEROP, rational), ctx.atom_false);

    cell_set_cdr(rational, numerator);
    ASSERT_EQ(run_unary_opcode_on_const(OP_ZEROP, rational), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error,
                  "VM error: The object [invalid-number], passed as the first "
                  "argument to integer-equal?, is not the correct type.");
    PASS();
}

TEST(vm_unary_numeric_ops_reject_malformed_bignum)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_BIGNUM;
    CELL_PTR(bad) = NULL;

    unsigned opcodes[] = {OP_ADD1, OP_SUB1, OP_ABS};
    for (size_t i = 0; i < sizeof(opcodes) / sizeof(opcodes[0]); i++) {
        ASSERT_EQ(run_unary_opcode_on_const(opcodes[i], bad), TOK_ERROR);
    }
    CELL_PTR(bad) = (void *)(uintptr_t)1;
    for (size_t i = 0; i < sizeof(opcodes) / sizeof(opcodes[0]); i++) {
        ASSERT_EQ(run_unary_opcode_on_const(opcodes[i], bad), TOK_ERROR);
    }
    PASS();
}

TEST(vm_vector_ops_reject_malformed_payload)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_VECTOR;
    CELL_PTR(bad) = NULL;

    ASSERT_EQ(run_unary_opcode_on_const(OP_VECTORLEN, bad), TOK_ERROR);

    code_object *ref_code = code_new();
    ASSERT(ref_code != NULL);
    unsigned bad_idx = code_add_const(ref_code, bad);
    unsigned zero_idx = code_add_const(ref_code, store(0));
    code_emit(ref_code, OP_CONST);
    code_emit(ref_code, bad_idx);
    code_emit(ref_code, OP_CONST);
    code_emit(ref_code, zero_idx);
    code_emit(ref_code, OP_VECTORREF);
    code_emit(ref_code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, ref_code, empty_environment());
    vm_free(&vm);
    code_free(ref_code);
    ASSERT_EQ(result, TOK_ERROR);

    code_object *set_code = code_new();
    ASSERT(set_code != NULL);
    bad_idx = code_add_const(set_code, bad);
    zero_idx = code_add_const(set_code, store(0));
    unsigned value_idx = code_add_const(set_code, store(1));
    code_emit(set_code, OP_CONST);
    code_emit(set_code, bad_idx);
    code_emit(set_code, OP_CONST);
    code_emit(set_code, zero_idx);
    code_emit(set_code, OP_CONST);
    code_emit(set_code, value_idx);
    code_emit(set_code, OP_VECTORSET);
    code_emit(set_code, OP_HALT);

    vm_init(&vm);
    result = vm_run(&vm, set_code, empty_environment());
    vm_free(&vm);
    code_free(set_code);
    ASSERT_EQ(result, TOK_ERROR);

    PASS();
}

TEST(vm_lookup_rejects_malformed_environment)
{
    unsigned sym = atom_from_string("malformed-env-var");
    code_object *code =
        make_test_lookup_code(CELL_ID(sym), TEST_IC_UNCACHED,
                              TEST_IC_UNCACHED);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, store(1));
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_lookup_rejects_malformed_frame)
{
    unsigned sym = atom_from_string("malformed-frame-var");
    code_object *code =
        make_test_lookup_code(CELL_ID(sym), TEST_IC_UNCACHED,
                              TEST_IC_UNCACHED);
    unsigned env = alloc_cons(store(1), 0);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_lookup_rejects_malformed_frame_variables)
{
    unsigned sym = atom_from_string("malformed-vars-var");
    code_object *code =
        make_test_lookup_code(CELL_ID(sym), TEST_IC_UNCACHED,
                              TEST_IC_UNCACHED);
    unsigned frame = alloc_cons(store(1), 0);
    unsigned env = alloc_cons(frame, 0);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_lookup_ignores_stale_cached_depth)
{
    unsigned env = empty_environment();
    unsigned sym = atom_from_string("stale-depth-var");
    unsigned val = store(42);
    defvar(sym, val, env);
    code_object *code = make_test_lookup_code(CELL_ID(sym), 99, 0);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);

    ASSERT(result != TOK_ERROR);
    ASSERT_EQ(CELL_ID(result), 42);
    code_free(code);
    PASS();
}

TEST(vm_lookup_ignores_stale_cached_offset)
{
    unsigned env = empty_environment();
    unsigned sym = atom_from_string("stale-offset-var");
    unsigned val = store(43);
    defvar(sym, val, env);
    code_object *code = make_test_lookup_code(CELL_ID(sym), 0, 99);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);

    ASSERT(result != TOK_ERROR);
    ASSERT_EQ(CELL_ID(result), 43);
    code_free(code);
    PASS();
}

// The inline cache (vm.c, ic_lookup) remembers where a lookup instruction
// last found its binding and trusts that while env_binding_stamp() is
// unchanged. The tests below run one lookup instruction against several
// environments shaped the way activations of one piece of code are - the
// same frames, differing only in what internal defines added to them - and
// change bindings between runs, so each reuse of a cache entry is checked
// against the answer a full lookup gives.

static unsigned run_test_lookup(code_object *code, unsigned env)
{
    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);
    return result;
}

static int64_t test_lookup_int(code_object *code, unsigned env)
{
    unsigned result = run_test_lookup(code, env);
    if (result == TOK_ERROR)
        return -1;
    if (IS_FIXNUM(result))
        return FIXNUM_VALUE(result);
    return IS_CELL(result) && CELL_TYPE(result) == BT_NUM ? CELL_ID(result)
                                                         : -2;
}

// A new activation frame binding var to val, in front of env.
static unsigned push_test_frame(unsigned var, unsigned val, unsigned env)
{
    GC_GUARD;
    gc_protect(&var);
    gc_protect(&val);
    gc_protect(&env);
    unsigned vars = alloc_cons(var, 0);
    gc_protect(&vars);
    unsigned vals = alloc_cons(val, 0);
    gc_protect(&vals);
    unsigned frame = alloc_cons(vars, vals);
    gc_protect(&frame);
    return alloc_cons(frame, env);
}

TEST(defvar_alias_to_own_cell_preserves_value)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned name = atom_from_string("self-alias-unit");
    gc_protect(&name);
    ASSERT(defvar(name, MAKE_FIXNUM(42), env) != TOK_ERROR);
    unsigned cell = env_find_binding_cell(CELL_ID(name), env);
    ASSERT(cell != 0);
    ASSERT(defvar_alias(name, name, cell, env) != TOK_ERROR);
    ASSERT(deep_equal(lookup(CELL_ID(name), env), MAKE_FIXNUM(42)));

    // Exercise the indexed-frame update path as well as the linear one.
    for (unsigned i = 0; i < 128; i++) {
        char label[48];
        snprintf(label, sizeof(label), "self-alias-filler-%u", i);
        unsigned filler = atom_from_string(label);
        ASSERT(defvar(filler, MAKE_FIXNUM(i), env) != TOK_ERROR);
    }
    cell = env_find_binding_cell(CELL_ID(name), env);
    ASSERT(cell != 0);
    ASSERT(defvar_alias(name, name, cell, env) != TOK_ERROR);
    ASSERT(deep_equal(lookup(CELL_ID(name), env), MAKE_FIXNUM(42)));
    PASS();
}

TEST(vm_lookup_cache_sees_define_in_frame_it_passed)
{
    GC_GUARD;
    unsigned x = atom_from_string("ic-shadowed-later");
    unsigned y = atom_from_string("ic-frame-var");
    gc_protect(&x);
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned env = push_test_frame(y, store(0), global);
    gc_protect(&env);
    code_object *code = make_test_lookup_code(CELL_ID(x), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    ASSERT_EQ(test_lookup_int(code, env), 1);
    ASSERT_EQ(test_lookup_int(code, env), 1);
    // An internal define after the instruction cached the outer binding.
    defvar(x, store(2), env);
    ASSERT_EQ(test_lookup_int(code, env), 2);
    // Redefining in place and assigning reach the cached cell.
    defvar(x, store(3), env);
    ASSERT_EQ(test_lookup_int(code, env), 3);
    setvar(CELL_ID(x), store(4), env);
    ASSERT_EQ(test_lookup_int(code, env), 4);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_searches_activations_with_conditional_defines)
{
    // (define (make flag) (if flag (define x 'local)) (lambda () x)):
    // whether an activation's frame binds x depends on the path it took, so
    // a binding cached from one activation says nothing about another's.
    GC_GUARD;
    unsigned x = atom_from_string("ic-conditional-define");
    unsigned y = atom_from_string("ic-conditional-flag");
    gc_protect(&x);
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned with_x = push_test_frame(y, ctx.atom_true, global);
    gc_protect(&with_x);
    defvar(x, store(2), with_x);
    unsigned without_x = push_test_frame(y, ctx.atom_false, global);
    gc_protect(&without_x);
    code_object *code = make_test_lookup_code(CELL_ID(x), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    // Fill from the activation without the define, after it happened in
    // the other one: the stamp alone cannot tell the two apart.
    ASSERT_EQ(test_lookup_int(code, without_x), 1);
    ASSERT_EQ(test_lookup_int(code, with_x), 2);
    ASSERT_EQ(test_lookup_int(code, without_x), 1);
    ASSERT_EQ(test_lookup_int(code, with_x), 2);
    unsigned third = push_test_frame(y, ctx.atom_false, global);
    gc_protect(&third);
    ASSERT_EQ(test_lookup_int(code, third), 1);
    defvar(x, store(3), third);
    ASSERT_EQ(test_lookup_int(code, third), 3);
    ASSERT_EQ(test_lookup_int(code, without_x), 1);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_global_seen_from_every_activation)
{
    // A binding found in the outermost frame is reused from any other
    // activation without walking to it - until the name is defined in a
    // nested frame somewhere, which changes its stamp.
    GC_GUARD;
    unsigned x = atom_from_string("ic-global-from-activations");
    unsigned y = atom_from_string("ic-global-activation-param");
    gc_protect(&x);
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned a = push_test_frame(y, store(0), global);
    gc_protect(&a);
    unsigned b = push_test_frame(y, store(0), global);
    gc_protect(&b);
    code_object *code = make_test_lookup_code(CELL_ID(x), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    ASSERT_EQ(test_lookup_int(code, a), 1);
    ASSERT_EQ(test_lookup_int(code, b), 1);
    setvar(CELL_ID(x), store(2), global);
    ASSERT_EQ(test_lookup_int(code, a), 2);
    ASSERT_EQ(test_lookup_int(code, b), 2);
    defvar(x, store(3), global); // redefinition assigns in place
    ASSERT_EQ(test_lookup_int(code, b), 3);
    defvar(x, store(10), b); // an internal define in one activation
    ASSERT_EQ(test_lookup_int(code, b), 10);
    ASSERT_EQ(test_lookup_int(code, a), 3);
    unsigned c = push_test_frame(y, store(0), global);
    gc_protect(&c);
    ASSERT_EQ(test_lookup_int(code, c), 3);
    ASSERT_EQ(test_lookup_int(code, b), 10);
    c = gc(c);
    ASSERT_EQ(test_lookup_int(code, c), 3);
    ASSERT_EQ(test_lookup_int(code, a), 3);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_rechecks_offset_in_other_activation)
{
    GC_GUARD;
    unsigned n = atom_from_string("ic-activation-param");
    unsigned z = atom_from_string("ic-prepended-define");
    gc_protect(&n);
    gc_protect(&z);
    unsigned global = empty_environment();
    gc_protect(&global);
    unsigned a = push_test_frame(n, store(10), global);
    gc_protect(&a);
    unsigned b = push_test_frame(n, store(20), global);
    gc_protect(&b);
    code_object *code = make_test_lookup_code(CELL_ID(n), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    ASSERT_EQ(test_lookup_int(code, a), 10);
    ASSERT_EQ(test_lookup_int(code, b), 20);
    ASSERT_EQ(test_lookup_int(code, a), 10);
    // A define in one activation moves its parameter down the frame.
    defvar(z, store(0), b);
    ASSERT_EQ(test_lookup_int(code, b), 20);
    ASSERT_EQ(test_lookup_int(code, a), 10);
    ASSERT_EQ(test_lookup_int(code, b), 20);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_define_in_fresh_frame_keeps_stamp)
{
    // A let body defines its variables into a frame pushed just before.
    // Once the name has been defined in a nested frame at all, doing so in
    // a frame no cache entry has seen leaves the stamp alone - and a lookup
    // that later meets that frame searches it.
    GC_GUARD;
    unsigned x = atom_from_string("ic-let-bound");
    gc_protect(&x);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned older = extend_env_empty(global);
    gc_protect(&older);
    defvar(x, store(5), older); // the name is now defined in a nested frame
    code_object *code = make_test_lookup_code(CELL_ID(x), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);
    unsigned first = extend_env_empty(global);
    gc_protect(&first);
    ASSERT_EQ(test_lookup_int(code, first), 1);

    unsigned fresh = extend_env_empty(global);
    gc_protect(&fresh);
    uint64_t stamp = env_binding_stamp(CELL_ID(x));
    defvar(x, store(2), fresh);
    ASSERT(env_binding_stamp(CELL_ID(x)) == stamp);
    ASSERT_EQ(test_lookup_int(code, fresh), 2);
    ASSERT_EQ(test_lookup_int(code, first), 1);
    ASSERT_EQ(test_lookup_int(code, older), 5);
    // first has been seen by the cache now, so defining into it must
    // change the stamp.
    defvar(x, store(3), first);
    ASSERT(env_binding_stamp(CELL_ID(x)) != stamp);
    ASSERT_EQ(test_lookup_int(code, first), 3);
    ASSERT_EQ(test_lookup_int(code, fresh), 2);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_is_dropped_by_collections)
{
    GC_GUARD;
    unsigned x = atom_from_string("ic-moved-binding");
    unsigned y = atom_from_string("ic-moved-frame-var");
    gc_protect(&x);
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned env = push_test_frame(y, store(0), global);
    gc_protect(&env);
    code_object *code = make_test_lookup_code(CELL_ID(x), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    ASSERT_EQ(test_lookup_int(code, env), 1);
    uint64_t stamp = env_binding_stamp(CELL_ID(x));
    env = minor_gc(env);
    ASSERT(env_binding_stamp(CELL_ID(x)) != stamp);
    setvar(CELL_ID(x), store(2), env);
    ASSERT_EQ(test_lookup_int(code, env), 2);
    env = gc(env);
    setvar(CELL_ID(x), store(3), env);
    ASSERT_EQ(test_lookup_int(code, env), 3);
    defvar(x, store(4), env);
    env = gc(env);
    ASSERT_EQ(test_lookup_int(code, env), 4);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_follows_binding_references)
{
    GC_GUARD;
    unsigned target = atom_from_string("ic-alias-target");
    unsigned alias = atom_from_string("ic-alias");
    gc_protect(&target);
    gc_protect(&alias);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(target, store(1), env);
    unsigned cell = env_find_binding_cell(CELL_ID(target), env);
    defvar_alias(alias, target, cell, env);
    code_object *code = make_test_lookup_code(CELL_ID(alias), TEST_IC_UNCACHED,
                                              TEST_IC_UNCACHED);

    ASSERT_EQ(test_lookup_int(code, env), 1);
    setvar(CELL_ID(target), store(2), env);
    ASSERT_EQ(test_lookup_int(code, env), 2);
    setvar(CELL_ID(alias), store(3), env); // writes through to the target
    ASSERT_EQ(test_lookup_int(code, env), 3);
    defvar(alias, store(4), env); // replaces the reference itself
    ASSERT_EQ(test_lookup_int(code, env), 4);
    setvar(CELL_ID(target), store(5), env);
    ASSERT_EQ(test_lookup_int(code, env), 4);
    code_free(code);
    PASS();
}

TEST(vm_lookup_cache_entry_belongs_to_one_instruction)
{
    // Cache words are plain operands: copying an instruction copies them.
    // An entry is only used by the instruction it was made for.
    GC_GUARD;
    unsigned x = atom_from_string("ic-owner-x");
    unsigned y = atom_from_string("ic-owner-y");
    gc_protect(&x);
    gc_protect(&y);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(x, store(1), env);
    defvar(y, store(2), env);
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_LOOKUP);
    code_emit(code, (unsigned)CELL_ID(x));
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, OP_POP);
    code_emit(code, OP_LOOKUP);
    code_emit(code, (unsigned)CELL_ID(y));
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, OP_HALT);

    ASSERT_EQ(test_lookup_int(code, env), 2);
    code->code[7] = code->code[2];
    code->code[8] = code->code[3];
    code_unverify(code);
    ASSERT_EQ(test_lookup_int(code, env), 2);
    ASSERT_EQ(test_lookup_int(code, env), 2);
    code_free(code);
    PASS();
}

static unsigned make_test_bytecode_closure(code_object *code, unsigned env)
{
    GC_GUARD;
    gc_protect(&env);
    unsigned marker = alloc();
    CELL_TYPE(marker) = BT_CLOSURE;
    CELL_PTR(marker) = code;
    gc_protect(&marker);
    unsigned closure = alloc_cons(marker, env);
    gc_unprotect(1);
    CELL_TYPE(closure) = BT_VMCLOSURE;
    return closure;
}

// SET sym, through its inline cache (vm.c, ic_set), assigning the value in
// constant 0; the instruction pushes the old value, which the run returns.
static code_object *make_test_set_code(int64_t sym_id)
{
    code_object *code = code_new();
    if (!code)
        return NULL;
    code_add_const(code, MAKE_FIXNUM(0));
    code_emit(code, OP_CONST);
    code_emit(code, 0);
    code_emit(code, OP_SET);
    code_emit(code, (unsigned)sym_id);
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, TEST_IC_UNCACHED);
    code_emit(code, OP_HALT);
    return code;
}

// Run it to assign value; the old value as test_lookup_int reports one.
static int64_t test_set_int(code_object *code, unsigned env, int64_t value)
{
    code->constants[0] = MAKE_FIXNUM(value);
    code_unverify(code);
    return test_lookup_int(code, env);
}

static int64_t test_binding_int(unsigned var, unsigned env)
{
    unsigned value = lookup_silent(CELL_ID(var), env);
    if (IS_FIXNUM(value))
        return FIXNUM_VALUE(value);
    return IS_CELL(value) && CELL_TYPE(value) == BT_NUM ? CELL_ID(value) : -2;
}

// Does vm_translate accept this code, of a procedure of one stack local?
static bool test_translates(const unsigned *words, unsigned n)
{
    code_object *code = code_new();
    if (!code)
        return false;
    code->arity = 1;
    code->use_locals = true;
    code_add_const(code, MAKE_FIXNUM(7));
    for (unsigned i = 0; i < n; i++)
        code_emit(code, words[i]);
    bool translated = vm_translate(code);
    bool consistent = translated == (code->fast != NULL);
    code_free(code);
    return translated && consistent;
}
#define TRANSLATES(...)                                                        \
    test_translates((const unsigned[]){__VA_ARGS__},                           \
                    sizeof((const unsigned[]){__VA_ARGS__}) / sizeof(unsigned))

TEST(vm_translate_proves_stack_bounds)
{
    ASSERT(TRANSLATES(OP_LOCAL_GET, 0, OP_RETURN_LOCALS));
    ASSERT(TRANSLATES(OP_LOCAL_GET, 0, OP_CONST, 0, OP_ADD, OP_RETURN_LOCALS));
    // A slot that is not there, and more values taken than there are.
    ASSERT(!TRANSLATES(OP_LOCAL_GET, 1, OP_RETURN_LOCALS));
    ASSERT(!TRANSLATES(OP_CONST, 0, OP_LOCAL_SET, 1, OP_RETURN_LOCALS));
    ASSERT(!TRANSLATES(OP_POP, OP_POP, OP_CONST, 0, OP_RETURN_LOCALS));
    PASS();
}

TEST(vm_translate_rejects_paths_that_disagree)
{
    // Around a loop with the same depth, and with one more each time.
    ASSERT(TRANSLATES(OP_CONST, 0, OP_POP, OP_JUMP, 0));
    ASSERT(!TRANSLATES(OP_CONST, 0, OP_JUMP, 0));
    PASS();
}

TEST(vm_set_cache_sees_define_in_frame_it_passed)
{
    GC_GUARD;
    unsigned x = atom_from_string("ic-set-shadowed-later");
    unsigned y = atom_from_string("ic-set-frame-var");
    gc_protect(&x);
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, store(1), global);
    unsigned env = push_test_frame(y, store(0), global);
    gc_protect(&env);
    code_object *code = make_test_set_code(CELL_ID(x));
    ASSERT(code != NULL);

    ASSERT_EQ(test_set_int(code, env, 10), 1);
    ASSERT_EQ(test_set_int(code, env, 11), 10);
    ASSERT_EQ(test_binding_int(x, global), 11);
    // An internal define after the instruction cached the outer binding:
    // set! now assigns the new one and leaves the outer one alone.
    defvar(x, store(2), env);
    ASSERT_EQ(test_set_int(code, env, 12), 2);
    ASSERT_EQ(test_set_int(code, env, 13), 12);
    ASSERT_EQ(test_binding_int(x, env), 13);
    ASSERT_EQ(test_binding_int(x, global), 11);
    // Another activation, without the define, assigns the outer binding.
    unsigned other = push_test_frame(y, store(0), global);
    gc_protect(&other);
    ASSERT_EQ(test_set_int(code, other, 14), 11);
    ASSERT_EQ(test_set_int(code, env, 15), 13);
    ASSERT_EQ(test_binding_int(x, global), 14);
    ASSERT_EQ(test_binding_int(x, env), 15);
    code_free(code);
    PASS();
}

TEST(vm_set_cache_writes_through_binding_references)
{
    GC_GUARD;
    unsigned target = atom_from_string("ic-set-alias-target");
    unsigned alias = atom_from_string("ic-set-alias");
    gc_protect(&target);
    gc_protect(&alias);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(target, store(1), env);
    unsigned cell = env_find_binding_cell(CELL_ID(target), env);
    defvar_alias(alias, target, cell, env);
    code_object *code = make_test_set_code(CELL_ID(alias));
    ASSERT(code != NULL);

    ASSERT_EQ(test_set_int(code, env, 2), 1);
    ASSERT_EQ(test_binding_int(target, env), 2);
    ASSERT_EQ(test_set_int(code, env, 3), 2); // the cached path
    ASSERT_EQ(test_binding_int(target, env), 3);
    defvar(alias, store(4), env); // replaces the reference itself
    ASSERT_EQ(test_set_int(code, env, 5), 4);
    ASSERT_EQ(test_binding_int(alias, env), 5);
    ASSERT_EQ(test_binding_int(target, env), 3);
    code_free(code);
    PASS();
}

TEST(vm_set_cache_refuses_an_immutable_environment)
{
    GC_GUARD;
    unsigned x = atom_from_string("ic-set-immutable");
    gc_protect(&x);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(x, store(1), env);
    code_object *code = make_test_set_code(CELL_ID(x));
    ASSERT(code != NULL);

    ASSERT_EQ(test_set_int(code, env, 2), 1);
    ASSERT_EQ(test_set_int(code, env, 3), 2);
    // Marked after the instruction cached the binding.
    mark_immutable_environment(env);
    ASSERT_EQ(test_set_int(code, env, 4), -1);
    ASSERT_EQ(test_set_int(code, env, 5), -1);
    ASSERT_EQ(test_binding_int(x, env), 3);
    code_free(code);

    // Reached through a nested frame, from more than one activation.
    unsigned y = atom_from_string("ic-set-immutable-frame-var");
    gc_protect(&y);
    unsigned inner = push_test_frame(y, store(0), env);
    gc_protect(&inner);
    unsigned other = push_test_frame(y, store(0), env);
    gc_protect(&other);
    code = make_test_set_code(CELL_ID(x));
    ASSERT(code != NULL);
    ASSERT_EQ(test_set_int(code, inner, 6), -1);
    ASSERT_EQ(test_set_int(code, other, 7), -1);
    ASSERT_EQ(test_set_int(code, inner, 8), -1);
    ASSERT_EQ(test_binding_int(x, env), 3);
    code_free(code);
    PASS();
}

TEST(vm_set_cache_demotes_a_primitive_guard)
{
    GC_GUARD;
    unsigned f = atom_from_string("ic-set-guarded");
    gc_protect(&f);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(f, store(1), env);
    code_object *code = make_test_set_code(CELL_ID(f));
    ASSERT(code != NULL);
    ASSERT_EQ(test_set_int(code, env, 2), 1); // fills the cache

    // The cached cell comes to hold a primitive that a guard relies on.
    unsigned prim = mk_primop(PPLUS);
    gc_protect(&prim);
    ASSERT(setvar(CELL_ID(f), prim, env) != TOK_ERROR);
    env_note_primitive_guard(CELL_ID(f), env);
    ASSERT(env_primitive_guard_stable(CELL_ID(f)));
    ASSERT_EQ(test_set_int(code, env, 3), -2); // the primitive
    ASSERT(!env_primitive_guard_stable(CELL_ID(f)));
    ASSERT_EQ(test_binding_int(f, env), 3);
    code_free(code);
    PASS();
}

TEST(vm_set_cache_assigns_an_unassigned_binding)
{
    GC_GUARD;
    unsigned x = atom_from_string("ic-set-unassigned");
    gc_protect(&x);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(x, CELL_UNASSIGNED, env);
    code_object *code = make_test_set_code(CELL_ID(x));
    ASSERT(code != NULL);
    code->constants[0] = MAKE_FIXNUM(1);
    ASSERT_EQ(run_test_lookup(code, env), CELL_UNSPECIFIC);
    ASSERT_EQ(test_binding_int(x, env), 1);
    unsigned cell = env_find_binding_cell(CELL_ID(x), env);
    cell_set_car(cell, CELL_UNASSIGNED);
    ASSERT_EQ(run_test_lookup(code, env), CELL_UNSPECIFIC); // cached
    ASSERT_EQ(test_binding_int(x, env), 1);
    code_free(code);
    PASS();
}

TEST(vm_set_cache_is_retired_by_a_collection)
{
    // The cell an entry holds is not a root. Root the environment and the
    // code (through a closure, which the code sweep traces), collect, and
    // assign again: the moved binding must be the one assigned.
    GC_GUARD;
    unsigned x = atom_from_string("ic-set-across-gc");
    gc_protect(&x);
    unsigned env = empty_environment();
    gc_protect(&env);
    defvar(x, store(1), env);
    code_object *code = make_test_set_code(CELL_ID(x));
    ASSERT(code != NULL);
    unsigned closure = make_test_bytecode_closure(code, env);
    gc_protect(&closure);

    for (int64_t i = 2; i < 6; i++) {
        ASSERT_EQ(test_set_int(code, env, i), i - 1);
        ASSERT_EQ(test_binding_int(x, env), i);
        if (i % 2)
            gc(0);
        else
            minor_gc(0);
    }
    PASS();
}

TEST(vm_rest_call_keeps_captured_environment_during_gc)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned name = atom_from_string("rest-gc-captured");
    gc_protect(&name);
    defvar(name, store(42), env);

    code_object *callee = code_new();
    ASSERT(callee != NULL);
    callee->use_locals = true;
    callee->has_rest = true;
    callee->arity = 0;
    const unsigned body[] = {OP_LOOKUP, (unsigned)CELL_ID(name),
                             TEST_IC_UNCACHED, TEST_IC_UNCACHED,
                             OP_RETURN_LOCALS, 0};
    for (unsigned i = 0; i < sizeof(body) / sizeof(*body); i++)
        code_emit(callee, body[i]);
    unsigned closure = make_test_bytecode_closure(callee, env);
    gc_protect(&closure);
    code_object *caller = code_new();
    ASSERT(caller != NULL);
    unsigned arg = code_add_const(caller, MAKE_FIXNUM(7));
    unsigned proc = code_add_const(caller, closure);
    const unsigned call[] = {OP_CONST, arg, OP_CONST, proc,
                             OP_CALL, 1, OP_HALT};
    for (unsigned i = 0; i < sizeof(call) / sizeof(*call); i++)
        code_emit(caller, call[i]);

    const char *previous = getenv("VESPER_GC_STRESS");
    char *saved = previous ? strdup(previous) : NULL;
    ASSERT(!previous || saved);
    ASSERT_EQ(setenv("VESPER_GC_STRESS", "1", 1), 0);
    init_gc_stress();
    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, caller, env);
    vm_free(&vm);
    int restored = saved ? setenv("VESPER_GC_STRESS", saved, 1)
                         : unsetenv("VESPER_GC_STRESS");
    free(saved);
    init_gc_stress();
    ASSERT_EQ(restored, 0);
    ASSERT(deep_equal(result, MAKE_FIXNUM(42)));
    code_free(caller);
    code_free(callee);
    PASS();
}

TEST(runtime_counts_distinguish_zero_from_invalid_settings)
{
    char max[64], overflow[64];
    snprintf(max, sizeof(max), "%u", UINT_MAX);
    snprintf(overflow, sizeof(overflow), "%u0", UINT_MAX);
    ASSERT_EQ(parse_runtime_count(max, 2), UINT_MAX);
    ASSERT_EQ(parse_runtime_count("0", 2), 0);
    ASSERT_EQ(parse_runtime_count("0017", 0), 17);
    const char *invalid[] = {NULL, "", "-1", "1x", " 1", "+1", overflow};
    for (size_t i = 0; i < sizeof(invalid) / sizeof(invalid[0]); i++) {
        ASSERT_EQ(parse_runtime_count(invalid[i], 2), 2);
        ASSERT_EQ(parse_runtime_count(invalid[i], 0), 0);
    }
    PASS();
}

TEST(vm_frame_overflow_does_not_enter_the_callee)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    unsigned closure = make_test_bytecode_closure(code, env);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, closure));
    code_emit(code, OP_CALL);
    code_emit(code, 0);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, env);
    unsigned frame_count = vm.fp;
    unsigned ip = vm.ip;
    ASSERT_EQ(frame_count, VM_MAX_FRAMES_SIZE);
    ASSERT_EQ(vm.frames[frame_count - 1].ip, 4);
    ASSERT(vm.frames[frame_count - 1].code == code);
    vm_free(&vm);
    code_free(code);

    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: call stack overflow");
    ASSERT_EQ(ip, 4);
    PASS();
}

TEST(vm_call_closure_loads_arguments_beyond_the_initial_stack)
{
    const unsigned count = 3000;
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->arity = count;
    code->use_locals = true;
    code->gc_pinned = true;
    code_emit(code, OP_LOCAL_GET);
    code_emit(code, count - 1);
    code_emit(code, OP_HALT);

    GC_GUARD;
    unsigned args = 0;
    gc_protect(&args);
    for (unsigned i = count; i > 0; i--)
        args = alloc_cons(MAKE_FIXNUM(i), args);
    unsigned closure = make_test_bytecode_closure(code, empty_environment());
    unsigned result = vm_call_closure(closure, args);
    ASSERT(IS_NUM(result));
    ASSERT_EQ(CELL_ID(result), count);
    code_free(code);
    PASS();
}

TEST(vm_call_closure_rejects_invalid_bytecode)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code->arity = 0;

    unsigned closure = make_test_bytecode_closure(code, empty_environment());
    unsigned result = vm_call_closure(closure, 0);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

TEST(vm_call_closure_rejects_invalid_parameter_metadata)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_HALT);
    code->arity = 0;
    code->use_locals = false;
    code->params = 99;

    unsigned closure = make_test_bytecode_closure(code, empty_environment());
    unsigned result = vm_call_closure(closure, 0);

    ASSERT_EQ(result, TOK_ERROR);
    code_free(code);
    PASS();
}

static code_object *make_test_continuation_call_code(unsigned cont_cell)
{
    code_object *code = code_new();
    if (!code)
        return NULL;
    unsigned cont_idx = code_add_const(code, cont_cell);
    code_emit(code, OP_CONST);
    code_emit(code, cont_idx);
    code_emit(code, OP_CALL);
    code_emit(code, 0);
    code_emit(code, OP_HALT);
    return code;
}

TEST(vm_continuation_rejects_oversized_stack)
{
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_HALT);

    unsigned cont_cell = alloc();
    vm_continuation *cont = checked_calloc_array(1, sizeof(vm_continuation));
    ASSERT(cont != NULL);
    cont->sp = UINT_MAX;
    cont->code = restore_code;
    cont->ip = 0;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = make_test_continuation_call_code(cont_cell);
    ASSERT(call_code != NULL);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, call_code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    PASS();
}

TEST(vm_continuation_rejects_invalid_base_pointer)
{
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_RETURN_LOCALS);
    code_emit(restore_code, 0);

    unsigned cont_cell = alloc();
    vm_continuation *cont = checked_calloc_array(1, sizeof(vm_continuation));
    ASSERT(cont != NULL);
    cont->bp = UINT_MAX;
    cont->code = restore_code;
    cont->ip = 0;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = code_new();
    ASSERT(call_code != NULL);
    code_emit(call_code, OP_CONST);
    code_emit(call_code, code_add_const(call_code, store(42)));
    code_emit(call_code, OP_CONST);
    code_emit(call_code, code_add_const(call_code, cont_cell));
    code_emit(call_code, OP_CALL);
    code_emit(call_code, 1);
    code_emit(call_code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, call_code, empty_environment());
    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: restore_continuation: invalid base pointer");
    ASSERT(vm.code == call_code);
    ASSERT_EQ(vm.sp, 1);
    ASSERT(deep_equal(vm.stack[0], MAKE_FIXNUM(42)));
    vm_free(&vm);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    PASS();
}

TEST(vm_continuation_rejects_invalid_frame_state)
{
    code_object *restore_code = code_new();
    code_object *frame_code = code_new();
    ASSERT(restore_code != NULL);
    ASSERT(frame_code != NULL);
    code_emit(restore_code, OP_RETURN);
    code_emit(frame_code, OP_HALT);

    unsigned cont_cell = alloc();
    size_t block_size = sizeof(vm_continuation) + sizeof(vm_frame);
    vm_continuation *cont = checked_calloc_array(1, block_size);
    ASSERT(cont != NULL);
    cont->code = restore_code;
    cont->ip = 0;
    cont->fp = 1;
    cont->frames = (vm_frame *)((char *)cont + sizeof(vm_continuation));
    cont->frames[0].code = frame_code;
    cont->frames[0].ip = 0;
    cont->frames[0].sp = UINT_MAX;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = make_test_continuation_call_code(cont_cell);
    ASSERT(call_code != NULL);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, call_code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    code_free(frame_code);
    PASS();
}

TEST(vm_continuation_rejects_oversized_frame_stack)
{
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_HALT);

    unsigned cont_cell = alloc();
    vm_continuation *cont = checked_calloc_array(1, sizeof(vm_continuation));
    ASSERT(cont != NULL);
    cont->fp = UINT_MAX;
    cont->code = restore_code;
    cont->ip = 0;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = make_test_continuation_call_code(cont_cell);
    ASSERT(call_code != NULL);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, call_code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    PASS();
}

TEST(vm_continuation_rejects_truncated_letrec_values)
{
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_HALT);

    unsigned frame = alloc_cons(0, 0);
    unsigned letrec_frame = alloc_cons(frame, 0);
    unsigned cont_cell = alloc();
    size_t block_size = sizeof(vm_continuation) + sizeof(vm_letrec_state) +
                        sizeof(unsigned);
    vm_continuation *cont = checked_calloc_array(1, block_size);
    ASSERT(cont != NULL);
    cont->code = restore_code;
    cont->ip = 0;
    cont->letrec_depth = 1;
    cont->letrecs =
        (vm_letrec_state *)((char *)cont + sizeof(vm_continuation));
    cont->letrecs[0].frame = letrec_frame;
    cont->letrecs[0].count = 1;
    cont->letrec_saved_len = 1;
    cont->letrec_saved =
        (unsigned *)((char *)cont + sizeof(vm_continuation) +
                     sizeof(vm_letrec_state));
    cont->letrec_saved[0] = store(42);
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = make_test_continuation_call_code(cont_cell);
    ASSERT(call_code != NULL);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, call_code, empty_environment());
    vm_free(&vm);

    ASSERT_EQ(result, TOK_ERROR);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    PASS();
}

TEST(vm_call_with_values_preserves_operands_on_expansion_overflow)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    unsigned consumer = code_add_const(code, mk_primop(PPLUS));
    unsigned items[] = {MAKE_FIXNUM(1), MAKE_FIXNUM(2), MAKE_FIXNUM(3)};
    unsigned values = code_add_const(code, values_from_argv(3, items));
    const unsigned words[] = {
        OP_RESERVE_LOCALS, VM_MAX_STACK_SIZE - 2,
        OP_CONST, consumer, OP_CONST, values, OP_CWV_FINISH, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE);
    ASSERT_EQ(vm.stack[vm.sp - 2], code->constants[consumer]);
    ASSERT_EQ(vm.stack[vm.sp - 1], code->constants[values]);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_call_with_values_rejects_cyclic_multiple_values)
{
    GC_GUARD;
    unsigned value_list = alloc_cons(store(1), 0);
    gc_protect(&value_list);
    cell_set_cdr(value_list, value_list);
    unsigned multiple_values = alloc();
    CELL_TYPE(multiple_values) = BT_MULTIVAL;
    CELL_CAR(multiple_values) = value_list;

    code_object *producer = code_new();
    code_object *caller = code_new();
    ASSERT(producer != NULL && caller != NULL);
    unsigned producer_const = code_add_const(producer, multiple_values);
    code_emit(producer, OP_CONST);
    code_emit(producer, producer_const);
    code_emit(producer, OP_RETURN);

    unsigned consumer = alloc();
    CELL_TYPE(consumer) = BT_BUILTIN;
    CELL_ID(consumer) = PPLUS;
    unsigned consumer_const = code_add_const(caller, consumer);
    code_add_child(caller, producer);
    code_emit(caller, OP_CLOSURE);
    code_emit(caller, 0);
    code_emit(caller, OP_CONST);
    code_emit(caller, consumer_const);
    code_emit(caller, OP_PRIM);
    code_emit(caller, PCALLWITHVALUES);
    code_emit(caller, 2);
    code_emit(caller, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, caller, empty_environment()), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: call-with-values: invalid multiple values");
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], caller->constants[consumer_const]);
    ASSERT_EQ(vm.stack[1], producer->constants[producer_const]);
    vm_free(&vm);
    code_free(caller);
    PASS();
}

TEST(execute_pattern_rejects_unknown_opcode)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_OPCODE_COUNT, 0);

    unsigned result = execute_pattern(pat, 0);

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_invalid_literal_index)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_MATCH_LITERAL, 0);
    pattern_emit(pat, PAT_SUCCESS, 0);

    unsigned result = execute_pattern(pat, store(1));

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_invalid_binding_slot)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_BIND_VAR, 0);
    pattern_emit(pat, PAT_SUCCESS, 0);

    unsigned result = execute_pattern(pat, store(1));

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_input_stack_underflow)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_INPUT_POP, 0);
    pattern_emit(pat, PAT_SUCCESS, 0);

    ASSERT_EQ(execute_pattern(pat, store(1)), TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_inconsistent_storage_metadata)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_SUCCESS, 0);

    unsigned saved_var_count = pat->var_count;
    pat->var_count = pat->var_cap + 1;
    unsigned result = execute_pattern(pat, 0);
    pat->var_count = saved_var_count;

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(gc_pattern_update_ignores_inconsistent_storage_metadata)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);

    unsigned saved_var_count = pat->var_count;
    pat->var_count = pat->var_cap + 1;
    gc_update_all_patterns();
    pat->var_count = saved_var_count;

    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_invalid_jump_target)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_JUMP, 99);

    unsigned result = execute_pattern(pat, 0);

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_input_car_on_non_pair)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_INPUT_CAR, 0);
    pattern_emit(pat, PAT_SUCCESS, 0);

    unsigned result = execute_pattern(pat, store(1));

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_vector_iteration_on_non_vector)
{
    compiled_pattern *pat = compiled_pattern_new();
    ASSERT(pat != NULL);
    pattern_emit(pat, PAT_VEC_ELLIPSIS_INIT, 0);
    pattern_emit(pat, PAT_SUCCESS, 0);

    unsigned result = execute_pattern(pat, store(1));

    ASSERT_EQ(result, TOK_ERROR);
    compiled_pattern_free(pat);
    PASS();
}

TEST(execute_pattern_rejects_malformed_vector_payload)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_VECTOR;
    CELL_PTR(bad) = NULL;

    unsigned opcodes[] = {PAT_CHECK_VECTOR, PAT_CHECK_VECLEN,
                          PAT_CHECK_VECLEN_MIN, PAT_INPUT_VECREF,
                          PAT_VEC_ELLIPSIS_INIT, PAT_INPUT_VECREF_END};
    for (size_t i = 0; i < sizeof(opcodes) / sizeof(opcodes[0]); i++) {
        compiled_pattern *pat = compiled_pattern_new();
        ASSERT(pat != NULL);
        pattern_emit(pat, opcodes[i], 0);
        pattern_emit(pat, PAT_SUCCESS, 0);
        ASSERT_EQ(execute_pattern(pat, bad), TOK_ERROR);
        compiled_pattern_free(pat);
    }

    compiled_pattern *iter_pat = compiled_pattern_new();
    ASSERT(iter_pat != NULL);
    pattern_emit(iter_pat, PAT_INPUT_VEC_ITER, 0);
    pattern_emit(iter_pat, PAT_SUCCESS, 0);
    ASSERT_EQ(execute_pattern(iter_pat, bad), TOK_ERROR);
    compiled_pattern_free(iter_pat);

    PASS();
}

TEST(gc_updates_vm_continuation_letrec_roots)
{
    unsigned saved = alloc();
    CELL_TYPE(saved) = BT_STRING;
    CELL_PTR(saved) = checked_string_copy("saved");
    ASSERT(CELL_PTR(saved) != NULL);
    string_register(GET_STRING_PTR(saved));

    GC_GUARD;
    gc_protect(&saved);
    unsigned vals = alloc_cons(saved, 0);
    gc_protect(&vals);
    unsigned frame = alloc_cons(0, vals);
    gc_protect(&frame);
    unsigned letrec_frame = alloc_cons(frame, 0);
    gc_protect(&letrec_frame);

    unsigned cont_cell = alloc();
    size_t block_size = sizeof(vm_continuation) + sizeof(vm_letrec_state) +
                        sizeof(unsigned);
    vm_continuation *cont = checked_calloc_array(1, block_size);
    ASSERT(cont != NULL);
    cont->letrec_depth = 1;
    cont->letrecs =
        (vm_letrec_state *)((char *)cont + sizeof(vm_continuation));
    cont->letrecs[0].frame = letrec_frame;
    cont->letrecs[0].count = 1;
    cont->letrec_saved_len = 1;
    cont->letrec_saved =
        (unsigned *)((char *)cont + sizeof(vm_continuation) +
                     sizeof(vm_letrec_state));
    cont->letrec_saved[0] = saved;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    cont_cell = gc(cont_cell);
    cont = (vm_continuation *)CELL_PTR(cont_cell);
    ASSERT(CELL_TYPE(cont->letrecs[0].frame) == BT_CONS);
    ASSERT(CELL_TYPE(cont->letrec_saved[0]) == BT_STRING);
    ASSERT_STR_EQ(GET_STRING_PTR(cont->letrec_saved[0]), "saved");
    PASS();
}

TEST(gc_ignores_malformed_vm_continuation_arrays)
{
    unsigned env_marker = alloc();
    CELL_TYPE(env_marker) = BT_STRING;
    CELL_PTR(env_marker) = checked_string_copy("env-marker");
    ASSERT(CELL_PTR(env_marker) != NULL);
    string_register(GET_STRING_PTR(env_marker));

    unsigned cont_cell = alloc();
    size_t block_size = sizeof(vm_continuation) + sizeof(vm_letrec_state);
    vm_continuation *cont = checked_calloc_array(1, block_size);
    ASSERT(cont != NULL);
    cont->sp = UINT_MAX;
    cont->fp = UINT_MAX;
    cont->letrec_depth = UINT_MAX;
    cont->letrecs =
        (vm_letrec_state *)((char *)cont + sizeof(vm_continuation));
    cont->letrecs[0].frame = env_marker;
    cont->letrec_saved_len = UINT_MAX;
    cont->letrec_saved = (unsigned *)cont;
    cont->env = env_marker;
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    cont_cell = gc(cont_cell);
    ASSERT(CELL_TYPE(cont_cell) == BT_VMCONT);
    cont = (vm_continuation *)CELL_PTR(cont_cell);
    ASSERT(cont != NULL);
    ASSERT(CELL_TYPE(cont->env) == BT_STRING);

    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    PASS();
}

TEST(vm_continuation_capture_copies_after_gc)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_PUSHCONT);
    code_emit(code, OP_HALT);

    unsigned env = empty_environment();
    unsigned old_env = env;
    unsigned handler = make_string_copy("handler");
    ASSERT(IS_STRING(handler));

    if (ctx.card_table) {
        unsigned nursery_end =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        ctx.nursery_ptr = nursery_end;
    }

    vm_state vm;
    vm_init(&vm);
    vm.signal_handler = handler;
    unsigned result = vm_run(&vm, code, env);
    vm_free(&vm);

    ASSERT(CELL_TYPE(result) == BT_VMCONT);
    vm_continuation *cont = (vm_continuation *)CELL_PTR(result);
    ASSERT(cont != NULL);
    ASSERT(cont->env != old_env);
    ASSERT(CELL_TYPE(cont->env) == BT_CONS);
    ASSERT(CELL_TYPE(cont->signal_handler) == BT_STRING);
    ASSERT_STR_EQ(GET_STRING_PTR(cont->signal_handler), "handler");

    vm_continuation_unregister(cont);
    free(cont);
    CELL_TYPE(result) = BT_FREE;
    CELL_PTR(result) = NULL;
    code_free(code);
    PASS();
}

TEST(gc_prunes_only_dead_suspended_slots)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    // Verify this code, then simulate a caller suspended at the first load.
    // The final jump leaves the suffix when its target precedes that load.
    const unsigned words[] = {OP_HALT, OP_LOCAL_GET0, OP_LOCAL_SET, 1,
                              OP_LOCAL_GET, 4, OP_JUMP, 1};
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);
    code->use_locals = true;
    code->local_count = 5;
    vm_state vm;
    vm_init(&vm);
    vm_run(&vm, code, 0);
    ASSERT(code->verified);
    vm.fp = 1;
    vm.frames[0] = (vm_frame){.code = code, .ip = 1, .bp = 1, .sp = 7};
    vm.sp = 8;
    test_gc_collector_from = store(41);
    test_gc_collector_to = store(42);
    for (unsigned pass = 0; pass < 2; pass++) {
        for (unsigned i = 0; i < vm.sp; i++)
            vm.stack[i] = test_gc_collector_from;
        gc_update_vm_roots_minor(&vm, test_gc_forward_one);
        for (unsigned i = 0; i < vm.sp; i++) {
            bool dead = pass == 0 && (i == 3 || i == 4);
            ASSERT_EQ(vm.stack[i], dead ? 0 : test_gc_collector_to);
        }
        code->code[7] = 0;
    }
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(gc_updates_vm_signal_handler_root)
{
    vm_state vm = {0};
    test_gc_collector_from = store(41);
    test_gc_collector_to = store(42);
    vm.signal_handler = test_gc_collector_from;

    gc_update_vm_roots_minor(&vm, test_gc_forward_one);

    ASSERT_EQ(vm.signal_handler, test_gc_collector_to);
    PASS();
}

TEST(vm_continuation_invocation_roots_the_target_during_value_allocation)
{
    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_HALT);

    const unsigned counts[] = {0, 1, 2, 32};
    for (unsigned i = 0; i < sizeof(counts) / sizeof(*counts); i++) {
        GC_GUARD;
        vm_continuation *cont = checked_calloc_array(1, sizeof(*cont));
        ASSERT(cont != NULL);
        cont->code = restore_code;
        unsigned cell = alloc();
        unsigned original_cell = cell;
        gc_protect(&cell);
        vm_continuation_register(cont);
        CELL_TYPE(cell) = BT_VMCONT;
        CELL_PTR(cell) = cont;
        gc_note_external(cell);

        code_object *call_code = code_new();
        ASSERT(call_code != NULL);
        for (unsigned j = 0; j < counts[i]; j++) {
            code_emit(call_code, OP_CONST);
            code_emit(call_code, code_add_const(call_code,
                                           counts[i] == 1 ? ctx.atom_true : store(j + 1)));
        }
        code_emit(call_code, OP_CONST);
        code_emit(call_code, code_add_const(call_code, cell));
        code_emit(call_code, OP_CALL);
        code_emit(call_code, counts[i]);
        code_emit(call_code, OP_HALT);

        vm_state vm;
        vm_init(&vm);
        ASSERT(ctx.card_table != NULL);
        ctx.nursery_ptr =
            (ctx.mmin < SEMISPACE_SIZE) ? SEMISPACE_SIZE : 2 * SEMISPACE_SIZE;
        unsigned result = vm_run(&vm, call_code, env);
        if (counts[i] == 1) {
            ASSERT_EQ(cell, original_cell);
            ASSERT_EQ(result, ctx.atom_true);
        } else {
            ASSERT(cell != original_cell);
            ASSERT(IS_MULTIVAL(result));
            unsigned values = car(result);
            for (unsigned j = 0; j < counts[i]; j++) {
                ASSERT(IS_PAIR(values));
                ASSERT(deep_equal(car(values), MAKE_FIXNUM(j + 1)));
                values = cdr(values);
            }
            ASSERT_EQ(values, 0);
        }
        ASSERT(vm.code == restore_code);
        vm_free(&vm);
        code_free(call_code);
    }
    code_free(restore_code);
    PASS();
}

TEST(vm_continuation_restores_signal_handler)
{
    code_object *restore_code = code_new();
    ASSERT(restore_code != NULL);
    code_emit(restore_code, OP_HALT);

    unsigned cont_cell = alloc();
    vm_continuation *cont = checked_calloc_array(1, sizeof(vm_continuation));
    ASSERT(cont != NULL);
    cont->code = restore_code;
    cont->ip = 0;
    cont->signal_handler = store(41);
    vm_continuation_register(cont);
    CELL_TYPE(cont_cell) = BT_VMCONT;
    CELL_PTR(cont_cell) = cont;

    code_object *call_code = make_test_continuation_call_code(cont_cell);
    ASSERT(call_code != NULL);

    vm_state vm;
    vm_init(&vm);
    vm.signal_handler = store(42);
    unsigned result = vm_run(&vm, call_code, empty_environment());

    ASSERT(result != TOK_ERROR);
    ASSERT(cont->stack == NULL);
    ASSERT(cont->frames == NULL);
    ASSERT_EQ(vm.sp, 1);
    ASSERT_EQ(vm.fp, 0);
    ASSERT(deep_equal(vm.stack[0], result));
    ASSERT_EQ(vm.signal_handler, store(41));
    vm_free(&vm);
    CELL_TYPE(cont_cell) = BT_FREE;
    CELL_PTR(cont_cell) = NULL;
    vm_continuation_unregister(cont);
    free(cont);
    code_free(call_code);
    code_free(restore_code);
    PASS();
}

TEST(gc_updates_active_vm_letrec_roots)
{
    vm_state vm = {0};
    vm_letrec_state letrecs[2] = {{0}};
    test_gc_collector_from = store(51);
    test_gc_collector_to = store(52);
    letrecs[0].frame = test_gc_collector_from;
    letrecs[0].count = 3;
    letrecs[1].frame = store(53);
    letrecs[1].count = 1;
    vm.letrecs = letrecs;
    vm.letrec_depth = 2;

    gc_update_vm_roots_minor(&vm, test_gc_forward_one);

    ASSERT_EQ(vm.letrecs[0].frame, test_gc_collector_to);
    ASSERT_EQ(vm.letrecs[0].count, 3);
    ASSERT_EQ(vm.letrecs[1].frame, store(53));
    ASSERT_EQ(vm.letrecs[1].count, 1);
    PASS();
}

TEST(gc_closes_unreachable_file_port)
{
    FILE *f = tmpfile();
    ASSERT(f != NULL);
    int fd = fileno(f);
    ASSERT(fd >= 0);

    unsigned port = alloc();
    CELL_TYPE(port) = BT_INPORT;
    CELL_PTR(port) = file_port_new(f, false, true, true);
    ASSERT(CELL_PTR(port) != NULL);
    gc_note_external(port);

    gc(0);

    errno = 0;
    ASSERT(fcntl(fd, F_GETFD) == -1);
    ASSERT(errno == EBADF);
    PASS();
}

TEST(gc_forgets_unreachable_file_port_reader_state)
{
    FILE *f = fmemopen((void *)"12.\n", 4, "r");
    ASSERT(f != NULL);

    unsigned port = alloc();
    CELL_TYPE(port) = BT_INPORT;
    CELL_PTR(port) = file_port_new(f, false, true, true);
    ASSERT(CELL_PTR(port) != NULL);
    gc_note_external(port);

    unsigned value = read_obj_port(f);
    ASSERT(value != TOK_ERROR);
    ASSERT(reader_port_pending_bytes(f) > 0);

    gc(0);

    ASSERT_EQ(reader_port_pending_bytes(f), 0);
    PASS();
}

TEST(gc_preserves_current_file_port_until_replaced)
{
    FILE *f = tmpfile();
    ASSERT(f != NULL);
    int fd = fileno(f);
    ASSERT(fd >= 0);

    unsigned port = alloc();
    CELL_TYPE(port) = BT_INPORT;
    CELL_PTR(port) = file_port_new(f, false, true, true);
    ASSERT(CELL_PTR(port) != NULL);
    gc_note_external(port);
    ctx.current_input = f;
    ctx.current_input_cell = port;

    gc(0);
    ASSERT(fcntl(fd, F_GETFD) != -1);

    ctx.current_input = stdin;
    ctx.current_input_cell = 0;
    gc(0);

    errno = 0;
    ASSERT(fcntl(fd, F_GETFD) == -1);
    ASSERT(errno == EBADF);
    PASS();
}

// ============================================================================
// Env Tests
// ============================================================================

TEST(empty_environment_test)
{
    unsigned env = empty_environment();
    ASSERT(env != 0);
    ASSERT(CELL_TYPE(env) == BT_CONS);
    PASS();
}

TEST(defvar_and_lookup)
{
    unsigned env = empty_environment();
    unsigned var = atom_from_string("x");
    unsigned val = store(42);
    defvar(var, val, env);

    unsigned result = lookup(CELL_ID(var), env);
    ASSERT_EQ(CELL_ID(result), 42);
    PASS();
}

TEST(defvar_multiple)
{
    unsigned env = empty_environment();
    unsigned x = atom_from_string("x");
    unsigned y = atom_from_string("y");
    defvar(x, store(1), env);
    defvar(y, store(2), env);

    ASSERT_EQ(CELL_ID(lookup(CELL_ID(x), env)), 1);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(y), env)), 2);
    PASS();
}

TEST(defvar_overwrites)
{
    unsigned env = empty_environment();
    unsigned x = atom_from_string("x");
    defvar(x, store(1), env);
    defvar(x, store(2), env);

    ASSERT_EQ(CELL_ID(lookup(CELL_ID(x), env)), 2);
    PASS();
}

TEST(setvar_updates)
{
    unsigned env = empty_environment();
    unsigned x = atom_from_string("x");
    defvar(x, store(1), env);
    setvar(CELL_ID(x), store(99), env);

    ASSERT_EQ(CELL_ID(lookup(CELL_ID(x), env)), 99);
    PASS();
}

TEST(lookup_tracks_shadowing_aliases_and_collection)
{
    GC_GUARD;
    unsigned x = atom_from_string("lookup-shadow");
    gc_protect(&x);
    unsigned y = atom_from_string("lookup-alias");
    gc_protect(&y);
    unsigned global = empty_environment();
    gc_protect(&global);
    defvar(x, MAKE_FIXNUM(1), global);
    unsigned env = extend_env_empty(global);
    gc_protect(&env);
    defvar(y, MAKE_FIXNUM(0), env);
    int64_t id = CELL_ID(x);
    ASSERT_EQ(lookup(id, env), MAKE_FIXNUM(1));
    setvar(id, MAKE_FIXNUM(2), global);
    ASSERT_EQ(lookup_silent(id, env), MAKE_FIXNUM(2));
    defvar(x, MAKE_FIXNUM(3), env);
    ASSERT_EQ(lookup(id, env), MAKE_FIXNUM(3));
    ASSERT_EQ(lookup(id, global), MAKE_FIXNUM(2));
    defvar_alias(x, y, env_find_binding_cell(CELL_ID(y), env), env);
    ASSERT_EQ(lookup(id, env), MAKE_FIXNUM(0));
    setvar(CELL_ID(y), MAKE_FIXNUM(4), env);
    ASSERT_EQ(lookup(id, env), MAKE_FIXNUM(4));
    gc(0);
    ASSERT_EQ(lookup(id, env), MAKE_FIXNUM(4));
    ASSERT_EQ(lookup(id, global), MAKE_FIXNUM(2));
    PASS();
}

TEST(lookup_rejects_malformed_environment)
{
    unsigned x = atom_from_string("malformed-lookup");
    unsigned result = lookup(CELL_ID(x), store(1));

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(lookup_silent_rejects_malformed_frame)
{
    unsigned x = atom_from_string("malformed-silent-lookup");
    unsigned env = alloc_cons(store(1), 0);
    unsigned result = lookup_silent(CELL_ID(x), env);

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(environment_cycle_is_rejected)
{
    unsigned x = atom_from_string("cyclic-environment");
    unsigned frame = alloc_cons(0, 0);
    unsigned env = alloc_cons(frame, 0);
    cell_set_cdr(env, env);

    ASSERT_EQ(lookup_silent(CELL_ID(x), env), TOK_ERROR);
    ASSERT_EQ(env_find_binding_cell(CELL_ID(x), env), 0);
    ASSERT_EQ(setvar(CELL_ID(x), store(1), env), TOK_ERROR);
    PASS();
}

TEST(environment_frame_binding_cycle_is_rejected)
{
    unsigned x = atom_from_string("cyclic-frame-bindings");
    unsigned vars = alloc_cons(x, 0);
    cell_set_cdr(vars, vars);
    unsigned frame = alloc_cons(vars, alloc_cons(store(1), 0));
    unsigned env = alloc_cons(frame, 0);

    ASSERT_EQ(lookup_silent(CELL_ID(x), env), TOK_ERROR);
    ASSERT_EQ(env_find_binding_cell(CELL_ID(x), env), 0);
    ASSERT_EQ(setvar(CELL_ID(x), store(2), env), TOK_ERROR);
    ASSERT_EQ(defvar(x, store(3), env), TOK_ERROR);
    PASS();
}

TEST(acyclic_verdict_cache_does_not_leak_between_frames)
{
    // env_binding_list_acyclic memoizes its verdict per binding-list head
    // cell (it runs on every lookup and dominated the profile otherwise).
    // The hazard is cross-contamination: a cached "acyclic" verdict being
    // reused for a different frame, which would turn a corrupt environment
    // into a silently accepted one. Probe a healthy frame first so a verdict
    // is definitely cached, then confirm a cyclic frame is still rejected,
    // then confirm the healthy frame still resolves.
    unsigned good_var = atom_from_string("acyclic-cache-good");
    unsigned good_vars = alloc_cons(good_var, 0);
    unsigned good_frame = alloc_cons(good_vars, alloc_cons(store(42), 0));
    unsigned good_env = alloc_cons(good_frame, 0);

    ASSERT_EQ(CELL_ID(lookup_silent(CELL_ID(good_var), good_env)), 42);
    // Repeat: this one is served from the memo rather than a fresh walk.
    ASSERT_EQ(CELL_ID(lookup_silent(CELL_ID(good_var), good_env)), 42);

    unsigned bad_var = atom_from_string("acyclic-cache-bad");
    unsigned bad_vars = alloc_cons(bad_var, 0);
    cell_set_cdr(bad_vars, bad_vars);
    unsigned bad_frame = alloc_cons(bad_vars, alloc_cons(store(7), 0));
    unsigned bad_env = alloc_cons(bad_frame, 0);

    ASSERT_EQ(lookup_silent(CELL_ID(bad_var), bad_env), TOK_ERROR);
    ASSERT_EQ(env_find_binding_cell(CELL_ID(bad_var), bad_env), 0);
    // The rejection must be stable across repeats too, not just the first.
    ASSERT_EQ(lookup_silent(CELL_ID(bad_var), bad_env), TOK_ERROR);

    // The healthy frame must be unaffected by the corrupt one.
    ASSERT_EQ(CELL_ID(lookup_silent(CELL_ID(good_var), good_env)), 42);
    PASS();
}

TEST(setvar_rejects_malformed_environment)
{
    unsigned x = atom_from_string("malformed-setvar");
    unsigned result = setvar(CELL_ID(x), store(1), store(2));

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(env_find_binding_cell_rejects_malformed_environment)
{
    unsigned x = atom_from_string("malformed-env-find");
    unsigned result = env_find_binding_cell(CELL_ID(x), store(1));

    ASSERT_EQ(result, 0);
    PASS();
}

TEST(defvar_rejects_malformed_environment)
{
    unsigned x = atom_from_string("malformed-defvar");
    unsigned result = defvar(x, store(1), store(2));

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(environment_metadata_does_not_collide_with_hygiene_symbol)
{
    unsigned env = empty_environment();
    unsigned protected_name = atom_from_string("##protected##");
    unsigned another_name = atom_from_string("ordinary-after-protected");

    ASSERT(defvar(protected_name, store(1), env) != TOK_ERROR);
    ASSERT(!environment_is_immutable(env));
    ASSERT(defvar(another_name, store(2), env) != TOK_ERROR);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(another_name), env)), 2);
    PASS();
}

TEST(immutable_environment_is_detected_and_enforced)
{
    // environment_is_immutable now reads position 0 instead of scanning the
    // whole binding list. Public definitions are rejected, and private macro
    // bindings must be inserted after the marker rather than ahead of it.
    unsigned env = empty_environment();
    unsigned before = atom_from_string("immutable-before-marking");
    unsigned after = atom_from_string("immutable-after-marking");

    ASSERT(defvar(before, store(1), env) != TOK_ERROR);
    ASSERT(!environment_is_immutable(env));

    mark_immutable_environment(env);
    ASSERT(environment_is_immutable(env));

    // Bindings present before marking must remain visible...
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(before), env)), 1);
    // ...and no new public binding may be added.
    ASSERT_EQ(defvar(after, store(2), env), TOK_ERROR);
    ASSERT(environment_is_immutable(env));

    unsigned private_name = make_uninterned_symbol("immutable-after-marking");
    ASSERT(defvar(private_name, store(4), env) != TOK_ERROR);
    ASSERT(environment_is_immutable(env));
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(private_name), env)), 4);
    ASSERT_EQ(lookup_silent(CELL_ID(after), env), TOK_ERROR);
    ASSERT_EQ(defvar(after, store(5), env), TOK_ERROR);
    ASSERT_EQ(setvar(CELL_ID(before), store(6), env), TOK_ERROR);

    // Marking is idempotent and must not stack a second marker.
    mark_immutable_environment(env);
    ASSERT(environment_is_immutable(env));
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(before), env)), 1);

    // A sibling environment must be unaffected.
    unsigned other = empty_environment();
    ASSERT(!environment_is_immutable(other));
    ASSERT(defvar(after, store(3), other) != TOK_ERROR);
    PASS();
}

TEST(environment_rejects_malformed_r7rs_atoms)
{
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_ATOM;
    CELL_ID(bad) = INT64_MAX;
    unsigned spec = alloc_cons(atom_from_string("scheme"),
                               alloc_cons(bad, 0));
    unsigned specs = alloc_cons(spec, 0);

    unsigned result = environment_with_imports(default_environment(), specs);
    ASSERT_EQ(result, TOK_ERROR);

    unsigned source = empty_environment();
    unsigned frame = car(source);
    unsigned bad_vars = alloc_cons(bad, 0);
    unsigned bad_vals = alloc_cons(store(1), 0);
    cell_set_car(frame, bad_vars);
    cell_set_cdr(frame, bad_vals);
    unsigned valid_spec = alloc_cons(atom_from_string("scheme"),
                                     alloc_cons(atom_from_string("base"), 0));
    unsigned valid_specs = alloc_cons(valid_spec, 0);
    ASSERT(environment_with_imports(source, valid_specs) == TOK_ERROR);

    unsigned mismatch_source = empty_environment();
    unsigned mismatch_frame = car(mismatch_source);
    cell_set_car(mismatch_frame, alloc_cons(atom_from_string("+"),
                                            alloc_cons(atom_from_string("-"), 0)));
    cell_set_cdr(mismatch_frame, alloc_cons(store(1), 0));
    ASSERT(environment_with_imports(mismatch_source, valid_specs) == TOK_ERROR);
    PASS();
}

TEST(environment_validates_source_before_r7rs_name_filtering)
{
    unsigned source = empty_environment();
    unsigned frame = car(source);
    unsigned vars = alloc_cons(atom_from_string("+"), 0);
    cell_set_car(frame, vars);
    cell_set_cdr(vars, vars);

    unsigned only = alloc_cons(atom_from_string("only"),
                               alloc_cons(alloc_cons(atom_from_string("scheme"),
                                                    alloc_cons(atom_from_string("base"), 0)),
                                          alloc_cons(atom_from_string("+"), 0)));
    unsigned specs = alloc_cons(only, 0);
    ASSERT_EQ(environment_with_imports(source, specs), TOK_ERROR);
    PASS();
}

TEST(environment_imports_visible_shadowing_binding)
{
    unsigned outer = empty_environment();
    unsigned inner = empty_environment();
    unsigned plus = atom_from_string("+");
    unsigned spec = alloc_cons(atom_from_string("scheme"),
                               alloc_cons(atom_from_string("base"), 0));

    ASSERT(defvar(plus, store(1), outer) != TOK_ERROR);
    cell_set_cdr(inner, outer);
    ASSERT(defvar(plus, store(2), inner) != TOK_ERROR);

    unsigned result = environment_with_imports(inner, alloc_cons(spec, 0));
    ASSERT(result != TOK_ERROR);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(plus), result)), 2);
    PASS();
}

TEST(clone_environment_preserves_frame_order)
{
    unsigned outer = empty_environment();
    unsigned inner = empty_environment();
    unsigned x = atom_from_string("clone-shadow-x");
    unsigned y = atom_from_string("clone-outer-y");

    ASSERT(defvar(x, store(1), outer) != TOK_ERROR);
    ASSERT(defvar(y, store(3), outer) != TOK_ERROR);
    cell_set_cdr(inner, outer);
    ASSERT(defvar(x, store(2), inner) != TOK_ERROR);

    unsigned copy = clone_environment(inner);
    ASSERT(copy != TOK_ERROR);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(x), copy)), 2);
    ASSERT_EQ(CELL_ID(lookup(CELL_ID(y), copy)), 3);
    PASS();
}

TEST(lambda_params_validate_large_dotted_lists_by_symbol_identity)
{
    GC_GUARD;
    unsigned rest = make_uninterned_symbol("same-formal");
    gc_protect(&rest);
    unsigned ordinary = atom_from_string("same-formal");
    unsigned last = alloc_cons(ordinary, rest);
    gc_protect(&last);
    unsigned params = last;
    gc_protect(&params);
    for (unsigned i = 0; i < 64; i++) {
        unsigned symbol = make_uninterned_symbol("same-formal");
        params = alloc_cons(symbol, params);
    }

    unsigned nursery_before = ctx.nursery_ptr;
    ASSERT(lambda_params_valid(params));
    cell_set_cdr(last, car(params));
    ASSERT(!lambda_params_valid(params));
    ASSERT_EQ(ctx.nursery_ptr, nursery_before);
    PASS();
}

TEST(bind_params_simple)
{
    unsigned params =
        alloc_cons(atom_from_string("a"), alloc_cons(atom_from_string("b"), 0));
    unsigned args = alloc_cons(store(1), alloc_cons(store(2), 0));

    unsigned frame = bind_params(params, args);
    ASSERT(frame != 0);
    // Frame is (vars . vals)
    unsigned vars = car(frame);
    unsigned vals = cdr(frame);
    ASSERT_EQ(list_length(vars), 2);
    ASSERT_EQ(list_length(vals), 2);
    PASS();
}

TEST(bind_params_rejects_invalid_formals)
{
    unsigned params = alloc_cons(atom_from_string("x"), store(1));
    unsigned args = alloc_cons(store(1), 0);

    unsigned frame = bind_params(params, args);

    ASSERT_EQ(frame, TOK_ERROR);
    PASS();
}

TEST(procedure_arity_rejects_circular_closure_formals)
{
    GC_GUARD;
    unsigned params = alloc_cons(atom_from_string("arity-formal"), 0);
    gc_protect(&params);
    unsigned closure = make_typed_cell(BT_FUNCTION, params, 0);
    gc_protect(&closure);
    unsigned arity = procedure_arity_value(closure);
    ASSERT(IS_PAIR(arity));
    ASSERT_EQ(CELL_ID(car(arity)), 1);
    ASSERT_EQ(CELL_ID(cdr(arity)), 1);

    unsigned rest = atom_from_string("arity-rest-formal");
    cell_set_cdr(params, rest);
    arity = procedure_arity_value(closure);
    ASSERT(IS_PAIR(arity));
    ASSERT_EQ(CELL_ID(car(arity)), 1);
    ASSERT_EQ(cdr(arity), ctx.atom_false);

    cell_set_cdr(params, params);
    ASSERT_EQ(procedure_arity_value(closure), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "procedure-arity: circular formals");
    PASS();
}

TEST(bind_params_rejects_circular_formals)
{
    unsigned x = atom_from_string("circular-formal");
    unsigned params = alloc_cons(x, 0);
    cell_set_cdr(params, params);
    unsigned args = alloc_cons(store(1), 0);

    ASSERT_EQ(lambda_params_valid(params), false);
    ASSERT_EQ(bind_params(params, args), TOK_ERROR);
    PASS();
}

TEST(bind_params_rejects_duplicate_formals)
{
    unsigned x = atom_from_string("dup-formal");
    unsigned params = alloc_cons(x, alloc_cons(x, 0));
    unsigned args = alloc_cons(store(1), alloc_cons(store(2), 0));

    unsigned frame = bind_params(params, args);

    ASSERT_EQ(frame, TOK_ERROR);
    PASS();
}

TEST(bind_params_rest_only_collects_all_args)
{
    unsigned rest = atom_from_string("rest-only");
    unsigned args = alloc_cons(store(1), alloc_cons(store(2), 0));

    unsigned frame = bind_params(rest, args);

    ASSERT(frame != TOK_ERROR);
    ASSERT(IS_PAIR(car(frame)));
    ASSERT_EQ(car(car(frame)), rest);
    ASSERT(IS_PAIR(cdr(frame)));
    ASSERT_EQ(car(cdr(frame)), args);
    PASS();
}

TEST(mk_primop_test)
{
    unsigned p = mk_primop(PPLUS);
    ASSERT(CELL_TYPE(p) == BT_BUILTIN);
    ASSERT_EQ(CELL_ID(p), PPLUS);
    PASS();
}

TEST(default_environment_has_primitives)
{
    unsigned env = default_environment();
    GC_GUARD;
    gc_protect(&env);

    // Look up '+' primitive
    unsigned plus = atom_from_string("+");
    unsigned val = lookup(CELL_ID(plus), env);
    ASSERT(val != TOK_ERROR);
    ASSERT(CELL_TYPE(val) == BT_BUILTIN);
    ASSERT_EQ(CELL_ID(val), PPLUS);
    PASS();
}

// Every enum primitive_id has an entry: a designated-initializer gap would
// leave a NULL name, and apply_primitive_argv would check that primitive
// against a 0..0 arity.
TEST(primitive_table_is_well_formed)
{
    for (unsigned id = 0; id < PRIM_COUNT; id++) {
        const primitive_info *info = primitive_info_for(id);
        ASSERT(info == &primitive_table[id]);
        ASSERT(info->name != NULL);
        ASSERT(info->name[0] != '\0');
        ASSERT(info->who == NULL || info->who[0] != '\0');
        ASSERT(info->max_args == PRIM_ARGS_ANY ||
               info->min_args <= info->max_args);
        // An exact arity above 8 would be a typo: no primitive takes more
        // than 5 fixed arguments.
        ASSERT(info->min_args <= 8);
        ASSERT(info->max_args == PRIM_ARGS_ANY || info->max_args <= 8);
        // Foldable implies pure; a primitive the engines apply themselves
        // is neither foldable nor allocation-free, and never bootstrap-only.
        if (info->flags & PRIM_FOLDABLE)
            ASSERT(info->flags & PRIM_PURE);
        if (info->flags & PRIM_SPECIAL)
            ASSERT(!(info->flags & (PRIM_PURE | PRIM_NO_ALLOC |
                                    PRIM_BOOTSTRAP)));
        for (unsigned j = id + 1; j < PRIM_COUNT; j++)
            ASSERT(strcmp(info->name, primitive_table[j].name) != 0);
        for (const primitive_alias *a = primitive_aliases; a->name; a++)
            ASSERT(strcmp(info->name, a->name) != 0);
    }
    ASSERT(primitive_info_for(PRIM_COUNT) == NULL);

    for (const primitive_alias *a = primitive_aliases; a->name; a++) {
        ASSERT(a->prim < PRIM_COUNT);
        ASSERT(!(primitive_table[a->prim].flags & PRIM_BOOTSTRAP));
    }

    // A sample against the arities the implementations used to check
    // themselves.
    ASSERT_EQ(primitive_table[PCAR].min_args, 1);
    ASSERT_EQ(primitive_table[PCAR].max_args, 1);
    ASSERT_EQ(primitive_table[PPLUS].min_args, 0);
    ASSERT_EQ(primitive_table[PPLUS].max_args, PRIM_ARGS_ANY);
    ASSERT_EQ(primitive_table[PBYTEVECCOPYTO].min_args, 3);
    ASSERT_EQ(primitive_table[PBYTEVECCOPYTO].max_args, 5);
    ASSERT_EQ(primitive_table[PRECORDSET].min_args, 5);
    ASSERT_STR_EQ(primitive_error_name(&primitive_table[PMEMBER]), "member");
    ASSERT_STR_EQ(primitive_error_name(&primitive_table[PCAR]), "car");
    ASSERT(primitive_has_flag(PCAR, PRIM_NO_ALLOC | PRIM_FOLDABLE));
    ASSERT(!primitive_has_flag(PCONS, PRIM_FOLDABLE));
    ASSERT(primitive_has_flag(PCONS, PRIM_PURE));
    ASSERT(primitive_has_flag(PCALLCC, PRIM_SPECIAL));
    ASSERT(!primitive_has_flag(-1, PRIM_PURE));
    ASSERT(!primitive_has_flag(PRIM_COUNT, PRIM_PURE));

    PASS();
}

// Every table name is bound in a default environment to its own primitive,
// except the bootstrap-only ones, and every alias to its target.
TEST(primitive_table_names_are_bound)
{
    GC_GUARD;
    unsigned env = default_environment();
    gc_protect(&env);
    for (unsigned id = 0; id < PRIM_COUNT; id++) {
        unsigned sym = atom_from_string(primitive_table[id].name);
        unsigned val = lookup_silent(CELL_ID(sym), env);
        if (primitive_table[id].flags & PRIM_BOOTSTRAP) {
            ASSERT(val == TOK_ERROR);
            continue;
        }
        ASSERT(val != TOK_ERROR);
        ASSERT(IS_BUILTIN(val));
        ASSERT_EQ(CELL_ID(val), id);
    }
    for (const primitive_alias *a = primitive_aliases; a->name; a++) {
        unsigned sym = atom_from_string(a->name);
        unsigned val = lookup_silent(CELL_ID(sym), env);
        ASSERT(val != TOK_ERROR && IS_BUILTIN(val));
        ASSERT_EQ(CELL_ID(val), a->prim);
    }
    PASS();
}

// apply_primitive_argv rejects a wrong argument count from the table, in
// MIT's words. The builtin's hash number depends on what was hashed before,
// so only the text around it is checked.
static bool arity_message_is(const char *name, const char *rest)
{
    char prefix[128], suffix[256];
    snprintf(prefix, sizeof(prefix), "The procedure #[compiled-procedure ");
    snprintf(suffix, sizeof(suffix), " (\"%s\") %s] has been called with %s",
             name, name, rest);
    const char *msg = ctx.last_error;
    if (strncmp(msg, prefix, strlen(prefix)) != 0)
        return false;
    const char *tail = strstr(msg, suffix);
    return tail && strlen(tail) == strlen(suffix);
}

TEST(primitive_arity_checked_from_table)
{
    unsigned argv[8] = {0};
    ASSERT_EQ(apply_primitive_argv(PCAR, 0, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "car", "0 arguments; it requires exactly 1 argument."));
    ASSERT_EQ(apply_primitive_argv(PCONS, 3, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "cons", "3 arguments; it requires exactly 2 arguments."));
    ASSERT_EQ(apply_primitive_argv(PMEMBER, 1, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "%member", "1 argument; it requires exactly 2 arguments."));
    ASSERT_EQ(apply_primitive_argv(PRECORDTYPEP, 2, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "%record-type?", "2 arguments; it requires exactly 1 argument."));
    ASSERT_EQ(apply_primitive_argv(PVECSET, 2, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "vector-set!", "2 arguments; it requires exactly 3 arguments."));
    ASSERT_EQ(apply_primitive_argv(PNUM2STR, 3, argv), TOK_ERROR);
    ASSERT(arity_message_is(
        "number->string",
        "3 arguments; it requires between 1 and 2 arguments."));
    ASSERT_EQ(apply_primitive_argv(PMINUS, 0, argv), TOK_ERROR);
    ASSERT(arity_message_is("-",
                            "0 arguments; it requires at least 1 argument."));
    // The engines check the control primitives' counts the same way.
    ASSERT(primitive_check_argc(PAPPLY, 1)); // MIT: (apply f) is (f)
    ASSERT(!primitive_check_argc(PAPPLY, 0));
    ASSERT(arity_message_is(
        "apply", "0 arguments; it requires at least 1 argument."));
    ASSERT(!primitive_check_argc(PINTERACTIONENV, 1));
    ASSERT(arity_message_is("interaction-environment",
                            "1 argument; it requires exactly 0 arguments."));
    // ...and refuse to apply them as ordinary primitives.
    ASSERT_EQ(apply_primitive_argv(PEVAL, 2, argv), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "eval: must be applied by the evaluator");
    // Any number of arguments, including more than PRIM_ARGS_ANY.
    unsigned many[300];
    for (unsigned i = 0; i < 300; i++)
        many[i] = MAKE_FIXNUM(1);
    unsigned sum = apply_primitive_argv(PPLUS, 300, many);
    ASSERT(CELL_TYPE(sum) == BT_NUM);
    ASSERT_EQ(CELL_ID(sum), 300);
    PASS();
}

TEST(feature_table_is_well_formed)
{
    const char *const *features = feature_names();
    size_t count = feature_name_count();

    ASSERT(features != NULL);
    ASSERT(count > 0);
    ASSERT(features[count] == NULL);

    for (size_t i = 0; i < count; i++) {
        ASSERT(features[i] != NULL);
        ASSERT(features[i][0] != '\0');
        for (size_t j = i + 1; j < count; j++) {
            ASSERT(strcmp(features[i], features[j]) != 0);
        }
    }

    PASS();
}

TEST(cond_expand_rejects_malformed_and_requirement)
{
    unsigned req = alloc_cons(atom_from_string("and"), store(1));
    ASSERT(!cond_expand_requirement_satisfied(req));
    PASS();
}

TEST(cond_expand_rejects_malformed_or_requirement)
{
    unsigned req = alloc_cons(atom_from_string("or"), store(1));
    ASSERT(!cond_expand_requirement_satisfied(req));
    PASS();
}

TEST(cond_expand_rejects_recursive_requirement)
{
    unsigned req = alloc_cons(atom_from_string("and"), 0);
    unsigned args = alloc_cons(req, 0);
    cell_set_cdr(req, args);
    ASSERT(!cond_expand_requirement_satisfied(req));
    PASS();
}

// ============================================================================
// Context Tests - GC
// ============================================================================

TEST(gc_preserves_root)
{
    unsigned root = alloc_cons(store(42), 0);
    unsigned preserved = gc(root);
    ASSERT(preserved != 0);
    ASSERT_EQ(CELL_ID(car(preserved)), 42);
    PASS();
}

TEST(gc_preserves_list)
{
    unsigned lst =
        alloc_cons(store(1), alloc_cons(store(2), alloc_cons(store(3), 0)));
    unsigned preserved = gc(lst);
    ASSERT_EQ(list_length(preserved), 3);
    ASSERT_EQ(CELL_ID(car(preserved)), 1);
    ASSERT_EQ(CELL_ID(cadr(preserved)), 2);
    ASSERT_EQ(CELL_ID(caddr(preserved)), 3);
    PASS();
}

TEST(swept_small_payloads_are_reused_by_their_allocated_length)
{
    // Small vector and record payloads are kept for reuse when swept, filed
    // by the length the registry recorded at allocation - not by what the
    // payload says by then, which a malformed cell may have overwritten.
    unsigned v = make_vector(2, ctx.atom_true);
    vector_data *vd = GET_VECTOR_PTR(v);
    vd->len = 8; // claims more slots than the block holds
    minor_gc(0);
    ASSERT(!vector_is_registered(vd));
    GC_GUARD;
    unsigned w = make_vector(8, ctx.atom_false);
    gc_protect(&w);
    ASSERT(GET_VECTOR_PTR(w) != vd);
    unsigned u = make_vector(2, ctx.atom_false);
    gc_protect(&u);
    ASSERT(GET_VECTOR_PTR(u) == vd);
    ASSERT(vector_data_well_formed(GET_VECTOR_PTR(u)));
    ASSERT_EQ(vector_len(u), 2);
    ASSERT(vector_data_ptr(u)[0] == ctx.atom_false);
    ASSERT(vector_data_ptr(u)[1] == ctx.atom_false);
    PASS();
}

TEST(zero_filled_vector_clears_a_recycled_payload)
{
    unsigned original = make_vector(8, ctx.atom_true);
    vector_data *payload = GET_VECTOR_PTR(original);
    minor_gc(0);
    ASSERT(!vector_is_registered(payload));

    unsigned vec = make_vector(8, 0);
    ASSERT(IS_VECTOR(vec));
    ASSERT(GET_VECTOR_PTR(vec) == payload);
    for (unsigned i = 0; i < vector_len(vec); i++)
        ASSERT_EQ(vector_data_ptr(vec)[i], 0);
    PASS();
}

TEST(gc_preserves_vector)
{
    unsigned v = make_vector(3, store(42));
    unsigned root = alloc_cons(v, 0);
    unsigned preserved = gc(root);
    unsigned vec = car(preserved);
    ASSERT(CELL_TYPE(vec) == BT_VECTOR);
    ASSERT_EQ(vector_len(vec), 3);
    PASS();
}

TEST(gc_preserves_direct_vector_root)
{
    unsigned v = make_vector(3, store(42));
    unsigned preserved = gc(v);
    ASSERT(CELL_TYPE(preserved) == BT_VECTOR);
    ASSERT_EQ(vector_len(preserved), 3);
    for (unsigned i = 0; i < vector_len(preserved); i++) {
        unsigned elem = vector_data_ptr(preserved)[i];
        ASSERT(CELL_TYPE(elem) == BT_NUM);
        ASSERT_EQ(CELL_ID(elem), 42);
    }
    PASS();
}

TEST(gc_ignores_malformed_hash_table_payload)
{
    hash_table_data *ht = checked_malloc_size(sizeof(hash_table_data));
    ASSERT(ht != NULL);
    ht->size = 0;
    ht->capacity = 16;
    ht->equiv = HASH_EQUAL;
    ht->buckets = NULL;
    hash_table_register(ht);

    unsigned table = alloc();
    CELL_TYPE(table) = BT_HASHTABLE;
    CELL_PTR(table) = ht;

    unsigned preserved = gc(table);
    ASSERT(CELL_TYPE(preserved) == BT_HASHTABLE);
    ASSERT(GET_HASHTABLE_PTR(preserved) == ht);

    CELL_TYPE(preserved) = BT_FREE;
    CELL_PTR(preserved) = NULL;
    hash_table_unregister(ht);
    free(ht);
    PASS();
}

TEST(gc_ignores_malformed_vector_payload)
{
    unsigned vector = alloc();
    CELL_TYPE(vector) = BT_VECTOR;
    CELL_PTR(vector) = NULL;

    unsigned preserved = gc(vector);
    ASSERT(CELL_TYPE(preserved) == BT_VECTOR);
    ASSERT(GET_VECTOR_PTR(preserved) == NULL);

    CELL_PTR(preserved) = (void *)(uintptr_t)1;
    preserved = gc(preserved);
    ASSERT(CELL_TYPE(preserved) == BT_VECTOR);
    ASSERT(GET_VECTOR_PTR(preserved) == (void *)(uintptr_t)1);

    PASS();
}

// ============================================================================
// Records
// ============================================================================

static unsigned test_symbol(const char *name)
{
    unsigned sym = alloc();
    CELL_TYPE(sym) = BT_ATOM;
    CELL_ID(sym) = intern(name);
    return sym;
}

// A record type named name with the given fields, as %make-record-type makes.
static unsigned test_record_type(const char *name, const char *first_field,
                                 const char *second_field)
{
    GC_GUARD;
    unsigned fields = 0;
    gc_protect(&fields);
    // Each symbol is made before fields is read: argument evaluation order
    // is unspecified, and the allocation can move the list.
    if (second_field) {
        unsigned field = test_symbol(second_field);
        fields = alloc_cons(field, fields);
    }
    if (first_field) {
        unsigned field = test_symbol(first_field);
        fields = alloc_cons(field, fields);
    }
    unsigned name_symbol = test_symbol(name);
    return make_record_type(name_symbol, fields, 0);
}

TEST(vm_record_access_reuses_the_operand_slots)
{
    GC_GUARD;
    unsigned rtd = test_record_type("<vm-test>", "value", NULL);
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    gc_protect(&rec);
    vector_set_elem(rec, RECORD_FIELDS_START, ctx.atom_true);

    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned sentinel = code_add_const(code, ctx.atom_false);
    unsigned obj = code_add_const(code, rec);
    unsigned type = code_add_const(code, rtd);
    unsigned index = code_add_const(code, store(0));
    const unsigned words[] = {
        OP_CONST, sentinel,
        OP_CONST, obj, OP_CONST, type, OP_RECORDOF,
        OP_CONST, obj, OP_CONST, type, OP_CONST, index, OP_CONST, sentinel,
        OP_RECORDREF, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    unsigned result = vm_run(&vm, code, empty_environment());
    ASSERT_EQ(result, ctx.atom_true);
    ASSERT_EQ(vm.sp, 3);
    ASSERT_EQ(vm.stack[0], ctx.atom_false);
    ASSERT_EQ(vm.stack[1], ctx.atom_true);
    ASSERT_EQ(vm.stack[2], ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    PASS();
}

static char *test_write_to_string(unsigned obj, bool display)
{
    char *buf = NULL;
    size_t len = 0;
    FILE *mem = open_memstream(&buf, &len);
    if (!mem)
        return NULL;
    if (display)
        display_obj_port(obj, mem);
    else
        write_obj_port(obj, mem);
    fclose(mem);
    return buf;
}

TEST(gc_preserves_record_and_its_type)
{
    GC_GUARD;
    unsigned rtd = test_record_type("point", "x", "y");
    ASSERT(record_type_well_formed(rtd));
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    ASSERT(IS_RECORD(rec));
    gc_protect(&rec);
    unsigned number = store(1000);
    vector_set_elem(rec, RECORD_FIELDS_START, number);
    unsigned text = make_string_copy("field");
    vector_set_elem(rec, RECORD_FIELDS_START + 1, text);
    // Only a list reaches the record; the type only through the record.
    unsigned root = alloc_cons(rec, 0);
    gc_unprotect(2);
    root = gc(root);
    rec = car(root);
    ASSERT(IS_RECORD(rec));
    rtd = record_rtd(rec);
    ASSERT(rtd != 0 && IS_RECORD_TYPE(rtd));
    ASSERT_STR_EQ(record_type_name_string(rtd), "point");
    ASSERT_EQ(record_type_field_count(rtd), 2);
    unsigned *fields = vector_data_ptr(rec);
    ASSERT(IS_NUM(fields[RECORD_FIELDS_START]));
    ASSERT_EQ(CELL_ID(fields[RECORD_FIELDS_START]), 1000);
    ASSERT(IS_STRING(fields[RECORD_FIELDS_START + 1]));
    ASSERT_STR_EQ(GET_STRING_PTR(fields[RECORD_FIELDS_START + 1]), "field");
    unsigned names[1] = {rtd};
    unsigned list = apply_primitive_argv(PRECORDTYPEFIELDNAMES, 1, names);
    ASSERT_EQ(list_length(list), 2);
    ASSERT(IS_ATOM(car(list)) && CELL_ID(car(list)) == intern("x"));
    PASS();
}

// The minor collection finds old-to-young references through the dirty-card
// scan, which goes through gc_scan_cell. A record left out of it keeps its
// nursery referent's index after the nursery is reclaimed.
TEST(old_record_set_to_nursery_object_survives_minor_gc)
{
    GC_GUARD;
    unsigned rtd = test_record_type("box", "value", NULL);
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    gc_protect(&rec);
    minor_gc(0);
    ASSERT(is_in_old_gen(rec));
    ASSERT(is_in_old_gen(rtd));

    unsigned who = test_symbol("set-box!");
    gc_protect(&who);
    unsigned head = store(12345);
    gc_protect(&head);
    unsigned tail = store(67890);
    gc_protect(&tail);
    unsigned fresh = alloc_cons(head, tail);
    gc_unprotect(2);
    ASSERT(is_in_nursery(fresh));
    // store(0) is a cached cell: nothing here allocates.
    unsigned args[5] = {rec, rtd, store(0), fresh, who};
    ASSERT(apply_primitive_argv(PRECORDSET, 5, args) == CELL_UNSPECIFIC);
    // Nothing else refers to the pair now: no root, only the old record.
    unsigned majors = ctx.major_gc_count;
    unsigned minors = ctx.minor_gc_count;
    minor_gc(0);
    ASSERT_EQ(ctx.major_gc_count, majors);
    ASSERT_EQ(ctx.minor_gc_count, minors + 1);

    unsigned value = vector_data_ptr(rec)[RECORD_FIELDS_START];
    ASSERT(!is_in_nursery(value));
    ASSERT(IS_PAIR(value));
    ASSERT(IS_NUM(car(value)) && CELL_ID(car(value)) == 12345);
    ASSERT(IS_NUM(cdr(value)) && CELL_ID(cdr(value)) == 67890);
    unsigned ref_args[4] = {rec, rtd, store(0), who};
    ASSERT_EQ(apply_primitive_argv(PRECORDREF, 4, ref_args), value);
    PASS();
}

// Records are a type of their own: no vector operation accepts one, and
// equal? compares them by identity.
TEST(records_are_disjoint_from_vectors)
{
    GC_GUARD;
    unsigned rtd = test_record_type("point", "x", "y");
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    gc_protect(&rec);
    unsigned twin = make_record(rtd);
    gc_protect(&twin);
    unsigned one[1] = {rec};
    ASSERT_EQ(apply_primitive_argv(PVECTORP, 1, one), ctx.atom_false);
    ASSERT_EQ(apply_primitive_argv(PVECLEN, 1, one), TOK_ERROR);
    unsigned ref[2] = {rec, store(0)};
    ASSERT_EQ(apply_primitive_argv(PVECREF, 2, ref), TOK_ERROR);
    one[0] = rtd;
    ASSERT_EQ(apply_primitive_argv(PVECTORP, 1, one), ctx.atom_false);
    ASSERT(deep_equal(rec, rec));
    ASSERT(!deep_equal(rec, twin));
    ASSERT_STR_EQ(type_name(rec), "point");
    ASSERT_STR_EQ(type_name(rtd), "record-type");
    // A record whose payload is not a registered vector is rejected.
    unsigned bad = alloc();
    CELL_TYPE(bad) = BT_RECORD;
    CELL_PTR(bad) = NULL;
    ASSERT_EQ(record_rtd(bad), 0);
    unsigned of[2] = {bad, rtd};
    ASSERT_EQ(apply_primitive_argv(PRECORDOFP, 2, of), ctx.atom_false);
    char *text = test_write_to_string(bad, false);
    ASSERT(text != NULL);
    ASSERT_STR_EQ(text, "[invalid-record]");
    free(text);
    unsigned preserved = gc(bad);
    ASSERT(CELL_TYPE(preserved) == BT_RECORD);
    CELL_TYPE(preserved) = BT_FREE;
    PASS();
}

TEST(writer_prints_records_with_stable_hash_numbers)
{
    GC_GUARD;
    unsigned rtd = test_record_type("<pt>", "a", NULL);
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    gc_protect(&rec);
    char *first = test_write_to_string(rec, false);
    ASSERT(first != NULL);
    ASSERT(strncmp(first, "#[pt ", 5) == 0);
    unsigned number = object_hash_number(rec);
    ASSERT(number > 0);
    char expected[64];
    snprintf(expected, sizeof(expected), "#[pt %u]", number);
    ASSERT_STR_EQ(first, expected);
    free(first);
    // The number follows the object through a collection.
    gc(0);
    char *again = test_write_to_string(rec, true);
    ASSERT(again != NULL);
    ASSERT_STR_EQ(again, expected);
    free(again);
    char *type_text = test_write_to_string(rtd, false);
    ASSERT(type_text != NULL);
    snprintf(expected, sizeof(expected), "#[record-type %u pt]",
             object_hash_number(rtd));
    ASSERT_STR_EQ(type_text, expected);
    ASSERT(object_hash_number(rtd) == number + 1);
    free(type_text);
    PASS();
}

// The sweep frees an unreachable record's payload together with its
// object-hash entry, so a later payload at the same address starts fresh.
TEST(gc_sweep_frees_record_payload_and_hash_number)
{
    GC_GUARD;
    unsigned rtd = test_record_type("temp", "a", NULL);
    gc_protect(&rtd);
    unsigned rec = make_record(rtd);
    vector_data *payload = GET_VECTOR_PTR(rec);
    unsigned number = object_hash_number(rec);
    ASSERT(number > 0);
    rec = 0;
    gc(0);
    ASSERT(!vector_is_registered(payload));
    for (int i = 0; i < 64; i++) {
        unsigned other = make_record(rtd);
        ASSERT(object_hash_number(other) > number);
    }
    PASS();
}

TEST(user_environment_is_top_level_though_not_outermost)
{
    GC_GUARD;
    unsigned saved_sys = ctx.global_environment;
    unsigned saved_user = ctx.user_environment;
    gc_protect(&saved_sys);
    gc_protect(&saved_user);
    unsigned sys = empty_environment();
    gc_protect(&sys);
    unsigned user = extend_env_empty(sys);
    gc_protect(&user);
    unsigned local = extend_env_empty(user);
    gc_protect(&local);
    unsigned var = test_symbol("envsep-c-name");
    gc_protect(&var);

    // Before main.c sets them, both fall back.
    ctx.global_environment = 0;
    ctx.user_environment = 0;
    ASSERT_EQ(interaction_environment(local), local);
    ASSERT(!env_is_toplevel(user));
    ASSERT_EQ(env_toplevel(local), sys);

    ctx.global_environment = sys;
    ctx.user_environment = user;
    ASSERT_EQ(interaction_environment(local), user);
    ASSERT_EQ(exception_state_env(local), sys);
    ASSERT(env_is_toplevel(sys));
    ASSERT(env_is_toplevel(user));
    ASSERT(!env_is_toplevel(local));
    ASSERT_EQ(env_toplevel(local), user);
    ASSERT_EQ(env_toplevel(user), user);
    ASSERT_EQ(env_toplevel(sys), sys);

    // A define in the system frame, then one shadowing it in the user frame:
    // the user's is found from the user side only, and as a top-level define
    // it does not make the name dynamic for the lookup caches.
    ASSERT(defvar(var, store(1), sys) != TOK_ERROR);
    uint64_t stamp = env_binding_stamp(CELL_ID(var));
    ASSERT(defvar(var, store(2), user) != TOK_ERROR);
    ASSERT(env_binding_stamp(CELL_ID(var)) != stamp);
    ASSERT(!env_binding_dynamic(CELL_ID(var)));
    ASSERT_EQ(lookup_silent(CELL_ID(var), local), store(2));
    ASSERT_EQ(lookup_silent(CELL_ID(var), sys), store(1));

    ctx.global_environment = saved_sys;
    ctx.user_environment = saved_user;
    PASS();
}

TEST(vm_raise_passes_the_original_stack_argument)
{
    GC_GUARD;
    unsigned saved_env = ctx.global_environment;
    gc_protect(&saved_env);
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned handler = test_symbol("*current-exception-handler*");
    gc_protect(&handler);
    ASSERT(defvar(handler, mk_primop(PNOT), env) != TOK_ERROR);

    code_object *code = code_new();
    ASSERT(code != NULL);
    unsigned value = code_add_const(code, ctx.atom_false);
    const unsigned words[] = {
        OP_CONST, value, OP_CONST, value, OP_PRIM, PRAISENOW, 1, OP_HALT,
    };
    for (unsigned i = 0; i < sizeof(words) / sizeof(*words); i++)
        code_emit(code, words[i]);

    vm_state vm;
    vm_init(&vm);
    ctx.global_environment = env;
    unsigned result = vm_run(&vm, code, env);
    ctx.global_environment = saved_env;
    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error,
                  "VM error: handler returned from non-continuable exception");
    ASSERT_EQ(vm.sp, 2);
    ASSERT_EQ(vm.stack[0], ctx.atom_false);
    ASSERT_EQ(vm.stack[1], ctx.atom_true);
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(vm_does_not_call_the_error_handler_without_its_argument)
{
    GC_GUARD;
    unsigned saved_env = ctx.global_environment;
    gc_protect(&saved_env);
    unsigned env = empty_environment();
    gc_protect(&env);
    unsigned handler = test_symbol("*current-exception-handler*");
    gc_protect(&handler);
    ASSERT(defvar(handler, mk_primop(PNOT), env) != TOK_ERROR);

    unsigned fields = 0;
    gc_protect(&fields);
    const char *names[] = {"irritants", "message", "kind"};
    for (unsigned i = 0; i < sizeof(names) / sizeof(*names); i++) {
        unsigned field = test_symbol(names[i]);
        fields = alloc_cons(field, fields);
    }
    unsigned name = test_symbol("condition");
    unsigned rtd = make_record_type(name, fields, 0);
    ASSERT_EQ(ctx.builtin_record_types[BRT_CONDITION], 0);
    ctx.builtin_record_types[BRT_CONDITION] = rtd;

    code_object *code = code_new();
    ASSERT(code != NULL);
    code->use_locals = true;
    code_emit(code, OP_RESERVE_LOCALS);
    code_emit(code, VM_MAX_STACK_SIZE - 1);
    code_emit(code, OP_CONST);
    code_emit(code, code_add_const(code, store(42)));
    code_emit(code, OP_LETREC_DONE);
    code_emit(code, OP_HALT);

    vm_state vm;
    vm_init(&vm);
    ctx.global_environment = env;
    unsigned result = vm_run(&vm, code, env);
    ctx.global_environment = saved_env;
    ctx.builtin_record_types[BRT_CONDITION] = 0;
    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: stack overflow");
    ASSERT(vm.code == code);
    ASSERT_EQ(vm.fp, 0);
    ASSERT_EQ(vm.sp, VM_MAX_STACK_SIZE);
    ASSERT_EQ(vm.stack[vm.sp - 1], MAKE_FIXNUM(42));
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(make_error_object_needs_a_condition_type)
{
    GC_GUARD;
    ASSERT_EQ(ctx.builtin_record_types[BRT_CONDITION], 0);
    ASSERT_EQ(make_error_object_c("boom"), TOK_ERROR);
    unsigned fields = 0;
    gc_protect(&fields);
    const char *names[3] = {"irritants", "message", "kind"};
    for (int i = 0; i < 3; i++) {
        unsigned field = test_symbol(names[i]);
        fields = alloc_cons(field, fields);
    }
    unsigned name = test_symbol("condition");
    unsigned rtd = make_record_type(name, fields, 0);
    ctx.builtin_record_types[BRT_CONDITION] = rtd;
    unsigned condition = make_error_object_c("boom");
    ASSERT(IS_RECORD(condition));
    ASSERT(record_rtd(condition) == ctx.builtin_record_types[BRT_CONDITION]);
    unsigned *data = vector_data_ptr(condition);
    ASSERT(IS_ATOM(data[RECORD_FIELDS_START]) &&
           CELL_ID(data[RECORD_FIELDS_START]) == intern("error"));
    ASSERT_STR_EQ(GET_STRING_PTR(data[RECORD_FIELDS_START + 1]), "boom");
    ASSERT_EQ(data[RECORD_FIELDS_START + 2], 0);
    char *text = test_write_to_string(condition, false);
    ASSERT(text != NULL);
    char expected[64];
    snprintf(expected, sizeof(expected), "#[condition %u \"simple-error\"]",
             object_hash_number(condition));
    ASSERT_STR_EQ(text, expected);
    free(text);
    ctx.builtin_record_types[BRT_CONDITION] = 0;
    PASS();
}

// A char-set as stdlib.scm builds it: a (kind payload) record of the type
// registered as BRT_CHAR_SET.
static unsigned test_char_set(unsigned rtd, const char *kind, unsigned payload)
{
    GC_GUARD;
    gc_protect(&rtd);
    gc_protect(&payload);
    unsigned kind_symbol = test_symbol(kind);
    gc_protect(&kind_symbol);
    unsigned set = make_record(rtd);
    vector_set_elem(set, RECORD_FIELDS_START, kind_symbol);
    vector_set_elem(set, RECORD_FIELDS_START + 1, payload);
    return set;
}

// ((start . end)) as a freshly allocated range list.
static unsigned test_range_list(int64_t start, int64_t end)
{
    unsigned range = alloc_cons(store(start), store(end));
    return alloc_cons(range, 0);
}

TEST(equal_compares_char_sets_by_contents)
{
    GC_GUARD;
    unsigned rtd = test_record_type("char-set", "kind", "payload");
    gc_protect(&rtd);
    unsigned other_rtd = test_record_type("other", "kind", "payload");
    gc_protect(&other_rtd);
    unsigned payload = test_range_list(97, 99);
    gc_protect(&payload);
    unsigned same = 0, different = 0, other = 0, pred_a = 0, pred_b = 0;
    gc_protect(&same);
    gc_protect(&different);
    gc_protect(&other);
    gc_protect(&pred_a);
    gc_protect(&pred_b);
    unsigned a = test_char_set(rtd, "ranges", payload);
    gc_protect(&a);
    unsigned b = test_range_list(97, 99);
    gc_protect(&b);
    b = test_char_set(rtd, "ranges", b);
    // Unregistered, a char-set is a record like any other: equal? only to
    // itself.
    ASSERT(deep_equal(a, a));
    ASSERT(!deep_equal(a, b));
    ctx.builtin_record_types[BRT_CHAR_SET] = rtd;
    ASSERT(deep_equal(a, b));
    different = test_range_list(97, 100);
    different = test_char_set(rtd, "ranges", different);
    ASSERT(!deep_equal(a, different));
    // Same payload, other kind; same fields, other record type.
    other = test_char_set(rtd, "predicate", payload);
    ASSERT(!deep_equal(a, other));
    other = test_char_set(other_rtd, "ranges", payload);
    ASSERT(!deep_equal(a, other));
    ASSERT(!deep_equal(other, a));
    // A predicate-based set's payload is a procedure: only the very same one
    // makes two sets equal.
    unsigned proc = mk_primop(PCAR);
    gc_protect(&proc);
    pred_a = test_char_set(rtd, "predicate", proc);
    pred_b = test_char_set(rtd, "predicate", proc);
    ASSERT(deep_equal(pred_a, pred_b));
    unsigned other_proc = mk_primop(PCDR);
    pred_b = test_char_set(rtd, "predicate", other_proc);
    ASSERT(!deep_equal(pred_a, pred_b));
    ctx.builtin_record_types[BRT_CHAR_SET] = 0;
    PASS();
}

TEST(gc_stress_many_allocations)
{
    // Allocate a long list of numbers
    unsigned lst = 0;
    for (int i = 0; i < 1000; i++) {
        lst = alloc_cons(store(i), lst);
    }
    // GC should preserve all of them
    lst = gc(lst);
    ASSERT_EQ(list_length(lst), 1000);
    // Verify first and last values
    ASSERT_EQ(CELL_ID(car(lst)), 999);
    for (int i = 0; i < 999; i++) {
        lst = cdr(lst);
    }
    ASSERT_EQ(CELL_ID(car(lst)), 0);
    PASS();
}

TEST(gc_stress_deep_nesting)
{
    // Create deeply nested structure: ((((1))))
    unsigned x = store(42);
    for (int i = 0; i < 100; i++) {
        x = alloc_cons(x, 0);
    }
    x = gc(x);
    // Navigate down and verify
    for (int i = 0; i < 100; i++) {
        ASSERT(CELL_TYPE(x) == BT_CONS);
        x = car(x);
    }
    ASSERT_EQ(CELL_TYPE(x), BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(gc_stress_multiple_collections)
{
    unsigned root = alloc_cons(store(1), alloc_cons(store(2), 0));
    // Run GC multiple times
    for (int i = 0; i < 10; i++) {
        root = gc(root);
        ASSERT_EQ(list_length(root), 2);
        ASSERT_EQ(CELL_ID(car(root)), 1);
        ASSERT_EQ(CELL_ID(cadr(root)), 2);
    }
    PASS();
}

TEST(gc_preserves_permanent_atoms)
{
    // Permanent atoms should have same cell IDs after GC
    unsigned root = alloc_cons(ctx.atom_true, 0);
    unsigned before_true = ctx.atom_true;
    unsigned before_quote = ctx.atom_quote;
    root = gc(root);
    ASSERT(root != 0);
    ASSERT_EQ(ctx.atom_true, before_true);
    ASSERT_EQ(ctx.atom_quote, before_quote);
    ASSERT_EQ(ctx.atom_true, CELL_ATOM_TRUE);
    PASS();
}

TEST(gc_heap_usage_percent)
{
    // heap_usage_percent should return a valid percentage
    int usage = heap_usage_percent();
    ASSERT(usage >= 0 && usage <= 100);
    // After GC with minimal data, usage should decrease
    unsigned root = alloc_cons(store(1), 0);
    root = gc(root);
    ASSERT(root != 0);
    int usage_after = heap_usage_percent();
    ASSERT(usage_after >= 0 && usage_after <= 100);
    PASS();
}

TEST(gc_maybe_gc_threshold)
{
    unsigned root = alloc_cons(store(1), 0);
    // With low threshold, should trigger GC
    root = maybe_gc(root, 0); // 0% threshold = always GC
    ASSERT(root != 0);
    ASSERT_EQ(CELL_ID(car(root)), 1);
    PASS();
}

TEST(code_patch_rechecks_changed_jump_targets_only)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_JUMP);
    code_emit(code, 2);
    code_emit(code, OP_HALT);

    GC_GUARD;
    unsigned env = empty_environment();
    gc_protect(&env);
    vm_state vm;
    vm_init(&vm);
    ASSERT_EQ(vm_run(&vm, code, env), 0);
    ASSERT(code->verified);
    code_patch(code, 1, 2);
    ASSERT(code->verified);

    code_patch(code, 1, 1); // this offset is an operand
    ASSERT(!code->verified);
    ASSERT_EQ(vm_run(&vm, code, env), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "VM error: invalid bytecode");
    vm_free(&vm);
    code_free(code);
    PASS();
}

TEST(code_truncate_clears_verification_and_children)
{
    code_object *parent = code_new();
    code_object *child = code_new();
    ASSERT(parent != NULL && child != NULL);
    code_emit(child, OP_HALT);
    code_add_child(parent, child);
    code_emit(parent, OP_CLOSURE);
    code_emit(parent, 0);
    code_emit(parent, OP_HALT);
    vm_state vm;
    vm_init(&vm);
    ASSERT(vm_run(&vm, parent, empty_environment()) != TOK_ERROR);
    ASSERT(parent->verified);
    code_truncate(parent, parent->code_len, 0);
    ASSERT(parent->verified);
    ASSERT_EQ(parent->children_len, 0);
    ASSERT_EQ(vm_run(&vm, parent, empty_environment()), TOK_ERROR);
    vm_free(&vm);

    code_truncate(parent, 1, 0);

    ASSERT_EQ(parent->code_len, 1);
    ASSERT_EQ(parent->children_len, 0);
    ASSERT(!parent->verified);
    code_free(parent);
    code_free(child);
    PASS();
}

TEST(code_note_line_drops_a_same_offset_replacement_matching_the_previous_line)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 10);
    code_emit(code, OP_HALT);
    code_note_line(code, 20);
    ASSERT_EQ(code_line_at(code, 1), 20);
    code_note_line(code, 10);
    ASSERT_EQ(code->source->line_table_len, 2);
    ASSERT_EQ(code_line_at(code, 1), 10);
    code_emit(code, OP_HALT);
    code_note_line(code, 30);
    ASSERT_EQ(code_line_at(code, 2), 30);
    code_free(code);
    PASS();
}

TEST(code_note_line_replaces_a_full_tables_last_entry_before_growing)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 1);
    code_source *src = code->source;
    ASSERT(src != NULL);
    unsigned initial_cap = src->line_table_cap;
    while (src->line_table_len < initial_cap) {
        code_emit(code, OP_HALT);
        code_note_line(code, code->code_len + 1);
    }

    code_note_line(code, 100);
    ASSERT_EQ(src->line_table_cap, initial_cap);
    ASSERT_EQ(src->line_table_len, initial_cap);
    ASSERT_EQ(code_line_at(code, code->code_len), 100);

    code_emit(code, OP_HALT);
    code_note_line(code, 101);
    ASSERT(src->line_table_cap > initial_cap);
    ASSERT_EQ(src->line_table_len, initial_cap + 2);
    ASSERT_EQ(code_line_at(code, code->code_len - 1), 100);
    ASSERT_EQ(code_line_at(code, code->code_len), 101);
    code_free(code);
    PASS();
}

TEST(code_line_lookup_uses_the_last_entry_at_or_before_the_offset)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code->source_line = 10;
    for (unsigned i = 0; i < 100; i++) {
        code_emit(code, OP_HALT);
        code_emit(code, OP_HALT);
        code_note_line(code, 100 + i);
    }
    code_source *src = code->source;
    ASSERT(src && src->line_table_len == 200);
    src->line_table[100] = src->line_table[98]; // a relocated pair of entries

    ASSERT_EQ(code_line_at(code, 0), 10);
    ASSERT_EQ(code_line_at(code, 2), 100);
    ASSERT_EQ(code_line_at(code, 99), 148);
    ASSERT_EQ(code_line_at(code, 100), 150);
    ASSERT_EQ(code_line_at(code, 103), 150);
    ASSERT_EQ(code_line_at(code, UINT_MAX), 199);
    code_truncate(code, 100, 0);
    ASSERT_EQ(src->line_table_len, 102);
    ASSERT_EQ(code_line_at(code, 100), 150);
    ASSERT_EQ(code_line_at(code, UINT_MAX), 150);
    code_free(code);
    PASS();
}

TEST(code_truncate_keeps_the_replacement_line_and_discards_later_lines)
{
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_note_line(code, 10);
    code_emit(code, OP_HALT);
    code_note_line(code, 20);
    code_emit(code, OP_HALT);
    code_note_line(code, 30);
    code_emit(code, OP_HALT);

    code_truncate(code, 1, 0);
    code_emit(code, OP_HALT);
    code_emit(code, OP_HALT);
    ASSERT_EQ(code_line_at(code, 0), 10);
    ASSERT_EQ(code_line_at(code, 1), 20);
    ASSERT_EQ(code_line_at(code, 2), 20);

    code_note_line(code, 20);
    ASSERT_EQ(code->source->line_table_len, 4);
    code_note_line(code, 40);
    code_note_line(code, 50);
    ASSERT_EQ(code->source->line_table_len, 6);
    ASSERT_EQ(code_line_at(code, code->code_len), 50);
    code_free(code);
    PASS();
}

TEST(peephole_optimize_prim_tail_flag_survives)
{
    // The tail flag lives in OP_PRIM's argc operand; it is data, not a jump
    // target, and compaction must copy it unchanged.
    code_object *code = code_new();
    ASSERT(code != NULL);
    code_emit(code, OP_CONST);
    code_emit(code, 0);
    code_emit(code, OP_POP);
    code_emit(code, OP_PRIM);
    code_emit(code, 18);
    code_emit(code, 2u | PRIM_TAIL_FLAG);
    code_emit(code, OP_RETURN);

    peephole_optimize(code);

    ASSERT_EQ(code->code_len, 4);
    ASSERT_EQ(code->code[0], OP_PRIM);
    ASSERT_EQ(code->code[2], 2u | PRIM_TAIL_FLAG);
    code_free(code);
    PASS();
}

// ============================================================================
// Main
// ============================================================================

// ----------------------------------------------------------------------------
// External payload tracking (context.c): the collectors free dead cells'
// payloads from the young/old external lists instead of walking every cell.
// ----------------------------------------------------------------------------

// Collect twice so that no cell left over by an earlier test is in a range
// the verifier walks: the second collection copies only what is live.
static void settle_heap_for_external_tests(void)
{
    gc(0);
    gc(0);
}

static unsigned test_vector(unsigned len)
{
    return make_vector(len, ctx.atom_false);
}

TEST(external_payload_freed_when_nursery_cell_dies_in_minor_gc)
{
    settle_heap_for_external_tests();
    gc_set_verify_external(true);
    unsigned vec = test_vector(3);
    vector_data *payload = GET_VECTOR_PTR(vec);
    unsigned str = make_string_copy("dies young");
    char *text = GET_STRING_PTR(str);
    ASSERT(is_in_nursery(vec) && is_in_nursery(str));
    ASSERT(gc_tracked_external_count(true) >= 2);
    minor_gc(0);
    gc_set_verify_external(false);
    ASSERT(!vector_is_registered(payload));
    ASSERT(!string_is_registered(text));
    ASSERT_EQ(gc_tracked_external_count(true), 0);
    PASS();
}

TEST(external_payload_follows_promotion_and_dies_in_major_gc)
{
    settle_heap_for_external_tests();
    unsigned old_before = gc_tracked_external_count(false);
    gc_set_verify_external(true);
    GC_GUARD;
    unsigned vec = test_vector(4);
    gc_protect(&vec);
    vector_data *payload = GET_VECTOR_PTR(vec);
    unsigned big = store_bignum(bn_from_string("123456789012345678901234567890",
                                               10));
    gc_protect(&big);
    bignum *digits = (bignum *)CELL_PTR(big);
    ASSERT(is_in_nursery(vec) && is_in_nursery(big));

    minor_gc(0);
    ASSERT(is_in_old_gen(vec) && is_in_old_gen(big));
    ASSERT(GET_VECTOR_PTR(vec) == payload);
    ASSERT(vector_is_registered(payload));
    ASSERT(bignum_is_registered(digits));
    ASSERT_EQ(gc_tracked_external_count(true), 0);
    ASSERT(gc_tracked_external_count(false) >= old_before + 2);

    // Still reachable: a major collection keeps both and their payloads.
    gc(0);
    ASSERT(GET_VECTOR_PTR(vec) == payload);
    ASSERT(vector_is_registered(payload));
    ASSERT(bignum_is_registered(digits));
    ASSERT(gc_tracked_external_count(false) >= old_before + 2);

    // Unreachable: the next major collection frees them.
    vec = 0;
    big = 0;
    gc(0);
    gc_set_verify_external(false);
    ASSERT(!vector_is_registered(payload));
    ASSERT(!bignum_is_registered(digits));
    ASSERT_EQ(gc_tracked_external_count(false), old_before);
    PASS();
}

TEST(external_payload_of_nursery_cell_freed_by_major_gc)
{
    settle_heap_for_external_tests();
    gc_set_verify_external(true);
    unsigned str = make_string_copy("never promoted");
    char *text = GET_STRING_PTR(str);
    GC_GUARD;
    unsigned kept = make_string_copy("kept");
    gc_protect(&kept);
    char *kept_text = GET_STRING_PTR(kept);
    gc(0);
    gc_set_verify_external(false);
    ASSERT(!string_is_registered(text));
    ASSERT(string_is_registered(kept_text));
    ASSERT(GET_STRING_PTR(kept) == kept_text);
    ASSERT_EQ(gc_tracked_external_count(true), 0);
    PASS();
}

// Noting a cell twice, or noting one that owns nothing, must not free a
// payload twice or keep anything alive.
TEST(external_duplicate_and_non_owning_notes_are_harmless)
{
    settle_heap_for_external_tests();
    unsigned old_before = gc_tracked_external_count(false);
    GC_GUARD;
    unsigned vec = test_vector(2);
    gc_protect(&vec);
    vector_data *payload = GET_VECTOR_PTR(vec);
    gc_note_external(vec);
    unsigned pair = alloc_cons(ctx.atom_true, ctx.atom_false);
    gc_protect(&pair);
    gc_note_external(pair);
    unsigned dead = make_string_copy("noted twice");
    char *dead_text = GET_STRING_PTR(dead);
    gc_note_external(dead);

    minor_gc(0);
    ASSERT(vector_is_registered(payload));
    ASSERT(!string_is_registered(dead_text));
    ASSERT(IS_PAIR(pair) && car(pair) == ctx.atom_true);
    gc(0);
    ASSERT(vector_is_registered(payload));
    // The major collection settled the duplicate entry into one.
    ASSERT_EQ(gc_tracked_external_count(false), old_before + 1);
    vec = 0;
    gc(0);
    ASSERT(!vector_is_registered(payload));
    ASSERT_EQ(gc_tracked_external_count(false), old_before);
    PASS();
}

// An old cell that takes over a payload (as a reader placeholder does) is
// noted while old; the minor collection moves it to the old list.
TEST(external_payload_taken_over_by_old_cell_is_tracked)
{
    settle_heap_for_external_tests();
    gc_set_verify_external(true);
    GC_GUARD;
    unsigned holder = alloc_cons(0, 0);
    gc_protect(&holder);
    minor_gc(0);
    ASSERT(is_in_old_gen(holder));

    char *text = checked_string_copy("adopted");
    ASSERT(text != NULL);
    CELL_TYPE(holder) = BT_STRING;
    CELL_PTR(holder) = text;
    string_register(text);
    gc_note_external(holder);
    minor_gc(0);
    ASSERT(string_is_registered(text));
    gc(0);
    ASSERT(string_is_registered(text));
    ASSERT(GET_STRING_PTR(holder) == text);
    holder = 0;
    gc(0);
    gc_set_verify_external(false);
    ASSERT(!string_is_registered(text));
    PASS();
}

// Reused nursery cells come back from alloc() typed BT_FREE even though the
// collector no longer resets them.
TEST(alloc_returns_cells_typed_free)
{
    GC_GUARD;
    unsigned keep = alloc_cons(ctx.atom_true, 0);
    gc_protect(&keep);
    for (int i = 0; i < 16; i++)
        (void)alloc_cons(ctx.atom_true, 0);
    minor_gc(0);
    for (int i = 0; i < 64; i++) {
        unsigned cell = alloc();
        ASSERT(is_in_nursery(cell));
        ASSERT_EQ(CELL_TYPE(cell), BT_FREE);
        CELL_TYPE(cell) = BT_CONS;
        CELL_CAR(cell) = 0;
        CELL_CDR(cell) = 0;
    }
    PASS();
}

// With the lists marked incomplete the collectors sweep every cell, and the
// next major collection rebuilds the old list from the copied heap.
TEST(external_tracking_falls_back_to_full_sweep)
{
    settle_heap_for_external_tests();
    unsigned old_before = gc_tracked_external_count(false);
    GC_GUARD;
    unsigned vec = test_vector(5);
    gc_protect(&vec);
    vector_data *payload = GET_VECTOR_PTR(vec);
    unsigned dead = make_string_copy("swept the old way");
    char *dead_text = GET_STRING_PTR(dead);
    gc_lose_external_tracking();
    minor_gc(0);
    ASSERT(!string_is_registered(dead_text));
    ASSERT(vector_is_registered(payload));
    gc(0);
    ASSERT(vector_is_registered(payload));
    ASSERT_EQ(gc_tracked_external_count(false), old_before + 1);
    // Tracking is complete again: verification passes and the vector is
    // freed from the rebuilt list once it dies.
    gc_set_verify_external(true);
    unsigned young = make_string_copy("tracked again");
    char *young_text = GET_STRING_PTR(young);
    vec = 0;
    gc(0);
    gc_set_verify_external(false);
    ASSERT(!vector_is_registered(payload));
    ASSERT(!string_is_registered(young_text));
    ASSERT_EQ(gc_tracked_external_count(false), old_before);
    PASS();
}

// VESPER_GC_VERIFY stops at a cell that owns a payload but was never noted.
// It aborts, so check it in a child process.
TEST(external_verification_catches_unnoted_cell)
{
    fflush(stdout);
    pid_t pid = fork();
    ASSERT(pid >= 0);
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0)
            dup2(devnull, STDERR_FILENO);
        settle_heap_for_external_tests();
        gc_set_verify_external(true);
        char *text = checked_string_copy("untracked");
        unsigned cell = alloc();
        CELL_TYPE(cell) = BT_STRING;
        CELL_PTR(cell) = text;
        string_register(text);
        minor_gc(0);
        _exit(0);
    }
    int status = 0;
    ASSERT(waitpid(pid, &status, 0) == pid);
    ASSERT(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
    PASS();
}

// Many objects of every owning type, some kept and some dropped, through
// minor and major collections with verification on.
TEST(external_tracking_survives_mixed_workload)
{
    settle_heap_for_external_tests();
    gc_set_verify_external(true);
    GC_GUARD;
    unsigned keep = 0;
    gc_protect(&keep);
    for (int round = 0; round < 200; round++) {
        unsigned obj;
        switch (round % 5) {
        case 0:
            obj = test_vector((unsigned)(round % 7));
            break;
        case 1:
            obj = make_string_copy("workload");
            break;
        case 2:
            obj = store_bignum(bn_from_string("99999999999999999999999", 10));
            break;
        case 3: {
            unsigned args[1] = {store(round % 4)};
            obj = apply_primitive_argv(PMAKEBYTEVEC, 1, args);
            break;
        }
        default:
            obj = apply_primitive_argv(PMAKEEQUALHASHTABLE, 0, NULL);
            break;
        }
        ASSERT(obj != TOK_ERROR);
        if (round % 3 == 0)
            keep = alloc_cons(obj, keep);
        if (round % 17 == 0)
            minor_gc(0);
        if (round % 61 == 0)
            gc(0);
    }
    gc(0);
    ASSERT_EQ(list_length(keep), 67);
    keep = 0;
    gc(0);
    gc_set_verify_external(false);
    PASS();
}

int main(void)
{
    // Initialize interpreter infrastructure
    init_heap();
    init_keywords();

    printf("=== Context & Env Unit Tests ===\n");

    // Allocation
    RUN_TEST(alloc_returns_valid_cell);
    RUN_TEST(alloc_cells_are_distinct);
    RUN_TEST(alloc_cons_creates_pair);

    // Numeric storage
    RUN_TEST(store_positive);
    RUN_TEST(store_negative);
    RUN_TEST(store_zero);
    RUN_TEST(store_inexact);
    RUN_TEST(store_rational);
    RUN_TEST(store_rational_normalized);
    RUN_TEST(normalize_owned_rational);
    RUN_TEST(store_rational_to_integer);
    RUN_TEST(numeric_helpers_accept_direct_fixnum);
    RUN_TEST(numeric_helpers_reject_token_sentinels);
    RUN_TEST(store_complex_accepts_direct_fixnum_parts);
    RUN_TEST(numeric_sign_helpers_accept_direct_fixnum);
    RUN_TEST(bignum_helpers_accept_direct_fixnum);
    RUN_TEST(malformed_bignum_payload_is_safe);
    RUN_TEST(malformed_symbol_payload_is_safe);
    RUN_TEST(out_of_range_value_is_not_a_cell);
    RUN_TEST(equal_hash_table_handles_cyclic_numeric_payload);
    RUN_TEST(nonblocking_file_character_readiness_waits_for_utf8);
    RUN_TEST(string_ci_hash_table_folds_keys_across_gc);
    RUN_TEST(equivalent_procedure_cells_work_as_hash_keys);
    RUN_TEST(string_slice_set_survives_an_exhausted_nursery);
    RUN_TEST(string_set_of_existing_scalar_keeps_buffers_registered);
    RUN_TEST(string_immutability_follows_registration);
    RUN_TEST(string_port_sync_distinguishes_reused_buffer_addresses);
    RUN_TEST(utf8_cursors_survive_interleaved_scans);
    RUN_TEST(utf8_sparse_offsets_follow_scattered_reads);
    RUN_TEST(utf8_sparse_offsets_survive_gc_and_track_view_edits);
    RUN_TEST(string_splice_forgets_unregistered_buffer_sizes);
    RUN_TEST(utf8_cursor_distinguishes_reused_buffer_addresses);
    RUN_TEST(string_copy_of_existing_range_keeps_buffers_registered);
    RUN_TEST(string_copy_ascii_overlap_keeps_source_buffer_and_updates_view);
    RUN_TEST(string_copy_reuses_buffer_only_when_utf8_boundaries_match);
    RUN_TEST(string_set_same_width_keeps_source_buffer_and_refreshes_views);
    RUN_TEST(string_fill_ascii_range_keeps_source_buffer_and_refreshes_views);
    RUN_TEST(string_fill_reuses_buffer_only_at_matching_utf8_widths);
    RUN_TEST(string_set_width_change_splices_and_keeps_cached_count);
    RUN_TEST(weak_tables_prune_young_entries_on_dirty_cards);
    RUN_TEST(ephemeral_tables_trace_young_chains_from_old_keys);
    RUN_TEST(stable_hash_keys_keep_collision_chains_across_gc);
    RUN_TEST(moved_identity_keys_rehash_directly_and_inside_equal_keys);
    RUN_TEST(hash_table_enumeration_survives_gc_rehash);
    RUN_TEST(error_rejects_malformed_string_message);
    RUN_TEST(string_port_rejects_malformed_source_string);
    RUN_TEST(malformed_rational_payload_is_not_numeric);
    RUN_TEST(malformed_complex_payload_is_not_numeric);
    RUN_TEST(store_bignum_test);

    // Interning
    RUN_TEST(intern_same_string);
    RUN_TEST(intern_different_strings);
    RUN_TEST(uninterned_symbols_keep_distinct_identities);
    RUN_TEST(atom_from_string_creates_atom);
    RUN_TEST(atom_from_string_keeps_numeric_spellings_as_symbols);

    // Characters
    RUN_TEST(make_char_test);
    RUN_TEST(make_char_special);

    // Vectors
    RUN_TEST(make_vector_empty);
    RUN_TEST(make_vector_with_fill);
    RUN_TEST(vector_data_access);
    RUN_TEST(vector_primitive_roots_arguments_across_gc);
    RUN_TEST(list_to_vector_roots_source_during_allocation);
    RUN_TEST(vector_append_roots_each_source_during_allocation);
    RUN_TEST(vector_fill_preserves_young_value_in_an_old_vector);
    RUN_TEST(vector_copy_preserves_young_values_in_an_old_vector);
    RUN_TEST(vector_copy_between_old_cards_tracks_new_nursery_references);
    RUN_TEST(vector_copy_into_a_dirty_card_keeps_new_nursery_references);
    RUN_TEST(vector_self_copy_keeps_the_remembered_nursery_reference);
    RUN_TEST(vector_slice_keeps_source_live_and_has_independent_storage);
    RUN_TEST(writer_handles_direct_fixnum);
    RUN_TEST(writer_handles_out_of_range_value);
    RUN_TEST(writer_handles_vector_containing_direct_fixnum);
    RUN_TEST(writer_handles_vm_continuation);
    RUN_TEST(writer_handles_malformed_multiple_values);
    RUN_TEST(writer_handles_cyclic_numeric_payload);
    RUN_TEST(writer_handles_bytecode_closure_marker);
    RUN_TEST(writer_escapes_control_strings_with_scalar_escape);
    RUN_TEST(writer_writes_unicode_character_literal);
    RUN_TEST(writer_displays_unicode_character_as_utf8);
    RUN_TEST(writer_escapes_non_roundtripping_symbols);
    RUN_TEST(writer_escapes_symbol_bar_and_backslash);
    RUN_TEST(write_simple_rejects_cycles);
    RUN_TEST(write_simple_rejects_cycle_after_tracking_table_exhaustion);
    RUN_TEST(write_shared_handles_cycle_after_tracking_table_exhaustion);
    RUN_TEST(string_port_write_failures_return_false);
    RUN_TEST(make_string_owned_rejects_null);

    // List utilities
    RUN_TEST(list_length_empty);
    RUN_TEST(list_length_non_pair_is_zero);
    RUN_TEST(proper_list_silent_rejects_circular_list);
    RUN_TEST(pair_chain_validation_preserves_lengths_and_finds_offset_cycles);
    RUN_TEST(last_pair_rejects_circular_list);
    RUN_TEST(last_pair_returns_the_actual_final_pair);
    RUN_TEST(metadata_list_helpers_reject_circular_lists);
    RUN_TEST(list_length_three);
    RUN_TEST(list_append_builds_list);
    RUN_TEST(list_append_copy_preserves_old_to_young_link);
    RUN_TEST(numeric_comparison_roots_middle_argument_across_gc);
    RUN_TEST(large_binding_lists_preserve_validation_order);
    RUN_TEST(numeric_comparison_streams_the_slow_suffix_after_an_integer_prefix);
    RUN_TEST(exact_rational_comparison_keeps_small_cross_products_off_the_heap);
    RUN_TEST(large_rational_pairs_stream_cross_products);
    RUN_TEST(rational_common_denominator_handles_noncanonical_signs);
    RUN_TEST(mixed_numeric_comparisons_are_exact_and_allocation_free);
    RUN_TEST(append_primitive_roots_arguments_across_gc);

    // Deep equality
    RUN_TEST(deep_equal_numbers);
    RUN_TEST(deep_equal_fixnum_and_boxed_integer);
    RUN_TEST(deep_equal_rejects_token_sentinels);
    RUN_TEST(primitive_eq_handles_fixnum_and_boxed_integer);
    RUN_TEST(primitive_arithmetic_handles_direct_fixnums);
    RUN_TEST(primitive_arithmetic_roots_arguments_across_gc);
    RUN_TEST(numeric_compare_roots_previous_operand_across_gc);
    RUN_TEST(bytevector_primitives_reject_direct_fixnum);
    RUN_TEST(bytevector_primitives_reject_malformed_payload);
    RUN_TEST(string_primitives_reject_malformed_payload);
    RUN_TEST(vector_primitives_reject_malformed_payload);
    RUN_TEST(port_primitives_reject_malformed_file_payload);
    RUN_TEST(read_bytevector_drains_pushback_before_file_bytes);
    RUN_TEST(port_primitives_reject_malformed_string_payload);
    RUN_TEST(hash_table_primitives_reject_malformed_payload);
    RUN_TEST(numtower_primitives_handle_direct_fixnums);
    RUN_TEST(math_primitives_handle_direct_fixnums);
    RUN_TEST(random_seed_rejects_malformed_bignum);
    RUN_TEST(number_to_string_handles_direct_fixnum);
    RUN_TEST(procedure_predicate_rejects_pair_with_fixnum_car);
    RUN_TEST(procedure_predicate_rejects_malformed_bytecode_closure);
    RUN_TEST(procedure_predicate_rejects_malformed_vm_continuation);
    RUN_TEST(deep_equal_atoms);
    RUN_TEST(deep_equal_lists);
    RUN_TEST(deep_equal_rejects_immediate_pair_mismatches);
    RUN_TEST(deep_equal_handles_large_lists_without_recursion);
    RUN_TEST(deep_equal_revisits_pairs_after_seen_table_growth);
    RUN_TEST(deep_equal_tracks_small_cycles_and_resets_between_calls);
    RUN_TEST(deep_equal_nested);
    RUN_TEST(deep_equal_compares_wide_vectors_through_cycles);
    RUN_TEST(deep_equal_compares_vectors_with_shared_slots);
    RUN_TEST(deep_equal_resumes_deeply_nested_vectors);

    // Continuations
    RUN_TEST(make_cont_test);
    RUN_TEST(make_halt_cont_test);
    RUN_TEST(code_free_unregisters_tree);
    RUN_TEST(code_register_is_idempotent);
    RUN_TEST(adding_constants_keeps_the_instruction_boundary_cache);
    RUN_TEST(adding_child_code_keeps_the_parent_instruction_boundary_cache);
    RUN_TEST(code_constant_index_tracks_moving_constants);
    RUN_TEST(gc_collect_code_handles_cyclic_children);
    RUN_TEST(minor_gc_code_update_ignores_inconsistent_storage_metadata);
    RUN_TEST(code_free_handles_cyclic_and_duplicate_children);
    RUN_TEST(code_free_preserves_shared_child);
    RUN_TEST(code_sweep_marks_vm_continuation_code);
    RUN_TEST(code_sweep_ignores_unregistered_closure_pointer);
    RUN_TEST(code_sweep_forgets_a_swept_object_it_had_confirmed);
    RUN_TEST(code_sweep_ignores_unregistered_vm_continuation_pointer);
    RUN_TEST(gc_ignores_unregistered_vm_continuation_payload);
    RUN_TEST(pattern_sweep_ignores_unregistered_pattern_pointer);
    RUN_TEST(gc_mark_pattern_ignores_unregistered_pointer);
    RUN_TEST(code_sweep_ignores_malformed_vm_continuation_frames);
    RUN_TEST(peephole_optimize_ignores_truncated_instruction);
    RUN_TEST(peephole_optimize_ignores_truncated_child_instruction);
    RUN_TEST(peephole_optimize_handles_cyclic_children);
    RUN_TEST(disassemble_handles_cyclic_children);
    RUN_TEST(peephole_optimize_preserves_recursive_call_operands);
    RUN_TEST(peephole_optimize_preserves_primitive_guard_operands);
    RUN_TEST(peephole_optimize_does_not_thread_into_operand);
    RUN_TEST(peephole_threads_a_long_acyclic_jump_chain);
    RUN_TEST(peephole_leaves_jump_cycles_intact);
    RUN_TEST(peephole_removes_unreachable_jump_cycles);
    RUN_TEST(peephole_preserves_conditionally_reachable_cycle);
    RUN_TEST(peephole_threads_jumps_without_shrinking_the_code);
    RUN_TEST(peephole_threads_live_jumps_across_removed_blocks);
    RUN_TEST(peephole_relocates_an_unthreaded_jump_after_dead_code_removal);
    RUN_TEST(peephole_relocates_a_branch_to_the_end_of_compacted_code);
    RUN_TEST(peephole_relocates_two_branches_to_the_same_instruction);
    RUN_TEST(peephole_drops_source_lines_for_removed_trailing_instructions);
    RUN_TEST(peephole_removes_unreachable_code_after_a_local_return);
    RUN_TEST(peephole_relocates_a_branch_past_removed_dead_code);
    RUN_TEST(peephole_fused_comparison_keeps_the_comparison_source_line);
    RUN_TEST(peephole_still_fuses_duplicate_constants_without_branches);
    RUN_TEST(peephole_uses_relocated_jump_targets_after_cse);
    RUN_TEST(peephole_preserves_an_out_of_range_branch_for_vm_validation);
    RUN_TEST(peephole_fuses_local_assignment_when_the_result_is_discarded);
    RUN_TEST(peephole_optimize_keeps_cdr_of_cadr);
    RUN_TEST(vm_run_rejects_truncated_bytecode);
    RUN_TEST(vm_run_rejects_inconsistent_code_storage_metadata);
    RUN_TEST(vm_run_rejects_invalid_constant_index);
    RUN_TEST(vm_run_rejects_unknown_opcode);
    RUN_TEST(vm_verification_accepts_a_backward_branch_to_an_opcode_boundary);
    RUN_TEST(vm_verification_checks_a_late_branch_after_a_straight_line_prefix);
    RUN_TEST(vm_run_rejects_jump_into_operand);
    RUN_TEST(vm_run_rejects_invalid_closure_child_index);
    RUN_TEST(vm_calls_report_a_missing_callee_as_stack_underflow);
    RUN_TEST(vm_calls_preserve_the_callee_when_arguments_are_missing);
    RUN_TEST(vm_return_underflow_leaves_the_operand_stack_empty);
    RUN_TEST(vm_stack_operations_preserve_operands_on_underflow);
    RUN_TEST(vm_pair_accessors_keep_the_stack_underflow_diagnostic);
    RUN_TEST(vm_pair_accessors_reuse_the_operand_slot);
    RUN_TEST(vm_pair_mutators_reuse_the_operand_slots);
    RUN_TEST(vm_conditional_jumps_do_not_branch_on_underflow);
    RUN_TEST(vm_conditional_branches_test_the_expected_values);
    RUN_TEST(vm_unary_operations_do_not_produce_a_value_on_underflow);
    RUN_TEST(vm_type_predicates_replace_the_operand);
    RUN_TEST(vm_run_clears_letrec_state_after_a_failed_run);
    RUN_TEST(vm_load_driver_rejects_a_non_list_pending_form_value);
    RUN_TEST(vm_load_driver_completion_preserves_the_stack_prefix);
    RUN_TEST(vm_load_does_not_enter_the_driver_on_stack_overflow);
    RUN_TEST(vm_arithmetic_reuses_the_freed_stack_slot);
    RUN_TEST(vm_abs_promotes_the_smallest_boxed_integer);
    RUN_TEST(vm_abs_of_a_boxed_negative_integer_feeds_fixnum_arithmetic);
    RUN_TEST(vm_comparisons_reuse_the_freed_stack_slot);
    RUN_TEST(vm_zero_tests_a_rational_numerator_after_validating_the_denominator);
    RUN_TEST(vm_fused_comparison_branches_preserve_operand_order);
    RUN_TEST(vm_list_primitive_results_reuse_the_argument_slots);
    RUN_TEST(vm_list_construction_reuses_nonempty_argument_slots);
    RUN_TEST(vm_vector_access_reuses_the_operand_slots);
    RUN_TEST(vm_vector_length_feeds_fixnum_arithmetic);
    RUN_TEST(vm_vector_construction_reuses_nonempty_argument_slots);
    RUN_TEST(vm_result_only_operations_check_stack_space_before_allocating);
    RUN_TEST(vm_mixed_operands_keep_their_order);
    RUN_TEST(vm_run_rejects_primitive_stack_underflow);
    RUN_TEST(vm_apply_preserves_operands_if_argument_expansion_overflows);
    RUN_TEST(vm_regular_primitive_calls_preserve_the_stack_prefix);
    RUN_TEST(vm_audited_primitives_receive_unboxed_fixnums);
    RUN_TEST(vm_first_class_list_keeps_fixnums_unboxed);
    RUN_TEST(vm_callcc_captures_the_stack_without_its_procedure_operand);
    RUN_TEST(vm_stack_underflow_does_not_mutate_environment);
    RUN_TEST(vm_set_and_set_void_preserve_stack_effects);
    RUN_TEST(vm_reserve_locals_clears_slots_without_overwriting_existing_values);
    RUN_TEST(vm_trmc_init_reserves_both_accumulator_slots_before_writing);
    RUN_TEST(vm_trmc_replay_preserves_pending_work_on_stack_overflow);
    RUN_TEST(vm_trmc_instructions_preserve_the_stack_when_the_operand_is_missing);
    RUN_TEST(vm_run_rejects_local_get_out_of_bounds);
    RUN_TEST(vm_fixed_local_reads_select_the_expected_slot);
    RUN_TEST(vm_local_set_rejects_the_operand_slot_as_a_destination);
    RUN_TEST(vm_run_rejects_local_set_out_of_bounds);
    RUN_TEST(vm_unary_numeric_ops_reject_malformed_bignum);
    RUN_TEST(vm_vector_ops_reject_malformed_payload);
    RUN_TEST(vm_lookup_rejects_malformed_environment);
    RUN_TEST(vm_lookup_rejects_malformed_frame);
    RUN_TEST(vm_lookup_rejects_malformed_frame_variables);
    RUN_TEST(vm_lookup_ignores_stale_cached_depth);
    RUN_TEST(vm_lookup_ignores_stale_cached_offset);
    RUN_TEST(defvar_alias_to_own_cell_preserves_value);
    RUN_TEST(vm_lookup_cache_sees_define_in_frame_it_passed);
    RUN_TEST(vm_lookup_cache_searches_activations_with_conditional_defines);
    RUN_TEST(vm_lookup_cache_global_seen_from_every_activation);
    RUN_TEST(vm_lookup_cache_rechecks_offset_in_other_activation);
    RUN_TEST(vm_lookup_cache_define_in_fresh_frame_keeps_stamp);
    RUN_TEST(vm_lookup_cache_is_dropped_by_collections);
    RUN_TEST(vm_lookup_cache_follows_binding_references);
    RUN_TEST(vm_lookup_cache_entry_belongs_to_one_instruction);
    RUN_TEST(vm_translate_proves_stack_bounds);
    RUN_TEST(vm_translate_rejects_paths_that_disagree);
    RUN_TEST(vm_set_cache_sees_define_in_frame_it_passed);
    RUN_TEST(vm_set_cache_writes_through_binding_references);
    RUN_TEST(vm_set_cache_refuses_an_immutable_environment);
    RUN_TEST(vm_set_cache_demotes_a_primitive_guard);
    RUN_TEST(vm_set_cache_assigns_an_unassigned_binding);
    RUN_TEST(vm_set_cache_is_retired_by_a_collection);
    RUN_TEST(vm_call_closure_rejects_invalid_bytecode);
    RUN_TEST(vm_rest_call_keeps_captured_environment_during_gc);
    RUN_TEST(runtime_counts_distinguish_zero_from_invalid_settings);
    RUN_TEST(vm_frame_overflow_does_not_enter_the_callee);
    RUN_TEST(vm_call_closure_loads_arguments_beyond_the_initial_stack);
    RUN_TEST(vm_call_closure_rejects_invalid_parameter_metadata);
    RUN_TEST(vm_continuation_rejects_oversized_stack);
    RUN_TEST(vm_continuation_rejects_invalid_base_pointer);
    RUN_TEST(vm_continuation_rejects_invalid_frame_state);
    RUN_TEST(vm_continuation_rejects_oversized_frame_stack);
    RUN_TEST(vm_continuation_rejects_truncated_letrec_values);
    RUN_TEST(vm_call_with_values_rejects_cyclic_multiple_values);
    RUN_TEST(vm_call_with_values_preserves_operands_on_expansion_overflow);
    RUN_TEST(execute_pattern_rejects_unknown_opcode);
    RUN_TEST(execute_pattern_rejects_invalid_literal_index);
    RUN_TEST(execute_pattern_rejects_invalid_binding_slot);
    RUN_TEST(execute_pattern_rejects_input_stack_underflow);
    RUN_TEST(execute_pattern_rejects_inconsistent_storage_metadata);
    RUN_TEST(gc_pattern_update_ignores_inconsistent_storage_metadata);
    RUN_TEST(execute_pattern_rejects_invalid_jump_target);
    RUN_TEST(execute_pattern_rejects_input_car_on_non_pair);
    RUN_TEST(execute_pattern_rejects_vector_iteration_on_non_vector);
    RUN_TEST(execute_pattern_rejects_malformed_vector_payload);
    RUN_TEST(gc_updates_vm_continuation_letrec_roots);
    RUN_TEST(gc_ignores_malformed_vm_continuation_arrays);
    RUN_TEST(vm_continuation_capture_copies_after_gc);
    RUN_TEST(gc_prunes_only_dead_suspended_slots);
    RUN_TEST(gc_updates_vm_signal_handler_root);
    RUN_TEST(vm_continuation_restores_signal_handler);
    RUN_TEST(vm_continuation_invocation_roots_the_target_during_value_allocation);
    RUN_TEST(gc_updates_active_vm_letrec_roots);
    RUN_TEST(gc_closes_unreachable_file_port);
    RUN_TEST(gc_forgets_unreachable_file_port_reader_state);
    RUN_TEST(gc_preserves_current_file_port_until_replaced);
    RUN_TEST(external_payload_freed_when_nursery_cell_dies_in_minor_gc);
    RUN_TEST(external_payload_follows_promotion_and_dies_in_major_gc);
    RUN_TEST(external_payload_of_nursery_cell_freed_by_major_gc);
    RUN_TEST(external_duplicate_and_non_owning_notes_are_harmless);
    RUN_TEST(external_payload_taken_over_by_old_cell_is_tracked);
    RUN_TEST(alloc_returns_cells_typed_free);
    RUN_TEST(external_tracking_falls_back_to_full_sweep);
    RUN_TEST(external_verification_catches_unnoted_cell);
    RUN_TEST(external_tracking_survives_mixed_workload);

    // Environment
    RUN_TEST(empty_environment_test);
    RUN_TEST(defvar_and_lookup);
    RUN_TEST(defvar_multiple);
    RUN_TEST(defvar_overwrites);
    RUN_TEST(setvar_updates);
    RUN_TEST(lookup_tracks_shadowing_aliases_and_collection);
    RUN_TEST(lookup_rejects_malformed_environment);
    RUN_TEST(lookup_silent_rejects_malformed_frame);
    RUN_TEST(environment_cycle_is_rejected);
    RUN_TEST(environment_frame_binding_cycle_is_rejected);
    RUN_TEST(acyclic_verdict_cache_does_not_leak_between_frames);
    RUN_TEST(setvar_rejects_malformed_environment);
    RUN_TEST(env_find_binding_cell_rejects_malformed_environment);
    RUN_TEST(defvar_rejects_malformed_environment);
    RUN_TEST(environment_metadata_does_not_collide_with_hygiene_symbol);
    RUN_TEST(immutable_environment_is_detected_and_enforced);
    RUN_TEST(environment_rejects_malformed_r7rs_atoms);
    RUN_TEST(environment_validates_source_before_r7rs_name_filtering);
    RUN_TEST(environment_imports_visible_shadowing_binding);
    RUN_TEST(clone_environment_preserves_frame_order);
    RUN_TEST(lambda_params_validate_large_dotted_lists_by_symbol_identity);
    RUN_TEST(bind_params_simple);
    RUN_TEST(bind_params_rejects_invalid_formals);
    RUN_TEST(procedure_arity_rejects_circular_closure_formals);
    RUN_TEST(bind_params_rejects_circular_formals);
    RUN_TEST(bind_params_rejects_duplicate_formals);
    RUN_TEST(bind_params_rest_only_collects_all_args);
    RUN_TEST(mk_primop_test);
    RUN_TEST(default_environment_has_primitives);
    RUN_TEST(primitive_table_is_well_formed);
    RUN_TEST(primitive_table_names_are_bound);
    RUN_TEST(primitive_arity_checked_from_table);
    RUN_TEST(feature_table_is_well_formed);
    RUN_TEST(cond_expand_rejects_malformed_and_requirement);
    RUN_TEST(cond_expand_rejects_malformed_or_requirement);
    RUN_TEST(cond_expand_rejects_recursive_requirement);

    // GC
    RUN_TEST(gc_preserves_root);
    RUN_TEST(gc_preserves_list);
    RUN_TEST(gc_preserves_vector);
    RUN_TEST(swept_small_payloads_are_reused_by_their_allocated_length);
    RUN_TEST(zero_filled_vector_clears_a_recycled_payload);
    RUN_TEST(gc_preserves_direct_vector_root);
    RUN_TEST(gc_ignores_malformed_hash_table_payload);
    RUN_TEST(gc_ignores_malformed_vector_payload);
    RUN_TEST(vm_record_access_reuses_the_operand_slots);
    RUN_TEST(gc_preserves_record_and_its_type);
    RUN_TEST(old_record_set_to_nursery_object_survives_minor_gc);
    RUN_TEST(records_are_disjoint_from_vectors);
    RUN_TEST(writer_prints_records_with_stable_hash_numbers);
    RUN_TEST(gc_sweep_frees_record_payload_and_hash_number);
    RUN_TEST(make_error_object_needs_a_condition_type);
    RUN_TEST(vm_does_not_call_the_error_handler_without_its_argument);
    RUN_TEST(user_environment_is_top_level_though_not_outermost);
    RUN_TEST(vm_raise_passes_the_original_stack_argument);
    RUN_TEST(equal_compares_char_sets_by_contents);
    RUN_TEST(gc_stress_many_allocations);
    RUN_TEST(gc_stress_deep_nesting);
    RUN_TEST(gc_stress_multiple_collections);
    RUN_TEST(gc_preserves_permanent_atoms);
    RUN_TEST(gc_heap_usage_percent);
    RUN_TEST(gc_maybe_gc_threshold);
    RUN_TEST(code_patch_rechecks_changed_jump_targets_only);
    RUN_TEST(code_truncate_clears_verification_and_children);
    RUN_TEST(code_note_line_replaces_a_full_tables_last_entry_before_growing);
    RUN_TEST(code_line_lookup_uses_the_last_entry_at_or_before_the_offset);
    RUN_TEST(code_note_line_drops_a_same_offset_replacement_matching_the_previous_line);
    RUN_TEST(code_truncate_keeps_the_replacement_line_and_discards_later_lines);
    RUN_TEST(peephole_optimize_prim_tail_flag_survives);

    TEST_SUMMARY("context & env");
}
