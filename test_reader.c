// Unit tests for reader module
#define _POSIX_C_SOURCE 200809L
#include "context.h"
#include "reader.h"
#include "test_framework.h"
#include "writer.h"
#include "types.h"
#include "utf8.h"
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// ============================================================================
// Helper: Read from string
// ============================================================================

static unsigned read_from_string(const char *str)
{
    FILE *f = fmemopen((void *)str, strlen(str), "r");
    if (!f)
        return TOK_ERROR;
    unsigned result = read_obj_port(f);
    reader_forget_port(f);
    fclose(f);
    return result;
}

// ============================================================================
// Reader Tests - Numbers
// ============================================================================

TEST(read_positive_integer)
{
    unsigned x = read_from_string("42");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_negative_integer)
{
    unsigned x = read_from_string("-123");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), -123);
    PASS();
}

TEST(read_zero)
{
    unsigned x = read_from_string("0");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 0);
    PASS();
}

TEST(read_floating_point)
{
    unsigned x = read_from_string("3.14");
    ASSERT(CELL_TYPE(x) == BT_INEXACT);
    double val = to_double(x);
    ASSERT(val > 3.13 && val < 3.15);
    PASS();
}

TEST(read_complex_nonfinite_components)
{
    const char *cases[] = {"+inf.0+1.0i", "-inf.0+1.0i", "+nan.0+1.0i",
                           "1.0+nan.0i", "+inf.0i", "-nan.0i",
                           "+INF.0+NaN.0i", "+I", "-I"};
    for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        unsigned value = read_from_string(cases[i]);
        ASSERT(IS_COMPLEX(value));
        ASSERT(is_numeric(value));
    }
    unsigned value = read_from_string("+inf.0-1.0i");
    ASSERT(to_double(CELL_CAR(value)) == HUGE_VAL);
    ASSERT(to_double(CELL_CDR(value)) == -1.0);
    PASS();
}

TEST(read_rational)
{
    unsigned x = read_from_string("1/3");
    ASSERT(CELL_TYPE(x) == BT_RATIONAL);
    // Rational stores num in car(x), denom in cdr(x) - both are cells
    ASSERT_EQ(CELL_ID(car(x)), 1);
    ASSERT_EQ(CELL_ID(cdr(x)), 3);
    PASS();
}

TEST(read_bignum)
{
    unsigned x = read_from_string("10000000000000000000");
    ASSERT(CELL_TYPE(x) == BT_BIGNUM);
    bignum *bn = get_bignum(x);
    ASSERT(bn != NULL);
    PASS();
}

TEST(read_hex_integer)
{
    unsigned x = read_from_string("#x2a");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_octal_integer)
{
    unsigned x = read_from_string("#o52");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_binary_integer)
{
    unsigned x = read_from_string("#b101010");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_prefixed_signed_integer)
{
    unsigned x = read_from_string("#b-101010");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), -42);
    x = read_from_string("#o+52");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_prefixed_uppercase_radix)
{
    unsigned x = read_from_string("#X2A");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    x = read_from_string("#O52");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    x = read_from_string("#B101010");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_prefixed_bignum)
{
    unsigned x = read_from_string("#x8000000000000000");
    ASSERT(CELL_TYPE(x) == BT_BIGNUM);
    char *s = bn_to_string(get_bignum(x), 10);
    ASSERT_STR_EQ(s, "9223372036854775808");
    free(s);
    PASS();
}

TEST(read_prefixed_int64_min)
{
    unsigned x = read_from_string("#x-8000000000000000");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), INT64_MIN);
    PASS();
}

TEST(read_prefixed_integer_rejects_trailing_junk)
{
    ASSERT(read_from_string("#x1z") == TOK_ERROR);
    ASSERT(read_from_string("#o18") == TOK_ERROR);
    ASSERT(read_from_string("#b102") == TOK_ERROR);
    PASS();
}

TEST(read_exactness_and_radix_prefixes)
{
    unsigned x = read_from_string("#d42");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);

    x = read_from_string("#i#x10");
    ASSERT(IS_INEXACT(x));
    ASSERT(to_double(x) == 16.0);

    x = read_from_string("#x#i10");
    ASSERT(IS_INEXACT(x));
    ASSERT(to_double(x) == 16.0);

    x = read_from_string("#e#b1010");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 10);

    x = read_from_string("#e1.50");
    ASSERT(IS_RATIONAL(x));
    ASSERT_EQ(CELL_ID(CELL_CAR(x)), 3);
    ASSERT_EQ(CELL_ID(CELL_CDR(x)), 2);

    x = read_from_string("#e1.25e2");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 125);
    PASS();
}

TEST(read_prefixed_complex_exactness)
{
    unsigned x = read_from_string("#e1.5+2.5i");
    ASSERT(IS_COMPLEX(x));
    ASSERT(is_exact(x));
    ASSERT(to_double(CELL_CAR(x)) == 1.5);
    ASSERT(to_double(CELL_CDR(x)) == 2.5);

    x = read_from_string("#i#x1e+ai");
    ASSERT(IS_COMPLEX(x));
    ASSERT(IS_INEXACT(CELL_CAR(x)));
    ASSERT(IS_INEXACT(CELL_CDR(x)));
    ASSERT(to_double(CELL_CAR(x)) == 30.0);
    ASSERT(to_double(CELL_CDR(x)) == 10.0);

    x = read_from_string(".5+2i");
    ASSERT(IS_COMPLEX(x));
    ASSERT(to_double(CELL_CAR(x)) == 0.5);
    ASSERT(to_double(CELL_CDR(x)) == 2.0);
    ASSERT(read_from_string("#e+inf.0+1i") == TOK_ERROR);
    ASSERT(read_from_string("#e1+nan.0i") == TOK_ERROR);
    ASSERT(read_from_string("#i#i1+2i") == TOK_ERROR);
    PASS();
}

TEST(parse_small_exact_boundaries)
{
    unsigned x = parse_number_string("#e-9e18", 10);
    ASSERT(IS_NUM(x) && CELL_ID(x) == -INT64_C(9000000000000000000));
    x = parse_number_string("#e10e18", 10);
    ASSERT(CELL_TYPE(x) == BT_BIGNUM && to_double(x) == 1e19);
    x = parse_number_string("#e5e-18", 10);
    ASSERT(IS_RATIONAL(x));
    ASSERT(CELL_ID(CELL_CAR(x)) == 1);
    ASSERT(CELL_ID(CELL_CDR(x)) == INT64_C(200000000000000000));
    x = parse_number_string("-999999999999999999/333333333333333333", 10);
    ASSERT(IS_NUM(x) && CELL_ID(x) == -3);
    ASSERT(parse_number_string("1+2/0i", 10) == ctx.atom_false);
    PASS();
}

TEST(parse_complex_component_spans)
{
    unsigned x = parse_number_string("#i-0-0i", 10);
    ASSERT(IS_COMPLEX(x));
    ASSERT(signbit(to_double(CELL_CAR(x))));
    ASSERT(signbit(to_double(CELL_CDR(x))));

    x = parse_number_string("1#d-1+2#S+1i", 10);
    ASSERT(IS_COMPLEX(x));
    ASSERT(to_double(CELL_CAR(x)) == 1.0);
    ASSERT(to_double(CELL_CDR(x)) == 200.0);
    ASSERT(parse_number_string("1/+2i", 10) == ctx.atom_false);
    ASSERT(parse_number_string("1+2/i", 10) == ctx.atom_false);
    ASSERT(parse_number_string("1d+2+3#4i", 10) == ctx.atom_false);

    char input[256];
    for (int width = 60; width <= 70; width++) {
        snprintf(input, sizeof(input), "#e-%0*d.5+%0*d.25i", width, 1, width, 2);
        x = parse_number_string(input, 10);
        ASSERT(IS_COMPLEX(x) && is_exact(x));
        ASSERT(to_double(CELL_CAR(x)) == -1.5);
        ASSERT(to_double(CELL_CDR(x)) == 2.25);
    }
    PASS();
}

TEST(read_repeated_imaginary_suffix_does_not_recurse)
{
    char input[8192];
    input[0] = '2';
    memset(input + 1, 'i', sizeof(input) - 2);
    input[sizeof(input) - 1] = '\0';
    unsigned value = read_from_string(input);
    ASSERT(CELL_TYPE(value) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(value)], input);
    PASS();
}

TEST(read_polar_numbers)
{
    unsigned x = read_from_string("1/2@0");
    ASSERT(IS_RATIONAL(x));
    ASSERT(is_exact(x));
    ASSERT(to_double(x) == 0.5);

    x = read_from_string("#x10@0");
    ASSERT(is_exact(x));
    ASSERT(to_double(x) == 16.0);

    x = read_from_string(".5@0");
    ASSERT(IS_INEXACT(x));
    ASSERT(to_double(x) == 0.5);

    x = read_from_string("#i2@0");
    ASSERT(IS_COMPLEX(x));
    ASSERT(to_double(CELL_CAR(x)) == 2.0);
    ASSERT(IS_INEXACT(CELL_CDR(x)));

    x = read_from_string("1@-0.0");
    ASSERT(IS_COMPLEX(x));
    ASSERT(signbit(to_double(CELL_CDR(x))));
    ASSERT(parse_number_string("1@2@3", 10) == ctx.atom_false);
    ASSERT(parse_number_string("1@+i", 10) == ctx.atom_false);
    PASS();
}

TEST(read_malformed_rational_as_symbol)
{
    unsigned x = read_from_string("12abc/2");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    x = read_from_string("rate/0");
    ASSERT(IS_SYMBOL(x));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "rate/0");
    ASSERT_EQ(read_from_string("-12/000"), TOK_ERROR);
    PASS();
}

TEST(read_malformed_denominator_as_symbol)
{
    unsigned x = read_from_string("1/abc");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    PASS();
}

TEST(read_exact_decimal_rejects_scale_overflow)
{
    ASSERT(read_from_string("#e1.0e-9223372036854775807") == TOK_ERROR);
    ASSERT(read_from_string("#e1e9223372036854775807") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Strings
// ============================================================================

TEST(read_simple_string)
{
    unsigned x = read_from_string("\"hello\"");
    ASSERT(CELL_TYPE(x) == BT_STRING);
    const char *str = GET_STRING_PTR(x);
    ASSERT_STR_EQ(str, "hello");
    ASSERT(string_is_immutable(str));
    PASS();
}

TEST(read_string_with_escapes)
{
    unsigned x = read_from_string("\"hello\\nworld\"");
    ASSERT(CELL_TYPE(x) == BT_STRING);
    const char *str = GET_STRING_PTR(x);
    ASSERT_STR_EQ(str, "hello\nworld");
    PASS();
}

TEST(read_string_hex_scalar_escape)
{
    unsigned x = read_from_string("\"\\x1D11E;\"");
    ASSERT(CELL_TYPE(x) == BT_STRING);
    const unsigned char *str = (const unsigned char *)GET_STRING_PTR(x);
    ASSERT_EQ(str[0], 0xF0);
    ASSERT_EQ(str[1], 0x9D);
    ASSERT_EQ(str[2], 0x84);
    ASSERT_EQ(str[3], 0x9E);
    ASSERT_EQ(str[4], 0);
    PASS();
}

TEST(read_string_multibyte_escape_grows_the_token_buffer)
{
    char literal[INITIAL_STRING_CAP + 16];
    const size_t prefix_len = INITIAL_STRING_CAP - 2;
    literal[0] = '"';
    memset(literal + 1, 'a', prefix_len);
    strcpy(literal + 1 + prefix_len, "\\x1D11E;z\"");

    unsigned value = read_from_string(literal);
    ASSERT(IS_STRING(value));
    const char *text = GET_STRING_PTR(value);
    ASSERT_EQ(strlen(text), prefix_len + 5);
    ASSERT_EQ(text[prefix_len - 1], 'a');
    ASSERT_STR_EQ(text + prefix_len, "𝄞z");
    PASS();
}

TEST(read_hex_scalar_escapes_accept_many_leading_zeroes)
{
    char digits[1025];
    memset(digits, '0', sizeof(digits) - 1);
    digits[sizeof(digits) - 1] = '\0';
    char literal[sizeof(digits) + 24];

    snprintf(literal, sizeof(literal), "\"\\x%s1D11E;\"", digits);
    unsigned value = read_from_string(literal);
    ASSERT(IS_STRING(value));
    ASSERT_STR_EQ(GET_STRING_PTR(value), "𝄞");

    snprintf(literal, sizeof(literal), "#\\x%s1D11E", digits);
    value = read_from_string(literal);
    ASSERT(IS_CHAR(value));
    ASSERT_EQ(CELL_ID(value), 0x1d11e);

    snprintf(literal, sizeof(literal), "|\\x%s41;|", digits);
    value = read_from_string(literal);
    ASSERT(IS_SYMBOL(value));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(value)], "A");

    memset(digits, 'f', sizeof(digits) - 1);
    snprintf(literal, sizeof(literal), "\"\\x%s;\"", digits);
    ASSERT_EQ(read_from_string(literal), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "hex scalar escape: invalid Unicode scalar value");
    PASS();
}

TEST(read_string_rejects_invalid_scalar_escapes)
{
    ASSERT(read_from_string("\"\\x0;\"") == TOK_ERROR);
    ASSERT(read_from_string("\"\\000\"") == TOK_ERROR);
    ASSERT(read_from_string("\"\\xD800;\"") == TOK_ERROR);
    ASSERT(read_from_string("\"\\x110000;\"") == TOK_ERROR);
    PASS();
}

TEST(read_string_rejects_invalid_utf8)
{
    const char invalid[] = {'"', (char)0xC0, (char)0x80, '"', '\0'};
    ASSERT(read_from_string(invalid) == TOK_ERROR);
    PASS();
}

TEST(read_token_rejects_null_character)
{
    const char invalid[] = {'a', '\0', 'b', '\0'};
    FILE *f = fmemopen((void *)invalid, 3, "r");
    ASSERT(f != NULL);
    ASSERT(read_obj_port(f) == TOK_ERROR);
    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_numeric_token_rejects_null_character)
{
    const char invalid[] = {'#', 'd', '1', '\0', '2', '\0'};
    FILE *f = fmemopen((void *)invalid, 5, "r");
    ASSERT(f != NULL);
    ASSERT(read_obj_port(f) == TOK_ERROR);
    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_string_rejects_null_character)
{
    const char invalid[] = {'"', 'a', '\0', 'b', '"', '\0'};
    FILE *f = fmemopen((void *)invalid, 5, "r");
    ASSERT(f != NULL);
    ASSERT(read_obj_port(f) == TOK_ERROR);
    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_empty_string)
{
    unsigned x = read_from_string("\"\"");
    ASSERT(CELL_TYPE(x) == BT_STRING);
    const char *str = GET_STRING_PTR(x);
    ASSERT_STR_EQ(str, "");
    PASS();
}

// ============================================================================
// Reader Tests - Characters
// ============================================================================

TEST(read_char_literal)
{
    unsigned x = read_from_string("#\\a");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 'a');
    PASS();
}

TEST(read_char_space)
{
    unsigned x = read_from_string("#\\space");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), ' ');
    PASS();
}

TEST(read_char_newline)
{
    unsigned x = read_from_string("#\\newline");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\n');
    PASS();
}

TEST(read_char_tab)
{
    unsigned x = read_from_string("#\\tab");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\t');
    PASS();
}

TEST(read_char_named_controls)
{
    unsigned x = read_from_string("#\\alarm");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\a');
    x = read_from_string("#\\backspace");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\b');
    x = read_from_string("#\\delete");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0x7f);
    x = read_from_string("#\\escape");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 27);
    x = read_from_string("#\\null");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0);
    x = read_from_string("#\\return");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), '\r');
    PASS();
}

TEST(read_char_hex_scalar)
{
    unsigned x = read_from_string("#\\x1D11E");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0x1D11E);
    x = read_from_string("#\\x0");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0);
    PASS();
}

TEST(read_char_utf8_literal)
{
    unsigned x = read_from_string("#\\λ");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0x03BB);
    PASS();
}

TEST(read_char_rejects_invalid_scalar)
{
    ASSERT(read_from_string("#\\xD800") == TOK_ERROR);
    ASSERT(read_from_string("#\\x110000") == TOK_ERROR);
    ASSERT(read_from_string("#\\x1g") == TOK_ERROR);
    PASS();
}

TEST(read_char_rejects_multi_char_utf8_literal)
{
    ASSERT(read_from_string("#\\λλ") == TOK_ERROR);
    PASS();
}

TEST(read_char_rejects_eof)
{
    unsigned x = read_from_string("#\\");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_char_rejects_unknown_name)
{
    unsigned x = read_from_string("#\\spacebar");
    ASSERT(x == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Symbols
// ============================================================================

TEST(read_symbol)
{
    unsigned x = read_from_string("foo");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "foo");
    PASS();
}

TEST(read_symbol_case_insensitive)
{
    unsigned x = read_from_string("FOO");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "foo");
    PASS();
}

TEST(read_fold_case_directive)
{
    unsigned x = read_from_string("#!fold-case FOO");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "foo");
    PASS();
}

TEST(read_no_fold_case_directive)
{
    unsigned x = read_from_string("#!no-fold-case FOO");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "FOO");
    PASS();
}

TEST(read_case_directive_persists_for_port)
{
    const char *src = "#!no-fold-case FOO BAR";
    FILE *f = fmemopen((void *)src, strlen(src), "r");
    ASSERT(f != NULL);

    unsigned first = read_obj_port(f);
    ASSERT(CELL_TYPE(first) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(first)], "FOO");

    unsigned second = read_obj_port(f);
    ASSERT(CELL_TYPE(second) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(second)], "BAR");

    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_case_directive_can_toggle)
{
    const char *src = "#!no-fold-case FOO #!fold-case BAR";
    FILE *f = fmemopen((void *)src, strlen(src), "r");
    ASSERT(f != NULL);

    unsigned first = read_obj_port(f);
    ASSERT(CELL_TYPE(first) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(first)], "FOO");

    unsigned second = read_obj_port(f);
    ASSERT(CELL_TYPE(second) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(second)], "bar");

    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_optional_marker_as_reserved_object)
{
    ASSERT_EQ(read_from_string("#!optional"), CELL_OPTIONAL_MARKER);
    ASSERT(CELL_TYPE(CELL_OPTIONAL_MARKER) == BT_LAMBDA_MARKER);
    PASS();
}

TEST(read_rest_marker_as_reserved_object)
{
    ASSERT_EQ(read_from_string("#!rest"), CELL_REST_MARKER);
    ASSERT(CELL_TYPE(CELL_REST_MARKER) == BT_LAMBDA_MARKER);
    PASS();
}

TEST(read_default_object_as_reserved_object)
{
    ASSERT_EQ(read_from_string("#!default"), CELL_DEFAULT_OBJECT);
    ASSERT(CELL_TYPE(CELL_DEFAULT_OBJECT) == BT_DEFAULT_OBJECT);
    PASS();
}

TEST(read_unknown_directive_rejected)
{
    ASSERT(read_from_string("#!wat FOO") == TOK_ERROR);
    PASS();
}

TEST(read_datum_comment_skips_one_object)
{
    unsigned x = read_from_string("#;FOO BAR");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "bar");
    PASS();
}

TEST(read_datum_comment_skips_nested_object)
{
    unsigned x = read_from_string("#;(1 (2 3) #(4 5)) done");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "done");
    PASS();
}

TEST(read_datum_comment_rejects_missing_datum)
{
    ASSERT(read_from_string("#;") == TOK_ERROR);
    PASS();
}

TEST(read_nested_block_comment)
{
    unsigned x = read_from_string("#| outer #| inner |# done |# kept");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "kept");
    PASS();
}

TEST(read_block_comment_rejects_unterminated)
{
    ASSERT(read_from_string("#| outer #| inner |#") == TOK_ERROR);
    PASS();
}

TEST(read_symbol_with_special_chars)
{
    unsigned x = read_from_string("foo-bar?");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "foo-bar?");
    PASS();
}

TEST(read_symbol_preserves_utf8_identifier)
{
    unsigned x = read_from_string("λ");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "λ");
    PASS();
}

TEST(read_symbol_ascii_folds_without_mangling_utf8)
{
    unsigned x = read_from_string("Fooλ");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "fooλ");
    PASS();
}

TEST(read_symbol_unicode_foldcase)
{
    unsigned x = read_from_string("ẞİKſµΣςσﬃ");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "ssi̇ksμσσσffi");
    PASS();
}

TEST(read_no_fold_case_preserves_unicode_identifier)
{
    unsigned x = read_from_string("#!no-fold-case ẞİKſµΣςσﬃ");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "ẞİKſµΣςσﬃ");
    PASS();
}

TEST(read_symbol_rejects_invalid_utf8)
{
    const char invalid[] = {(char)0xC0, (char)0x80, '\0'};
    ASSERT(read_from_string(invalid) == TOK_ERROR);
    PASS();
}

TEST(read_escaped_identifier)
{
    unsigned x = read_from_string("|Hello World|");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "Hello World");
    x = read_from_string("|\\x3BB;|");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "λ");
    x = read_from_string("|a\\|b\\\\c|");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "a|b\\c");
    PASS();
}

TEST(read_escaped_numeric_identifier)
{
    const char *inputs[] = {"|123|", "|1/3|", "|+i|", "|+inf.0+1.0i|",
                            "|+nan.0|", "||"};
    const char *names[] = {"123", "1/3", "+i", "+inf.0+1.0i", "+nan.0", ""};
    for (unsigned i = 0; i < sizeof(inputs) / sizeof(inputs[0]); i++) {
        unsigned value = read_from_string(inputs[i]);
        ASSERT(CELL_TYPE(value) == BT_ATOM);
        ASSERT_STR_EQ(ctx.atom_table[CELL_ID(value)], names[i]);
    }
    PASS();
}

TEST(read_escaped_identifier_rejects_invalid_escape)
{
    ASSERT(read_from_string("|abc") == TOK_ERROR);
    ASSERT(read_from_string("|\\q|") == TOK_ERROR);
    ASSERT(read_from_string("|\\xD800;|") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Booleans
// ============================================================================

TEST(read_true)
{
    unsigned x = read_from_string("#t");
    ASSERT(x == ctx.atom_true);
    PASS();
}

TEST(read_false)
{
    unsigned x = read_from_string("#f");
    ASSERT(x == ctx.atom_false);
    PASS();
}

TEST(read_boolean_aliases)
{
    ASSERT(read_from_string("#T") == ctx.atom_true);
    ASSERT(read_from_string("#TRUE") == ctx.atom_true);
    ASSERT(read_from_string("#true") == ctx.atom_true);
    ASSERT(read_from_string("#F") == ctx.atom_false);
    ASSERT(read_from_string("#FALSE") == ctx.atom_false);
    ASSERT(read_from_string("#false") == ctx.atom_false);
    PASS();
}

TEST(read_boolean_rejects_invalid_suffix)
{
    ASSERT(read_from_string("#tfoo") == TOK_ERROR);
    ASSERT(read_from_string("#f0") == TOK_ERROR);
    ASSERT(read_from_string("#truex") == TOK_ERROR);
    ASSERT(read_from_string("#falsey") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Lists
// ============================================================================

TEST(read_empty_list)
{
    unsigned x = read_from_string("()");
    ASSERT(x == 0);
    PASS();
}

TEST(read_simple_list)
{
    unsigned x = read_from_string("(1 2 3)");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(CELL_TYPE(car(x)) == BT_NUM);
    ASSERT_EQ(CELL_ID(car(x)), 1);
    ASSERT(CELL_TYPE(cadr(x)) == BT_NUM);
    ASSERT_EQ(CELL_ID(cadr(x)), 2);
    ASSERT(CELL_TYPE(caddr(x)) == BT_NUM);
    ASSERT_EQ(CELL_ID(caddr(x)), 3);
    ASSERT(cdddr(x) == 0);
    PASS();
}

TEST(read_dotted_pair)
{
    unsigned x = read_from_string("(1 . 2)");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(CELL_TYPE(car(x)) == BT_NUM);
    ASSERT_EQ(CELL_ID(car(x)), 1);
    ASSERT(CELL_TYPE(cdr(x)) == BT_NUM);
    ASSERT_EQ(CELL_ID(cdr(x)), 2);
    PASS();
}

TEST(read_rejects_dot_without_preceding_object)
{
    ASSERT(read_from_string("(. a)") == TOK_ERROR);
    PASS();
}

TEST(read_large_flat_list_without_recursion)
{
    const size_t count = 100000;
    char *src = malloc(2 * count + 3);
    ASSERT(src != NULL);
    src[0] = '(';
    for (size_t i = 0; i < count; i++) {
        src[1 + 2 * i] = 'x';
        src[2 + 2 * i] = ' ';
    }
    src[1 + 2 * count] = ')';
    src[2 + 2 * count] = '\0';

    unsigned x = read_from_string(src);
    free(src);
    ASSERT(x != TOK_ERROR);
    unsigned length = 0;
    ASSERT(list_length_checked(x, &length, "test"));
    ASSERT_EQ(length, count);
    PASS();
}

// Nesting as deep as write produces (10000 levels) reads back; more fails.
TEST(read_accepts_nesting_write_produces)
{
    const size_t depth = 10000;
    char *src = malloc(2 * depth + 2);
    ASSERT(src != NULL);
    memset(src, '(', depth);
    src[depth] = 'x';
    memset(src + depth + 1, ')', depth);
    src[2 * depth + 1] = '\0';

    unsigned x = read_from_string(src);
    free(src);
    ASSERT(x != TOK_ERROR);
    for (size_t i = 0; i < depth; i++) {
        ASSERT(CELL_TYPE(x) == BT_CONS);
        x = car(x);
    }
    ASSERT(IS_ATOM(x));
    PASS();
}

TEST(read_rejects_excessive_nesting)
{
    const size_t depth = 10002;
    char *src = malloc(2 * depth + 2);
    ASSERT(src != NULL);
    memset(src, '(', depth);
    src[depth] = 'x';
    memset(src + depth + 1, ')', depth);
    src[2 * depth + 1] = '\0';

    ASSERT(read_from_string(src) == TOK_ERROR);
    free(src);
    PASS();
}

TEST(read_nested_list)
{
    unsigned x = read_from_string("((1 2) (3 4))");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(CELL_TYPE(car(x)) == BT_CONS);
    ASSERT(CELL_TYPE(cadr(x)) == BT_CONS);
    ASSERT(cddr(x) == 0);
    PASS();
}

TEST(read_allows_eof_object_symbol_in_list)
{
    unsigned x = read_from_string("(eof-object)");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(IS_ATOM(car(x)));
    ASSERT(strcmp(ctx.atom_table[CELL_ID(car(x))], "eof-object") == 0);
    ASSERT(cdr(x) == 0);
    PASS();
}

TEST(read_rejects_unterminated_list)
{
    unsigned x = read_from_string("(1 2");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_rejects_unterminated_dotted_pair)
{
    unsigned x = read_from_string("(1 .");
    ASSERT(x == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Vectors
// ============================================================================

TEST(read_vector)
{
    unsigned x = read_from_string("#(1 2 3)");
    ASSERT(CELL_TYPE(x) == BT_VECTOR);
    ASSERT_EQ(vector_len(x), 3);
    unsigned *data = vector_data_ptr(x);
    ASSERT_EQ(CELL_ID(data[0]), 1);
    ASSERT_EQ(CELL_ID(data[1]), 2);
    ASSERT_EQ(CELL_ID(data[2]), 3);
    x = read_from_string("#(1 2 3 4 5 6 7 8 9 () \"tail\")");
    ASSERT(IS_VECTOR(x));
    ASSERT_EQ(vector_len(x), 11);
    data = vector_data_ptr(x);
    for (unsigned i = 0; i < 9; i++) {
        ASSERT(IS_NUM(data[i]));
        ASSERT_EQ(CELL_ID(data[i]), i + 1);
    }
    ASSERT_EQ(data[9], 0);
    ASSERT(IS_STRING(data[10]));
    ASSERT_STR_EQ(GET_STRING_PTR(data[10]), "tail");
    PASS();
}

TEST(read_empty_vector)
{
    unsigned x = read_from_string("#()");
    ASSERT(CELL_TYPE(x) == BT_VECTOR);
    ASSERT_EQ(vector_len(x), 0);
    PASS();
}

TEST(read_rejects_unterminated_vector)
{
    unsigned x = read_from_string("#(1 2");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_bytevector)
{
    unsigned x = read_from_string("#u8(0 127 255)");
    ASSERT(CELL_TYPE(x) == BT_BYTEVEC);
    bytevec_data *bv = (bytevec_data *)CELL_PTR(x);
    ASSERT_EQ(bv->len, 3);
    ASSERT_EQ(bv->data[0], 0);
    ASSERT_EQ(bv->data[1], 127);
    ASSERT_EQ(bv->data[2], 255);
    PASS();
}

TEST(read_bytevector_rejects_out_of_range)
{
    unsigned x = read_from_string("#u8(256)");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_bytevector_rejects_non_integer)
{
    unsigned x = read_from_string("#u8(foo)");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_bytevector_rejects_unterminated_literal)
{
    unsigned x = read_from_string("#u8(1 2");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_unknown_dispatch_has_valid_error_text)
{
    ASSERT(read_from_string("#") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unexpected end of file after #");
    ASSERT(read_from_string("#\xff") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unknown # syntax: #\\xff");
    ASSERT(read_from_string("#u8\xc3\xa9") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unknown # syntax: #u8\\xc3");
    ASSERT(read_from_string("#z") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unknown # syntax: #z");
    PASS();
}

TEST(read_bytevector_rejects_incomplete_prefix)
{
    ASSERT(read_from_string("#u") == TOK_ERROR);
    ASSERT(read_from_string("#u8") == TOK_ERROR);
    PASS();
}

TEST(read_bytevector_literal_keeps_bytes_across_buffer_growth)
{
    char source[2100] = "#u8(";
    size_t end = strlen(source);
    for (unsigned i = 0; i < 513; i++)
        end += (size_t)snprintf(source + end, sizeof(source) - end,
                                "%u ", i % 256);
    strcpy(source + end, ")");
    unsigned result = read_from_string(source);
    ASSERT(CELL_TYPE(result) == BT_BYTEVEC);
    const bytevec_data *bytes = CELL_PTR(result);
    ASSERT_EQ(bytes->len, 513);
    for (unsigned i = 0; i < bytes->len; i++)
        ASSERT_EQ(bytes->data[i], i % 256);

    strcpy(source + end, "256)");
    ASSERT_EQ(read_from_string(source), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "bytevector literal: byte out of range");
    PASS();
}

TEST(read_bytevector_rejects_a_cycle_in_a_labelled_tail)
{
    reader_reset_labels();
    unsigned result = read_from_string("#u8(1 . #0=(2 . #0#))");
    reader_reset_labels();
    ASSERT_EQ(result, TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "bytevector literal: circular list");
    PASS();
}

TEST(read_bytevector_literal_shapes)
{
    unsigned x = read_from_string("#u8()");
    ASSERT(CELL_TYPE(x) == BT_BYTEVEC);
    ASSERT_EQ(((bytevec_data *)CELL_PTR(x))->len, 0);
    x = read_from_string("#u8(1 . #0=(2 3))");
    reader_reset_labels();
    ASSERT(CELL_TYPE(x) == BT_BYTEVEC);
    const bytevec_data *bytes = CELL_PTR(x);
    ASSERT_EQ(bytes->len, 3);
    ASSERT_EQ(bytes->data[0], 1);
    ASSERT_EQ(bytes->data[1], 2);
    ASSERT_EQ(bytes->data[2], 3);
    ASSERT(read_from_string("#u8(1 . 2)") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "bytevector literal: improper list");
    ASSERT(read_from_string("#u8(1 -1)") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "bytevector literal: byte out of range");
    ASSERT(read_from_string("#u") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unexpected end of file after #u");
    ASSERT(read_from_string("#u8") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unexpected end of file after #u8");
    ASSERT(read_from_string("#u9") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "unknown # syntax: #u9");
    PASS();
}

TEST(read_bytevector_preserves_bytes_across_the_cached_prefix)
{
    char literal[512] = "#u8(";
    size_t used = 4;
    for (unsigned i = 0; i < 140; i++)
        used += (size_t)snprintf(literal + used, sizeof(literal) - used,
                                 "%u ", i < 130 ? i : 255);
    ASSERT(used + 2 <= sizeof(literal));
    literal[used++] = ')';
    literal[used] = '\0';
    unsigned obj = read_from_string(literal);
    ASSERT(IS_BYTEVEC(obj));
    const bytevec_data *bytes = CELL_PTR(obj);
    ASSERT_EQ(bytes->len, 140);
    for (unsigned i = 0; i < bytes->len; i++)
        ASSERT_EQ(bytes->data[i], i < 130 ? i : 255);
    PASS();
}

// Multi-byte sequences are decoded from the reader's byte stream in three
// places - symbol tokens (which fold case), character literals, and string
// literals (whose escapes can assemble UTF-8 one byte at a time).
TEST(utf8_validation_accepts_an_omitted_diagnostic)
{
    const char invalid[] = "\xe2";
    size_t offset = 0;
    uint32_t scalar;
    ASSERT(!scheme_utf8_decode_next(invalid, 1, &offset, &scalar, NULL));
    ASSERT_EQ(offset, 0);
    ASSERT(!scheme_utf8_count_range(invalid, 1, NULL, NULL, NULL));
    ASSERT(!scheme_utf8_byte_offset_for_index("abc", 4, true, &offset, NULL));
    PASS();
}

TEST(utf8_scalar_width_and_encoding_at_boundaries)
{
    ASSERT(!is_valid_unicode_scalar(-1));
    ASSERT(!is_valid_unicode_scalar(INT64_MAX));
    ASSERT(is_valid_unicode_scalar(0));
    const struct {
        uint32_t scalar;
        size_t width;
    } cases[] = {
        {0, 0}, {1, 1}, {0x7f, 1}, {0x80, 2}, {0x7ff, 2},
        {0x800, 3}, {0xd7ff, 3}, {0xd800, 0}, {0xdfff, 0},
        {0xe000, 3}, {0xffff, 3}, {0x10000, 4}, {0x10ffff, 4},
        {0x110000, 0}, {UINT32_MAX, 0},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        char bytes[4];
        size_t len = 0;
        ASSERT_EQ(scheme_utf8_scalar_width(cases[i].scalar), cases[i].width);
        ASSERT_EQ(scheme_utf8_encode_scalar(cases[i].scalar, bytes, &len),
                  cases[i].width != 0);
        if (len) {
            size_t offset = 0;
            uint32_t decoded;
            const char *error = NULL;
            ASSERT_EQ(len, cases[i].width);
            ASSERT(scheme_utf8_decode_next(bytes, len, &offset, &decoded,
                                           &error));
            ASSERT_EQ(decoded, cases[i].scalar);
            ASSERT_EQ(offset, len);
        }
    }
    PASS();
}

TEST(utf8_two_byte_sequences_decode_only_valid_continuations)
{
    for (unsigned lead = 0xc2; lead <= 0xdf; lead++) {
        for (unsigned next = 0; next <= 0xff; next++) {
            char bytes[] = {(char)lead, (char)next};
            size_t offset = 0;
            uint32_t scalar;
            const char *error = NULL;
            bool valid = next >= 0x80 && next <= 0xbf;
            ASSERT_EQ(scheme_utf8_decode_next(bytes, sizeof(bytes), &offset,
                                               &scalar, &error), valid);
            if (valid) {
                ASSERT_EQ(offset, 2);
                ASSERT_EQ(scalar, ((lead & 0x1f) << 6) | (next & 0x3f));
            } else {
                ASSERT_EQ(offset, 0);
                ASSERT_STR_EQ(error, "invalid UTF-8 continuation byte");
            }
        }
    }
    PASS();
}

TEST(utf8_count_range_checks_every_byte_in_ascii_chunks)
{
    char storage[] = "_abcdefghijklmnop";
    char *data = storage + 1;
    size_t count;
    bool ascii;
    const char *error = NULL;
    ASSERT(scheme_utf8_count_range(data, 16, &count, &ascii, &error));
    ASSERT_EQ(count, 16);
    ASSERT(ascii);
    for (unsigned i = 0; i < 16; i++) {
        char saved = data[i];
        data[i] = 0;
        ASSERT(!scheme_utf8_count_range(data, 16, &count, &ascii, &error));
        ASSERT_STR_EQ(error, "null character in string");
        data[i] = saved;
    }

    data[7] = (char)0xc3;
    data[8] = (char)0xa9;
    ASSERT(scheme_utf8_count_range(data, 16, &count, &ascii, &error));
    ASSERT_EQ(count, 15);
    ASSERT(!ascii);
    PASS();
}

TEST(read_utf8_sequences_in_literals)
{
    unsigned x = read_from_string("\xC3\x84" "BC");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "\xC3\xA4" "bc");

    // Truncated by EOF or a delimiter, a stray continuation byte, a
    // surrogate, a value past U+10FFFF, and a byte that never leads.
    const char *bad_symbols[] = {"a\xC3",         "ab\xE2\x82 cd",
                                 ("\x80" "abc"),  "\xED\xA0\x80",
                                 "\xF4\x90\x80\x80", "\xF5\x80\x80\x80"};
    for (size_t i = 0; i < sizeof(bad_symbols) / sizeof(bad_symbols[0]); i++) {
        ASSERT(read_from_string(bad_symbols[i]) == TOK_ERROR);
        ASSERT_STR_EQ(ctx.last_error, "symbol contains invalid UTF-8");
    }

    x = read_from_string("#\\\xF0\x9F\x98\x89");
    ASSERT(CELL_TYPE(x) == BT_CHAR);
    ASSERT_EQ(CELL_ID(x), 0x1F609);
    x = read_from_string("(#\\\xC3\xA9)");
    ASSERT(IS_PAIR(x));
    ASSERT_EQ(CELL_ID(car(x)), 0xE9);
    ASSERT(cdr(x) == 0);
    ASSERT(read_from_string("#\\\xC3x") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error,
                  "character literal: invalid UTF-8 continuation byte");
    ASSERT(read_from_string("#\\\xED\xA0\x80") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "character literal: invalid UTF-8 sequence");
    ASSERT(read_from_string("#\\\xC1\x81") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error,
                  "character literal: invalid UTF-8 leading byte");

    x = read_from_string("\"\\303\\251\\x41;\"");
    ASSERT(IS_STRING(x));
    ASSERT_STR_EQ(GET_STRING_PTR(x), "\xC3\xA9" "A");
    ASSERT(read_from_string("\"\xC3\"") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "string literal contains invalid UTF-8");
    ASSERT(read_from_string("\"\\x0;\"") == TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "invalid string character scalar value");
    PASS();
}

TEST(read_datum_label_number)
{
    unsigned x = read_from_string("#0=42");
    ASSERT(IS_NUM(x));
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

TEST(read_datum_label_empty_list)
{
    unsigned x = read_from_string("#0=()");
    ASSERT_EQ(x, 0);
    PASS();
}

TEST(read_datum_label_cyclic_pair)
{
    unsigned x = read_from_string("#0=(a . #0#)");
    ASSERT(IS_PAIR(x));
    ASSERT(CELL_TYPE(car(x)) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(car(x))], "a");
    ASSERT_EQ(cdr(x), x);
    PASS();
}

TEST(read_datum_label_cyclic_vector)
{
    unsigned x = read_from_string("#0=#(#0#)");
    ASSERT(CELL_TYPE(x) == BT_VECTOR);
    ASSERT_EQ(vector_len(x), 1);
    ASSERT_EQ(vector_data_ptr(x)[0], x);
    PASS();
}

TEST(read_vector_releases_chunk_roots_after_a_dotted_element)
{
    int roots = gc_mark();
    ASSERT_EQ(read_from_string("#(1 2 3 4 5 6 7 8 9 . 10)"), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "dot not allowed in vector literal");
    ASSERT_EQ(gc_mark(), roots);
    unsigned vec = read_from_string("#(11 12 13 14 15 16 17 18 19)");
    ASSERT(IS_VECTOR(vec));
    ASSERT_EQ(vector_len(vec), 9);
    ASSERT_EQ(CELL_ID(vector_data_ptr(vec)[8]), 19);
    ASSERT_EQ(gc_mark(), roots);
    PASS();
}

TEST(read_shared_vector_labels_across_chunks)
{
    char source[256] = "#0=#(#1=(a)";
    size_t end = strlen(source);
    for (unsigned i = 1; i < 72; i++) {
        source[end++] = ' ';
        source[end++] = '0';
    }
    strcpy(source + end, " #1# #0#)");
    reader_reset_labels();
    unsigned result = read_from_string(source);
    reader_reset_labels();
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 74);
    const unsigned *data = vector_data_ptr(result);
    ASSERT(IS_PAIR(data[0]));
    ASSERT_EQ(data[72], data[0]);
    ASSERT_EQ(data[73], result);
    PASS();
}

TEST(read_chained_labels_in_large_shared_graph)
{
    const unsigned count = 40000;
    char *source = malloc((size_t)count * 2 + 64);
    ASSERT(source != NULL);
    char *cursor = source;
    const char *prefix = "#1=#2=(";
    memcpy(cursor, prefix, strlen(prefix));
    cursor += strlen(prefix);
    for (unsigned i = 1; i < count; i++) {
        *cursor++ = '0';
        *cursor++ = ' ';
    }
    strcpy(cursor, "#(#1# #2#))");
    unsigned value = read_from_string(source);
    free(source);
    ASSERT(IS_PAIR(value));
    unsigned tail = value;
    for (unsigned i = 1; i < count; i++) {
        ASSERT(IS_PAIR(tail));
        tail = cdr(tail);
    }
    ASSERT(IS_PAIR(tail));
    ASSERT_EQ(cdr(tail), 0);
    unsigned shared = car(tail);
    ASSERT(IS_VECTOR(shared));
    ASSERT_EQ(vector_data_ptr(shared)[0], value);
    ASSERT_EQ(vector_data_ptr(shared)[1], value);
    PASS();
}

TEST(read_datum_label_rejects_missing_datum)
{
    unsigned x = read_from_string("#0=");
    ASSERT(x == TOK_ERROR);
    PASS();
}

TEST(read_datum_label_rejects_bare_self_reference)
{
    ASSERT(read_from_string("#0=#0#") == TOK_ERROR);
    PASS();
}

TEST(read_datum_label_rejects_special_tokens)
{
    ASSERT(read_from_string("#0=)") == TOK_ERROR);
    ASSERT(read_from_string("#0=.") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Quotes
// ============================================================================

TEST(read_quote)
{
    unsigned x = read_from_string("'foo");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(car(x) == ctx.atom_quote);
    ASSERT(CELL_TYPE(cadr(x)) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(cadr(x))], "foo");
    PASS();
}

TEST(read_quasiquote)
{
    unsigned x = read_from_string("`foo");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(car(x) == ctx.atom_quasiquote);
    PASS();
}

TEST(read_unquote)
{
    unsigned x = read_from_string(",foo");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(car(x) == ctx.atom_unquote);
    PASS();
}

TEST(read_unquote_splicing)
{
    unsigned x = read_from_string(",@foo");
    ASSERT(CELL_TYPE(x) == BT_CONS);
    ASSERT(car(x) == ctx.atom_unquote_splicing);
    PASS();
}

TEST(read_prefix_rejects_missing_datum)
{
    ASSERT(read_from_string("'") == TOK_ERROR);
    ASSERT(read_from_string("`") == TOK_ERROR);
    ASSERT(read_from_string(",") == TOK_ERROR);
    ASSERT(read_from_string(",@") == TOK_ERROR);
    PASS();
}

TEST(read_prefix_rejects_special_tokens)
{
    ASSERT(read_from_string("')") == TOK_ERROR);
    ASSERT(read_from_string("'.") == TOK_ERROR);
    ASSERT(read_from_string("`)") == TOK_ERROR);
    ASSERT(read_from_string("`,)") == TOK_ERROR);
    ASSERT(read_from_string(",)") == TOK_ERROR);
    ASSERT(read_from_string(",@)") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Reader Tests - Comments
// ============================================================================

TEST(read_skip_comment)
{
    unsigned x = read_from_string("; this is a comment\n42");
    ASSERT(CELL_TYPE(x) == BT_NUM);
    ASSERT_EQ(CELL_ID(x), 42);
    PASS();
}

// ============================================================================
// Reader Tests - Ellipsis
// ============================================================================

TEST(read_ellipsis)
{
    unsigned x = read_from_string("...");
    ASSERT(CELL_TYPE(x) == BT_ATOM);
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(x)], "...");
    PASS();
}

// ============================================================================
// Reader Tests - Position Tracking
// ============================================================================

TEST(reader_tracks_line)
{
    FILE *f = fmemopen((void *)"line1\nline2\n42", 14, "r");
    read_obj_port(f);
    reader_forget_port(f);
    fclose(f);
    // After reading, line should have advanced
    // (We can't directly test internal state, but test API works)
    ASSERT(reader_get_line() >= 1);
    PASS();
}

TEST(reader_preserves_multi_char_pushback_across_port_reads)
{
    // Reading "ab" leaves the peeked delimiter in the port's pushback; an
    // unread of 'b' (as unread-char does) stacks a second byte on it. Both
    // must survive into the next read of the same port.
    FILE *f = fmemopen((void *)"ab cd", 5, "r");
    ASSERT(f != NULL);

    unsigned first = read_obj_port(f);
    ASSERT(IS_SYMBOL(first));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(first)], "ab");
    ASSERT_EQ(reader_port_pending_bytes(f), 1);

    ASSERT(reader_port_ungetc(f, 'b'));
    ASSERT_EQ(reader_port_pending_bytes(f), 2);
    ASSERT_EQ(reader_port_peekc(f), 'b');
    ASSERT_EQ(reader_port_pending_bytes(f), 2);

    unsigned second = read_obj_port(f);
    ASSERT(IS_SYMBOL(second));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(second)], "b");
    ASSERT_EQ(reader_port_getc(f), ' ');
    ASSERT_EQ(reader_port_peekc(f), 'c');

    unsigned third = read_obj_port(f);
    ASSERT(IS_SYMBOL(third));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(third)], "cd");

    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(first_character_read_can_be_unread_before_a_datum_read)
{
    FILE *f = fmemopen((void *)"fresh", 5, "r");
    ASSERT(f != NULL);
    ASSERT_EQ(reader_port_getc(f), 'f');
    ASSERT(reader_port_ungetc(f, 'f'));
    unsigned datum = read_obj_port(f);
    ASSERT(IS_SYMBOL(datum));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(datum)], "fresh");
    ASSERT_EQ(reader_port_getc(f), EOF);
    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(port_byte_sequence_pushback_is_atomic)
{
    char data[] = {(char)0xCE, (char)0xBB, 'X'};
    const char wrong[] = {(char)0xC2, (char)0xBB};
    const char correct[] = {(char)0xCE, (char)0xBB};
    FILE *port = fmemopen(data, sizeof(data), "r");
    ASSERT(port != NULL);
    ASSERT_EQ(reader_port_getc(port), 0xCE);
    ASSERT_EQ(reader_port_getc(port), 0xBB);
    ASSERT(!reader_port_unget_bytes(port, wrong, sizeof(wrong)));
    ASSERT_EQ(reader_port_pending_bytes(port), 0);
    ASSERT(reader_port_unget_bytes(port, correct, sizeof(correct)));
    ASSERT_EQ(reader_port_pending_bytes(port), 2);
    ASSERT_EQ(reader_port_getc(port), 0xCE);
    ASSERT_EQ(reader_port_getc(port), 0xBB);
    ASSERT_EQ(reader_port_getc(port), 'X');
    reader_forget_port(port);
    fclose(port);
    PASS();
}

TEST(port_pushback_spans_history_wrap)
{
    char data[] = "0123456789abcdef0123456789abcd\nλZ";
    FILE *port = fmemopen(data, sizeof(data) - 1, "r");
    ASSERT(port != NULL);
    for (unsigned i = 0; i < 33; i++)
        ASSERT_EQ(reader_port_getc(port), (unsigned char)data[i]);
    // The two bytes of lambda straddle the end of the 16-byte history.
    ASSERT(reader_port_unget_bytes(port, "λ", 2));
    ASSERT(!reader_port_unget_bytes(port, "x", 1));
    ASSERT_EQ(reader_port_pending_bytes(port), 2);
    ASSERT(reader_port_unget_bytes(port, data + 17, 14));
    ASSERT(!reader_port_ungetc(port, data[16]));
    ASSERT_EQ(reader_port_pending_bytes(port), 16);
    for (unsigned i = 17; i < sizeof(data) - 1; i++) {
        ASSERT_EQ(reader_port_peekc(port), (unsigned char)data[i]);
        ASSERT_EQ(reader_port_getc(port), (unsigned char)data[i]);
    }
    ASSERT_EQ(reader_port_getc(port), EOF);
    reader_forget_port(port);
    fclose(port);
    PASS();
}

TEST(line_chunks_preserve_pushback_and_reader_positions)
{
    char data[] = "123456789012345678901234567890 42\n17\nxyz";
    FILE *port = fmemopen(data, sizeof(data) - 1, "r");
    ASSERT(port != NULL);
    char buf[64];
    ASSERT_EQ(reader_port_line_chunk(port, buf, 30), 30);
    ASSERT(reader_port_unget_bytes(port, data + 14, 16));
    ASSERT_EQ(reader_port_line_chunk(port, buf, 12), 12);
    ASSERT_EQ(memcmp(buf, data + 14, 12), 0);
    ASSERT_EQ(reader_port_pending_bytes(port), 4);
    ASSERT_EQ(reader_port_line_chunk(port, buf, 5), 5);
    ASSERT_EQ(memcmp(buf, data + 26, 5), 0);
    ASSERT(deep_equal(read_obj_repl(port), MAKE_FIXNUM(42)));
    ASSERT_EQ(reader_get_line(), 1);
    ASSERT_EQ(reader_get_col(), 33);
    ASSERT_EQ(reader_port_line_chunk(port, buf, sizeof(buf)), 1);
    ASSERT_EQ(buf[0], '\n');
    ASSERT(deep_equal(read_obj_repl(port), MAKE_FIXNUM(17)));
    ASSERT_EQ(reader_get_line(), 2);
    ASSERT_EQ(reader_get_col(), 2);
    reader_forget_port(port);
    fclose(port);
    PASS();
}

TEST(interleaved_ports_preserve_pushback_when_one_is_forgotten)
{
    FILE *first = fmemopen((void *)"ab", 2, "r");
    FILE *second = fmemopen((void *)"xy", 2, "r");
    ASSERT(first != NULL && second != NULL);
    ASSERT_EQ(reader_port_getc(first), 'a');
    ASSERT_EQ(reader_port_getc(second), 'x');
    ASSERT(reader_port_ungetc(first, 'a'));
    ASSERT(reader_port_ungetc(second, 'x'));
    ASSERT_EQ(reader_port_peekc(first), 'a');
    reader_forget_port(second);
    fclose(second);
    ASSERT_EQ(reader_port_getc(first), 'a');
    ASSERT_EQ(reader_port_getc(first), 'b');
    ASSERT_EQ(reader_port_getc(first), EOF);
    reader_forget_port(first);
    fclose(first);
    PASS();
}

TEST(port_offset_tracking_still_detects_external_reads)
{
    // reader_port_getc counts bytes instead of calling ftell, so the saved
    // offset must stay exact: a read behind the reader's back has to drop
    // the now-stale pushback, while one the reader is told about keeps it.
    FILE *f = fmemopen((void *)"abcdef", 6, "r");
    ASSERT(f != NULL);
    ASSERT_EQ(reader_port_getc(f), 'a');
    ASSERT(reader_port_ungetc(f, 'a'));
    ASSERT_EQ(fgetc(f), 'b'); // not reported to the reader
    unsigned datum = read_obj_port(f);
    ASSERT(IS_SYMBOL(datum));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(datum)], "cdef");
    reader_forget_port(f);
    fclose(f);

    f = fmemopen((void *)"abcdef", 6, "r");
    ASSERT(f != NULL);
    ASSERT_EQ(reader_port_getc(f), 'a');
    ASSERT_EQ(reader_port_getc(f), 'b');
    char buf[2];
    ASSERT_EQ(fread(buf, 1, 2, f), 2);
    reader_port_note_bytes_read(f, 2);
    ASSERT(reader_port_ungetc(f, 'b'));
    datum = read_obj_port(f);
    ASSERT(IS_SYMBOL(datum));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(datum)], "bef");
    reader_forget_port(f);
    fclose(f);
    PASS();
}

TEST(read_obj_from_memory_reports_consumed_bytes_and_fold_case)
{
    const char *src = "(a b) FOO #!no-fold-case BAR baz";
    size_t len = strlen(src), pos = 0, used = 0;
    bool no_fold_case = false;

    unsigned list = read_obj_from_memory(src, len, &used, &no_fold_case);
    ASSERT(IS_PAIR(list));
    ASSERT_EQ(used, 5); // the closing paren ends the datum, nothing peeked
    pos += used;

    unsigned foo = read_obj_from_memory(src + pos, len - pos, &used,
                                        &no_fold_case);
    ASSERT(IS_SYMBOL(foo));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(foo)], "foo");
    ASSERT_EQ(used, 4); // " FOO", leaving the peeked space unread
    ASSERT(!no_fold_case);
    pos += used;

    unsigned bar = read_obj_from_memory(src + pos, len - pos, &used,
                                        &no_fold_case);
    ASSERT(IS_SYMBOL(bar));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(bar)], "BAR");
    ASSERT(no_fold_case);
    pos += used;

    unsigned baz = read_obj_from_memory(src + pos, len - pos, &used,
                                        &no_fold_case);
    ASSERT(IS_SYMBOL(baz));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(baz)], "baz");
    pos += used;
    ASSERT_EQ(pos, len);

    unsigned eof = read_obj_from_memory(src + pos, 0, &used, &no_fold_case);
    ASSERT(is_eof_object(eof));
    ASSERT_EQ(used, 0);
    PASS();
}

TEST(read_trailing_dot_decimal)
{
    unsigned x = read_from_string("12.");
    ASSERT(IS_INEXACT(x));
    ASSERT(to_double(x) == 12.0);
    PASS();
}


// ============================================================================
// Regression tests (reader/writer review)
// ============================================================================

// Read every datum in str, up to max; returns how many were read.
static unsigned read_all_from_string(const char *str, unsigned *out,
                                     unsigned max)
{
    FILE *f = fmemopen((void *)str, strlen(str), "r");
    if (!f)
        return 0;
    unsigned n = 0;
    while (n < max) {
        unsigned x = read_obj_port(f);
        if (x == TOK_ERROR || is_eof_object(x))
            break;
        out[n++] = x;
    }
    reader_forget_port(f);
    fclose(f);
    return n;
}

static bool int_value_is(unsigned x, int64_t n)
{
    return (IS_FIXNUM(x) && FIXNUM_VALUE(x) == n) ||
           (IS_NUM(x) && CELL_ID(x) == n);
}

static bool symbol_named(unsigned x, const char *name)
{
    return IS_SYMBOL(x) && strcmp(ctx.atom_table[CELL_ID(x)], name) == 0;
}

// Render with one of the writer entry points into a malloc'd string.
static char *render(bool (*writer)(unsigned, FILE *), unsigned x, bool *ok)
{
    char *buf = NULL;
    size_t len = 0;
    FILE *f = open_memstream(&buf, &len);
    if (!f)
        return NULL;
    bool result = writer(x, f);
    fclose(f);
    if (ok)
        *ok = result;
    return buf;
}

TEST(read_labeled_booleans_stay_booleans)
{
    unsigned x = read_from_string("#0=#t");
    ASSERT(x == ctx.atom_true);
    x = read_from_string("#0=#f");
    ASSERT(x == ctx.atom_false);
    x = read_from_string("(#0=#f #0#)");
    ASSERT(IS_PAIR(x) && car(x) == ctx.atom_false &&
           car(cdr(x)) == ctx.atom_false);
    x = read_from_string("(#1=#t #0=#1#)");
    ASSERT(IS_PAIR(x) && car(x) == ctx.atom_true &&
           car(cdr(x)) == ctx.atom_true);
    PASS();
}

TEST(read_dot_inside_token_is_a_constituent)
{
    unsigned x = read_from_string("(-a. b)");
    ASSERT(IS_PAIR(x) && symbol_named(car(x), "-a."));
    ASSERT(IS_PAIR(cdr(x)) && symbol_named(car(cdr(x)), "b"));
    ASSERT(cdr(cdr(x)) == 0);
    x = read_from_string("(x ->. y)");
    ASSERT(IS_PAIR(cdr(x)) && symbol_named(car(cdr(x)), "->."));
    ASSERT(symbol_named(read_from_string("+."), "+."));
    ASSERT(symbol_named(read_from_string("1+."), "1+."));
    // Numbers containing '.' and the delimited dot marker are unchanged
    ASSERT(IS_INEXACT(read_from_string("-5.")));
    ASSERT(IS_INEXACT(read_from_string("1.e5")));
    x = read_from_string("(1 . 2)");
    ASSERT(IS_PAIR(x) && int_value_is(cdr(x), 2));
    PASS();
}

TEST(read_dot_initial_identifiers)
{
    ASSERT(symbol_named(read_from_string("...x"), "...x"));
    ASSERT(symbol_named(read_from_string("...."), "...."));
    unsigned x = read_from_string("(a ...)");
    ASSERT(IS_PAIR(cdr(x)) && symbol_named(car(cdr(x)), "..."));
    ASSERT(cdr(cdr(x)) == 0);
    PASS();
}

TEST(read_rejected_numeric_spellings_are_symbols)
{
    ASSERT(symbol_named(read_from_string("1/-2"), "1/-2"));
    ASSERT(symbol_named(read_from_string("1/+2"), "1/+2"));
    ASSERT(symbol_named(read_from_string("1i"), "1i"));
    ASSERT(read_from_string("1/0") == TOK_ERROR);
    ASSERT(read_from_string("-3/00") == TOK_ERROR);
    ASSERT(parse_number_string("1/-2", 10) == ctx.atom_false);
    ASSERT(parse_number_string("1i", 10) == ctx.atom_false);
    ASSERT(parse_number_string("1/2i", 10) == ctx.atom_false);
    ASSERT(parse_number_string("#xai", 10) == ctx.atom_false);
    ASSERT(IS_COMPLEX(parse_number_string("+1i", 10)));
    ASSERT(IS_COMPLEX(parse_number_string("-1/2i", 10)));
    ASSERT(IS_COMPLEX(parse_number_string("#x+ai", 10)));
    ASSERT(IS_COMPLEX(parse_number_string("+inf.0i", 10)));
    PASS();
}

TEST(parse_radix_machine_boundaries)
{
    unsigned x = parse_number_string("#x-8000000000000000", 10);
    ASSERT(IS_NUM(x) && CELL_ID(x) == INT64_MIN);
    x = parse_number_string("7fffFFFFffffFFFF", 16);
    ASSERT(IS_NUM(x) && CELL_ID(x) == INT64_MAX);
    ASSERT(IS_BIGNUM(parse_number_string("8000000000000000", 16)));
    ASSERT(IS_BIGNUM(parse_number_string("-8000000000000001", 16)));
    x = parse_number_string("#x-8000000000000000/10", 10);
    ASSERT(IS_NUM(x) && CELL_ID(x) == INT64_MIN / 16);
    x = parse_number_string("#i#b-0", 10);
    ASSERT(IS_INEXACT(x) && signbit(to_double(x)));
    ASSERT(parse_number_string("123Z", 35) == ctx.atom_false);
    ASSERT(parse_number_string("#b1/00", 10) == ctx.atom_false);
    PASS();
}

TEST(parse_number_any_radix)
{
    unsigned x = parse_number_string("10", 3);
    ASSERT(int_value_is(x, 3));
    x = parse_number_string("-zz", 36);
    ASSERT(int_value_is(x, -1295));
    x = parse_number_string("1i", 20); // 'i' is a digit in radix 20
    ASSERT(int_value_is(x, 38));
    x = parse_number_string("12/21", 3); // 5/7
    ASSERT(IS_RATIONAL(x));
    x = parse_number_string("#x10", 3); // prefix overrides the radix
    ASSERT(int_value_is(x, 16));
    x = parse_number_string("#i11", 7);
    ASSERT(IS_INEXACT(x) && to_double(x) == 8.0);
    ASSERT(parse_number_string("3", 3) == ctx.atom_false);
    ASSERT(parse_number_string("1.5", 3) == ctx.atom_false);
    ASSERT(parse_number_string("10", 1) == ctx.atom_false);
    ASSERT(parse_number_string("10", 37) == ctx.atom_false);
    PASS();
}

TEST(parse_exact_polar_is_exact)
{
    unsigned x = parse_number_string("#e1e2@1", 10);
    ASSERT(is_numeric(x) && is_exact(x) && IS_COMPLEX(x));
    x = parse_number_string("#e2@0", 10);
    ASSERT(int_value_is(x, 2));
    x = parse_number_string("1e2@1", 10);
    ASSERT(IS_COMPLEX(x) && !is_exact(x));
    PASS();
}

TEST(read_escaped_identifier_rejects_nul_scalar)
{
    ASSERT(read_from_string("|a\\x0;b|") == TOK_ERROR);
    PASS();
}

TEST(read_vertical_line_is_a_delimiter)
{
    unsigned xs[4];
    ASSERT_EQ(read_all_from_string("a|b|c", xs, 4), 3);
    ASSERT(symbol_named(xs[0], "a"));
    ASSERT(symbol_named(xs[1], "b"));
    ASSERT(symbol_named(xs[2], "c"));
    ASSERT_EQ(read_all_from_string("#t|x y|", xs, 4), 2);
    ASSERT(xs[0] == ctx.atom_true && symbol_named(xs[1], "x y"));
    PASS();
}

TEST(read_many_and_large_datum_labels)
{
    // Large label numbers bypass the direct index
    unsigned x = read_from_string("(#300000=(a) #300000# #7=(b) #7#)");
    ASSERT(IS_PAIR(x) && car(x) == car(cdr(x)));
    ASSERT(car(cdr(cdr(x))) == car(cdr(cdr(cdr(x)))));
    // Chained labels share one object
    x = read_from_string("#0=#1=(#0# #1#)");
    ASSERT(IS_PAIR(x) && car(x) == x && car(cdr(x)) == x);
    // Labels do not leak between reads
    ASSERT(read_from_string("#0#") == TOK_ERROR);
    PASS();
}

TEST(read_many_sparse_datum_labels)
{
    enum { COUNT = 8192 };
    size_t capacity = (size_t)COUNT * 64 + 4;
    char *source = malloc(capacity);
    ASSERT(source != NULL);
    size_t used = 0;
    source[used++] = '(';
    for (int i = 0; i < COUNT; i++) {
        int label = INT_MAX - i * 65537;
        int n = snprintf(source + used, capacity - used, "#%d=(%d) ", label, i);
        ASSERT(n > 0 && (size_t)n < capacity - used);
        used += (size_t)n;
    }
    for (int i = 0; i < COUNT; i++) {
        int label = INT_MAX - i * 65537;
        int n = snprintf(source + used, capacity - used, "#%d# ", label);
        ASSERT(n > 0 && (size_t)n < capacity - used);
        used += (size_t)n;
    }
    source[used++] = ')';
    source[used] = '\0';

    unsigned values = read_from_string(source);
    free(source);
    ASSERT(IS_PAIR(values));
    unsigned references = values;
    for (int i = 0; i < COUNT; i++) {
        ASSERT(IS_PAIR(references));
        references = cdr(references);
    }
    for (int i = 0; i < COUNT; i++) {
        ASSERT(IS_PAIR(values) && IS_PAIR(references));
        ASSERT(car(values) == car(references));
        ASSERT(IS_PAIR(car(values)) && IS_NUM(car(car(values))) &&
               CELL_ID(car(car(values))) == i);
        values = cdr(values);
        references = cdr(references);
    }
    ASSERT(references == 0);
    ASSERT(read_from_string("#2147483647#") == TOK_ERROR);
    ASSERT(read_from_string("(#2147483647=(x) #2147483647=(y))") == TOK_ERROR);
    PASS();
}

TEST(read_sparse_datum_labels_reset_between_reads)
{
    const char *source = "(#262143=(a) #262144=(b) #2147483647=(c) "
                         "#262144# #2147483647# #262143#)";
    for (int i = 0; i < 100; i++) {
        unsigned items = read_from_string(source);
        ASSERT(IS_PAIR(items));
        unsigned a = car(items);
        unsigned b = car(cdr(items));
        unsigned c = car(cdr(cdr(items)));
        unsigned rest = cdr(cdr(cdr(items)));
        ASSERT(car(rest) == b);
        ASSERT(car(cdr(rest)) == c);
        ASSERT(car(cdr(cdr(rest))) == a);
    }
    ASSERT(read_from_string("(#262144=(a) #262144=(b))") == TOK_ERROR);
    ASSERT(read_from_string("#262144#") == TOK_ERROR);
    unsigned item = read_from_string("#262144=(ok)");
    ASSERT(IS_PAIR(item) && symbol_named(car(item), "ok"));
    PASS();
}

TEST(read_chained_sparse_labels_preserve_references)
{
    unsigned items = read_from_string(
        "(#1000000=#2147483647=(x) #1000000# #2147483647#)");
    ASSERT(IS_PAIR(items));
    unsigned value = car(items);
    ASSERT(value == car(cdr(items)) && value == car(cdr(cdr(items))));

    items = read_from_string(
        "(#1000000=#2147483647=(#1000000# #2147483647#) "
        "#1000000# #2147483647#)");
    ASSERT(IS_PAIR(items));
    value = car(items);
    ASSERT(IS_PAIR(value));
    ASSERT(car(value) == value && car(cdr(value)) == value);
    ASSERT(value == car(cdr(items)) && value == car(cdr(cdr(items))));

    items = read_from_string(
        "(#1000000=#2147483647=(#2147483647#) #1000000# #2147483647#)");
    ASSERT(IS_PAIR(items));
    value = car(items);
    ASSERT(IS_PAIR(value) && car(value) == value);
    ASSERT(value == car(cdr(items)) && value == car(cdr(cdr(items))));
    PASS();
}

TEST(write_labels_cycles_only)
{
    GC_GUARD;
    unsigned shared = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&shared);
    unsigned tail = alloc_cons(shared, 0);
    gc_protect(&tail);
    unsigned list = alloc_cons(shared, tail);
    gc_protect(&list);

    bool ok = false;
    char *s = render(write_obj_port_checked, list, &ok);
    ASSERT(ok && s && strcmp(s, "((1) (1))") == 0);
    free(s);
    s = render(display_obj_port_checked, list, &ok);
    ASSERT(ok && s && strcmp(s, "((1) (1))") == 0);
    free(s);
    s = render(write_shared_obj_port_checked, list, &ok);
    ASSERT(ok && s && strcmp(s, "(#0=(1) #0#)") == 0);
    free(s);

    // A cycle still gets a label from write
    unsigned cyc = alloc_cons(MAKE_FIXNUM(1), 0);
    gc_protect(&cyc);
    cell_set_cdr(cyc, cyc);
    s = render(write_obj_port_checked, cyc, &ok);
    ASSERT(ok && s && strcmp(s, "#0=(1 . #0#)") == 0);
    free(s);
    // Shared but acyclic substructure next to a cycle is printed in full
    unsigned both = alloc_cons(shared, 0);
    gc_protect(&both);
    both = alloc_cons(shared, both);
    both = alloc_cons(cyc, both);
    s = render(write_obj_port_checked, both, &ok);
    ASSERT(ok && s && strcmp(s, "(#0=(1 . #0#) (1) (1))") == 0);
    free(s);
    PASS();
}

TEST(display_does_not_escape_symbols)
{
    unsigned sym = read_from_string("|Hello World|");
    ASSERT(IS_SYMBOL(sym));
    bool ok = false;
    char *s = render(display_obj_port_checked, sym, &ok);
    ASSERT(ok && s && strcmp(s, "Hello World") == 0);
    free(s);
    s = render(write_obj_port_checked, sym, &ok);
    ASSERT(ok && s && strcmp(s, "|Hello World|") == 0);
    free(s);
    PASS();
}

TEST(writer_handles_a_non_utf8_symbol_from_the_c_api)
{
    unsigned sym = atom_from_string("\xff");
    bool ok = false;
    char *text = render(write_obj_port_checked, sym, &ok);
    ASSERT(ok && text);
    ASSERT_STR_EQ(text, "|\xff|");
    free(text);
    PASS();
}

TEST(written_dotted_symbols_read_back)
{
    const char *names[] = {"-a.", "+.", "->.", "1+."};
    for (unsigned i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        unsigned sym = alloc();
        CELL_TYPE(sym) = BT_ATOM;
        CELL_ID(sym) = intern(names[i]);
        bool ok = false;
        char *s = render(write_obj_port_checked, sym, &ok);
        ASSERT(ok && s);
        unsigned back = read_from_string(s);
        free(s);
        ASSERT(symbol_named(back, names[i]));
    }
    PASS();
}

TEST(write_reports_nesting_failure)
{
    GC_GUARD;
    unsigned x = 0;
    gc_protect(&x);
    for (int i = 0; i < 20000; i++)
        x = alloc_cons(x, 0);
    bool ok = true;
    char *s = render(write_obj_port_checked, x, &ok);
    ASSERT(!ok);
    free(s);
    ok = true;
    s = render(display_obj_port_checked, x, &ok);
    ASSERT(!ok);
    free(s);
    ok = true;
    s = render(write_shared_obj_port_checked, x, &ok);
    ASSERT(!ok);
    free(s);
    // The writer recovers for the next call
    s = render(write_obj_port_checked, MAKE_FIXNUM(7), &ok);
    ASSERT(ok && s && strcmp(s, "7") == 0);
    free(s);
    PASS();
}

TEST(reader_recovers_after_panic_state)
{
    // reader_recover_after_panic must leave a reader that treats EOF at top
    // level as the EOF object again.
    reader_recover_after_panic();
    ASSERT(is_eof_object(read_from_string(" ")));
    ASSERT(int_value_is(read_from_string("300"), 300));
    PASS();
}

// ============================================================================
// Main
// ============================================================================

int main(void)
{
    // Initialize interpreter infrastructure
    init_heap();
    init_keywords();

    printf("=== Reader Unit Tests ===\n");

    // Numbers
    RUN_TEST(read_positive_integer);
    RUN_TEST(read_negative_integer);
    RUN_TEST(read_zero);
    RUN_TEST(read_floating_point);
    RUN_TEST(read_complex_nonfinite_components);
    RUN_TEST(read_rational);
    RUN_TEST(read_bignum);
    RUN_TEST(read_hex_integer);
    RUN_TEST(read_octal_integer);
    RUN_TEST(read_binary_integer);
    RUN_TEST(read_prefixed_signed_integer);
    RUN_TEST(read_prefixed_uppercase_radix);
    RUN_TEST(read_prefixed_bignum);
    RUN_TEST(read_prefixed_int64_min);
    RUN_TEST(read_prefixed_integer_rejects_trailing_junk);
    RUN_TEST(read_exactness_and_radix_prefixes);
    RUN_TEST(read_prefixed_complex_exactness);
    RUN_TEST(parse_small_exact_boundaries);
    RUN_TEST(parse_complex_component_spans);
    RUN_TEST(read_repeated_imaginary_suffix_does_not_recurse);
    RUN_TEST(read_polar_numbers);
    RUN_TEST(read_malformed_rational_as_symbol);
    RUN_TEST(read_malformed_denominator_as_symbol);
    RUN_TEST(read_exact_decimal_rejects_scale_overflow);

    // Strings
    RUN_TEST(read_simple_string);
    RUN_TEST(read_string_with_escapes);
    RUN_TEST(read_string_hex_scalar_escape);
    RUN_TEST(read_string_multibyte_escape_grows_the_token_buffer);
    RUN_TEST(read_hex_scalar_escapes_accept_many_leading_zeroes);
    RUN_TEST(read_string_rejects_invalid_scalar_escapes);
    RUN_TEST(read_string_rejects_invalid_utf8);
    RUN_TEST(read_token_rejects_null_character);
    RUN_TEST(read_numeric_token_rejects_null_character);
    RUN_TEST(read_string_rejects_null_character);
    RUN_TEST(read_empty_string);

    // Characters
    RUN_TEST(read_char_literal);
    RUN_TEST(read_char_space);
    RUN_TEST(read_char_newline);
    RUN_TEST(read_char_tab);
    RUN_TEST(read_char_named_controls);
    RUN_TEST(read_char_hex_scalar);
    RUN_TEST(read_char_utf8_literal);
    RUN_TEST(read_char_rejects_invalid_scalar);
    RUN_TEST(read_char_rejects_multi_char_utf8_literal);
    RUN_TEST(read_char_rejects_eof);
    RUN_TEST(read_char_rejects_unknown_name);

    // Symbols
    RUN_TEST(read_symbol);
    RUN_TEST(read_symbol_case_insensitive);
    RUN_TEST(read_fold_case_directive);
    RUN_TEST(read_no_fold_case_directive);
    RUN_TEST(read_case_directive_persists_for_port);
    RUN_TEST(read_case_directive_can_toggle);
    RUN_TEST(read_optional_marker_as_reserved_object);
    RUN_TEST(read_rest_marker_as_reserved_object);
    RUN_TEST(read_default_object_as_reserved_object);
    RUN_TEST(read_unknown_directive_rejected);
    RUN_TEST(read_datum_comment_skips_one_object);
    RUN_TEST(read_datum_comment_skips_nested_object);
    RUN_TEST(read_datum_comment_rejects_missing_datum);
    RUN_TEST(read_nested_block_comment);
    RUN_TEST(read_block_comment_rejects_unterminated);
    RUN_TEST(read_symbol_with_special_chars);
    RUN_TEST(read_symbol_preserves_utf8_identifier);
    RUN_TEST(read_symbol_ascii_folds_without_mangling_utf8);
    RUN_TEST(read_symbol_unicode_foldcase);
    RUN_TEST(read_no_fold_case_preserves_unicode_identifier);
    RUN_TEST(read_symbol_rejects_invalid_utf8);
    RUN_TEST(read_escaped_identifier);
    RUN_TEST(read_escaped_numeric_identifier);
    RUN_TEST(read_escaped_identifier_rejects_invalid_escape);

    // Booleans
    RUN_TEST(read_true);
    RUN_TEST(read_false);
    RUN_TEST(read_boolean_aliases);
    RUN_TEST(read_boolean_rejects_invalid_suffix);

    // Lists
    RUN_TEST(read_empty_list);
    RUN_TEST(read_simple_list);
    RUN_TEST(read_dotted_pair);
    RUN_TEST(read_rejects_dot_without_preceding_object);
    RUN_TEST(read_large_flat_list_without_recursion);
    RUN_TEST(read_accepts_nesting_write_produces);
    RUN_TEST(read_rejects_excessive_nesting);
    RUN_TEST(read_nested_list);
    RUN_TEST(read_allows_eof_object_symbol_in_list);
    RUN_TEST(read_rejects_unterminated_list);
    RUN_TEST(read_rejects_unterminated_dotted_pair);

    // Vectors
    RUN_TEST(read_vector);
    RUN_TEST(read_empty_vector);
    RUN_TEST(read_rejects_unterminated_vector);
    RUN_TEST(read_bytevector);
    RUN_TEST(read_bytevector_rejects_out_of_range);
    RUN_TEST(read_bytevector_rejects_non_integer);
    RUN_TEST(read_bytevector_rejects_unterminated_literal);
    RUN_TEST(read_unknown_dispatch_has_valid_error_text);
    RUN_TEST(read_bytevector_rejects_incomplete_prefix);
    RUN_TEST(read_bytevector_literal_keeps_bytes_across_buffer_growth);
    RUN_TEST(read_bytevector_rejects_a_cycle_in_a_labelled_tail);
    RUN_TEST(read_bytevector_literal_shapes);
    RUN_TEST(read_bytevector_preserves_bytes_across_the_cached_prefix);
    RUN_TEST(utf8_validation_accepts_an_omitted_diagnostic);
    RUN_TEST(utf8_scalar_width_and_encoding_at_boundaries);
    RUN_TEST(utf8_two_byte_sequences_decode_only_valid_continuations);
    RUN_TEST(utf8_count_range_checks_every_byte_in_ascii_chunks);
    RUN_TEST(read_utf8_sequences_in_literals);
    RUN_TEST(read_datum_label_number);
    RUN_TEST(read_datum_label_empty_list);
    RUN_TEST(read_datum_label_cyclic_pair);
    RUN_TEST(read_datum_label_cyclic_vector);
    RUN_TEST(read_vector_releases_chunk_roots_after_a_dotted_element);
    RUN_TEST(read_shared_vector_labels_across_chunks);
    RUN_TEST(read_chained_labels_in_large_shared_graph);
    RUN_TEST(read_datum_label_rejects_missing_datum);
    RUN_TEST(read_datum_label_rejects_bare_self_reference);
    RUN_TEST(read_datum_label_rejects_special_tokens);

    // Quotes
    RUN_TEST(read_quote);
    RUN_TEST(read_quasiquote);
    RUN_TEST(read_unquote);
    RUN_TEST(read_unquote_splicing);
    RUN_TEST(read_prefix_rejects_missing_datum);
    RUN_TEST(read_prefix_rejects_special_tokens);

    // Comments
    RUN_TEST(read_skip_comment);

    // Ellipsis
    RUN_TEST(read_ellipsis);

    // Position tracking
    RUN_TEST(reader_tracks_line);
    RUN_TEST(reader_preserves_multi_char_pushback_across_port_reads);
    RUN_TEST(first_character_read_can_be_unread_before_a_datum_read);
    RUN_TEST(port_byte_sequence_pushback_is_atomic);
    RUN_TEST(port_pushback_spans_history_wrap);
    RUN_TEST(line_chunks_preserve_pushback_and_reader_positions);
    RUN_TEST(interleaved_ports_preserve_pushback_when_one_is_forgotten);
    RUN_TEST(port_offset_tracking_still_detects_external_reads);
    RUN_TEST(read_obj_from_memory_reports_consumed_bytes_and_fold_case);
    RUN_TEST(read_trailing_dot_decimal);
    RUN_TEST(read_labeled_booleans_stay_booleans);
    RUN_TEST(read_dot_inside_token_is_a_constituent);
    RUN_TEST(read_dot_initial_identifiers);
    RUN_TEST(read_rejected_numeric_spellings_are_symbols);
    RUN_TEST(parse_radix_machine_boundaries);
    RUN_TEST(parse_number_any_radix);
    RUN_TEST(parse_exact_polar_is_exact);
    RUN_TEST(read_escaped_identifier_rejects_nul_scalar);
    RUN_TEST(read_vertical_line_is_a_delimiter);
    RUN_TEST(read_many_and_large_datum_labels);
    RUN_TEST(read_many_sparse_datum_labels);
    RUN_TEST(read_sparse_datum_labels_reset_between_reads);
    RUN_TEST(read_chained_sparse_labels_preserve_references);
    RUN_TEST(write_labels_cycles_only);
    RUN_TEST(display_does_not_escape_symbols);
    RUN_TEST(writer_handles_a_non_utf8_symbol_from_the_c_api);
    RUN_TEST(written_dotted_symbols_read_back);
    RUN_TEST(write_reports_nesting_failure);
    RUN_TEST(reader_recovers_after_panic_state);

    TEST_SUMMARY("reader");
}
