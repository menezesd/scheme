/**
 * @file prim_compare.c
 * @brief Comparison operations for numbers, characters, and strings
 */

#include "prim_internal.h"
#include "utf8.h"
#include <float.h>

static bool is_exact_real_number(unsigned x)
{
    return IS_EXACT_INT(x) || IS_RATIONAL(x);
}

// A non-owning magnitude view of either an immediate/machine integer or a
// bignum. Comparisons below never allocate or move the Scheme heap.
typedef struct {
    const limb_t *limbs;
    size_t len;
    limb_t local[2];
    int sign;
} integer_view;

static bool integer_view_init(integer_view *view, unsigned value)
{
    int64_t n;
    if (exact_int64_value(value, &n)) {
        uint64_t magnitude = n < 0 ? (uint64_t)(-(n + 1)) + 1 : (uint64_t)n;
        view->local[0] = (limb_t)magnitude;
        view->local[1] = (limb_t)(magnitude >> LIMB_BITS);
        view->limbs = view->local;
        view->len = view->local[1] ? 2 : (view->local[0] ? 1 : 0);
        view->sign = (n > 0) - (n < 0);
        return true;
    }
    const bignum *number = IS_BIGNUM(value) ? get_bignum(value) : NULL;
    if (!number)
        return false;
    view->limbs = number->limbs;
    view->len = number->len;
    view->sign = bn_sign(number);
    return true;
}

static int integer_view_compare_magnitude(const integer_view *a,
                                          const integer_view *b)
{
    if (a->len != b->len)
        return a->len < b->len ? -1 : 1;
    for (size_t i = a->len; i > 0; i--) {
        if (a->limbs[i - 1] != b->limbs[i - 1])
            return a->limbs[i - 1] < b->limbs[i - 1] ? -1 : 1;
    }
    return 0;
}

// Generate successive little-endian limbs of (magnitude * factor) << shift.
// The factor is at most a double's significand (53 bits). Streaming products
// avoids allocating a temporary bignum even for arbitrarily large rationals.
typedef struct {
    const integer_view *value;
    uint32_t low, high;
    uint64_t carry;
    size_t index, zero_limbs, count;
    unsigned shift;
    uint32_t previous;
} scaled_limbs;

static void scaled_limbs_init(scaled_limbs *s, const integer_view *value,
                              uint64_t factor, unsigned shift)
{
    *s = (scaled_limbs){.value = value, .low = (uint32_t)factor,
                        .high = (uint32_t)(factor >> LIMB_BITS),
                        .zero_limbs = shift / LIMB_BITS,
                        .shift = shift % LIMB_BITS};
    s->count = s->zero_limbs + value->len + 3;
}

static uint32_t scaled_limbs_next(scaled_limbs *s)
{
    size_t index = s->index++;
    if (index < s->zero_limbs)
        return 0;
    index -= s->zero_limbs;
    uint64_t digit = index < s->value->len ? s->value->limbs[index] : 0;
    uint64_t product = digit * s->low + (uint32_t)s->carry;
    s->carry = (product >> LIMB_BITS) + digit * s->high +
               (s->carry >> LIMB_BITS);
    uint32_t word = (uint32_t)product;
    if (s->shift) {
        uint32_t shifted = (word << s->shift) |
                           (s->previous >> (LIMB_BITS - s->shift));
        s->previous = word;
        return shifted;
    }
    return word;
}

// Stream a product of two arbitrary magnitudes without allocating it. The
// accumulator is three limbs wide, so carries remain exact even when a
// product column contains many limb pairs.
typedef struct {
    const integer_view *a, *b;
    size_t index;
    uint64_t carry_low, carry_high;
} product_limbs;

static uint32_t product_limbs_next(product_limbs *s)
{
    size_t k = s->index++;
    uint64_t low = s->carry_low, high = s->carry_high;
    size_t first = k >= s->b->len ? k - s->b->len + 1 : 0;
    size_t end = k < s->a->len ? k + 1 : s->a->len;
    for (size_t i = first; i < end; i++) {
        uint64_t product = (uint64_t)s->a->limbs[i] * s->b->limbs[k - i];
        uint64_t before = low;
        low += product;
        high += low < before;
    }
    s->carry_low = (low >> LIMB_BITS) | (high << LIMB_BITS);
    s->carry_high = high >> LIMB_BITS;
    return (uint32_t)low;
}

// Compare a rational against an integer without boxing the cross product.
static bool compare_rational_integer(unsigned rational, unsigned integer,
                                     int *order)
{
    integer_view numerator, denominator, other;
    if (!integer_view_init(&numerator, CELL_CAR(rational)) ||
        !integer_view_init(&denominator, CELL_CDR(rational)) ||
        !integer_view_init(&other, integer) || !denominator.sign) {
        show_error("comparison: invalid exact number");
        return false;
    }
    int rational_sign = numerator.sign * denominator.sign;
    if (rational_sign != other.sign || !rational_sign) {
        *order = (rational_sign > other.sign) - (rational_sign < other.sign);
        return true;
    }
    size_t product_max = denominator.len + other.len;
    if (numerator.len < product_max - 1 || numerator.len > product_max) {
        int cmp = numerator.len < product_max - 1 ? -1 : 1;
        *order = rational_sign < 0 ? -cmp : cmp;
        return true;
    }
    product_limbs product = {.a = &denominator, .b = &other};
    size_t count = product_max + 1;
    if (numerator.len > count)
        count = numerator.len;
    int cmp = 0;
    for (size_t i = 0; i < count; i++) {
        uint32_t left = i < numerator.len ? numerator.limbs[i] : 0;
        uint32_t right = product_limbs_next(&product);
        if (left != right)
            cmp = left < right ? -1 : 1;
    }
    *order = rational_sign < 0 ? -cmp : cmp;
    return true;
}

// Compare an exact real against a finite double without rounding the exact
// operand. frexp decomposes the double into an integer significand and a
// power of two, leaving only shifted integer products to compare.
static bool compare_exact_double(unsigned exact, double inexact, int *order)
{
    unsigned numerator = IS_RATIONAL(exact) ? CELL_CAR(exact) : exact;
    unsigned denominator = IS_RATIONAL(exact) ? CELL_CDR(exact) : MAKE_FIXNUM(1);
    integer_view n, d;
    if (!integer_view_init(&n, numerator) || !integer_view_init(&d, denominator) ||
        d.sign == 0) {
        show_error("comparison: invalid exact number");
        return false;
    }
    int exact_sign = n.sign * d.sign;
    int double_sign = (inexact > 0) - (inexact < 0);
    if (exact_sign != double_sign || exact_sign == 0) {
        *order = (exact_sign > double_sign) - (exact_sign < double_sign);
        return true;
    }
    int exponent;
    double fraction = frexp(fabs(inexact), &exponent);
    uint64_t significand = (uint64_t)ldexp(fraction, DBL_MANT_DIG);
    exponent -= DBL_MANT_DIG;
    scaled_limbs left, right;
    scaled_limbs_init(&left, &n, 1, exponent < 0 ? (unsigned)-exponent : 0);
    scaled_limbs_init(&right, &d, significand, exponent > 0 ? (unsigned)exponent : 0);
    size_t count = left.count > right.count ? left.count : right.count;
    int cmp = 0;
    for (size_t i = 0; i < count; i++) {
        uint32_t a = scaled_limbs_next(&left), b = scaled_limbs_next(&right);
        if (a != b)
            cmp = a < b ? -1 : 1;
    }
    *order = exact_sign < 0 ? -cmp : cmp;
    return true;
}

static bool compare_exact_reals(unsigned a, unsigned b, int *cmp_out)
{
    // Only rationals need cross-multiplying; integers compare directly
    // without allocating any products.
    if (IS_EXACT_INT(a) && IS_EXACT_INT(b)) {
        if (compare_exact_integers(a, b, cmp_out))
            return true;
        show_error("comparison: invalid exact integer");
        return false;
    }

    bool a_rational = IS_RATIONAL(a), b_rational = IS_RATIONAL(b);
    if (a_rational != b_rational) {
        if (!compare_rational_integer(a_rational ? a : b,
                                      a_rational ? b : a, cmp_out))
            return false;
        if (!a_rational)
            *cmp_out = -*cmp_out;
        return true;
    }
    integer_view an, ad, bn, bd;
    if (!integer_view_init(&an, CELL_CAR(a)) ||
        !integer_view_init(&ad, CELL_CDR(a)) ||
        !integer_view_init(&bn, CELL_CAR(b)) ||
        !integer_view_init(&bd, CELL_CDR(b)) || !ad.sign || !bd.sign) {
        show_error("comparison: invalid exact number");
        return false;
    }
    int a_sign = an.sign * ad.sign, b_sign = bn.sign * bd.sign;
    if (a_sign != b_sign || !a_sign) {
        *cmp_out = (a_sign > b_sign) - (a_sign < b_sign);
        return true;
    }

    // Equal denominator magnitudes cancel even for noncanonical signs.
    // Avoid streaming quadratic-size products for large common denominators.
    if (integer_view_compare_magnitude(&ad, &bd) == 0) {
        int cmp = integer_view_compare_magnitude(&an, &bn);
        *cmp_out = a_sign < 0 ? -cmp : cmp;
        return true;
    }

    size_t left_len = an.len + bd.len, right_len = bn.len + ad.len;
    if (left_len < right_len - 1 || right_len < left_len - 1) {
        int cmp = left_len < right_len ? -1 : 1;
        *cmp_out = a_sign < 0 ? -cmp : cmp;
        return true;
    }
    product_limbs left = {.a = &an, .b = &bd};
    product_limbs right = {.a = &bn, .b = &ad};
    size_t count = left_len > right_len ? left_len : right_len;
    int cmp = 0;
    for (size_t i = 0; i < count; i++) {
        uint32_t x = product_limbs_next(&left);
        uint32_t y = product_limbs_next(&right);
        if (x != y)
            cmp = x < y ? -1 : 1;
    }
    *cmp_out = a_sign < 0 ? -cmp : cmp;
    return true;
}

static unsigned complex_numeq(unsigned a, unsigned b)
{
    GC_GUARD;
    gc_protect(&a);
    gc_protect(&b);

    unsigned ar = IS_COMPLEX(a) ? CELL_CAR(a) : a;
    unsigned ai = IS_COMPLEX(a) ? CELL_CDR(a) : MAKE_FIXNUM(0);
    gc_protect(&ar);
    gc_protect(&ai);
    unsigned br = IS_COMPLEX(b) ? CELL_CAR(b) : b;
    unsigned bi = IS_COMPLEX(b) ? CELL_CDR(b) : MAKE_FIXNUM(0);
    gc_protect(&br);
    gc_protect(&bi);

    // numeric_compare roots its own argument array.
    unsigned real_args[2] = {ar, br};
    unsigned real_eq = numeric_compare(2, real_args, CMP_EQ);
    if (real_eq == TOK_ERROR || real_eq == ctx.atom_false)
        return real_eq;

    unsigned imag_args[2] = {ai, bi};
    return numeric_compare(2, imag_args, CMP_EQ);
}

static bool compare_number_pair(unsigned prev, unsigned curr, cmp_op op,
                                const char *name, bool *ok_out)
{
    if (IS_COMPLEX(prev) || IS_COMPLEX(curr)) {
        if (op != CMP_EQ) {
            show_error("%s: expected real numbers", name);
            return false;
        }
        unsigned eq = complex_numeq(prev, curr);
        if (eq == TOK_ERROR)
            return false;
        *ok_out = eq == ctx.atom_true;
        return true;
    }

    bool prev_exact = is_exact_real_number(prev);
    bool curr_exact = is_exact_real_number(curr);

    if (prev_exact && curr_exact) {
        int cmp;
        if (!compare_exact_reals(prev, curr, &cmp))
            return false;
        *ok_out = APPLY_CMP_OP(op, cmp, 0);
        return true;
    }

    // Mixed exact/inexact: compare mathematically without boxing either side.
    // Converting the exact side to double instead
    // would collapse values that differ beyond 53 bits of precision
    // (e.g. (= (+ (expt 2 53) 1) (exact->inexact (expt 2 53)))).
    if (prev_exact != curr_exact) {
        double d = to_double(prev_exact ? curr : prev);
        if (isnan(d)) {
            *ok_out = false; // every comparison with nan is false
            return true;
        }
        if (isinf(d)) {
            // An infinity is beyond every exact (finite) value
            int cmp = prev_exact ? (d > 0 ? -1 : 1) : (d > 0 ? 1 : -1);
            *ok_out = APPLY_CMP_OP(op, cmp, 0);
            return true;
        }
        // An integer of at most 53 bits converts to double exactly, so the
        // double comparison is already the mathematical one.
        int64_t small;
        if (exact_int64_value(prev_exact ? prev : curr, &small) &&
            small >= -(INT64_C(1) << DBL_MANT_DIG) &&
            small <= (INT64_C(1) << DBL_MANT_DIG)) {
            double e = (double)small;
            *ok_out = prev_exact ? APPLY_CMP_OP(op, e, d)
                                 : APPLY_CMP_OP(op, d, e);
            return true;
        }
        int cmp;
        if (!compare_exact_double(prev_exact ? prev : curr, d, &cmp))
            return false;
        if (!prev_exact)
            cmp = -cmp;
        *ok_out = APPLY_CMP_OP(op, cmp, 0);
        return true;
    }

    double f = to_double(prev);
    double v = to_double(curr);
    *ok_out = APPLY_CMP_OP(op, f, v);
    return true;
}

unsigned numeric_compare(unsigned argc, unsigned *argv, cmp_op op)
{
    if (argc == 0)
        return ctx.atom_true;

    static const char *cmp_names[] = {"=", "<", ">", "<=", ">="};
    const char *name = (op <= CMP_GE) ? cmp_names[op] : "comparison";
    if (!check_numeric_argv(argc, argv, name))
        return TOK_ERROR;

    unsigned i = 1;
    unsigned first = argv[0];
    int64_t prev_int;
    if (exact_int64_value(first, &prev_int)) {
        for (; i < argc; i++) {
            unsigned c = argv[i];
            int64_t curr;
            if (!exact_int64_value(c, &curr))
                break;
            if (!APPLY_CMP_OP(op, prev_int, curr))
                return ctx.atom_false;
            prev_int = curr;
        }
    }
    if (i == argc)
        return ctx.atom_true;

    // Real comparisons do not allocate. Complex equality can allocate, so
    // root the entire argument vector when a complex pair occurs.
    bool may_allocate = false;
    for (unsigned j = i; j < argc; j++) {
        if (IS_COMPLEX(argv[j - 1]) || IS_COMPLEX(argv[j])) {
            may_allocate = true;
            break;
        }
    }
    GC_GUARD;
    if (may_allocate) {
        for (unsigned j = 0; j < argc; j++)
            gc_protect(&argv[j]);
    }
    // Read operands from argv on each iteration so a collection cannot
    // leave an unrooted local pointing into the old semispace.
    for (; i < argc; i++) {
        bool ok;
        if (!compare_number_pair(argv[i - 1], argv[i], op, name, &ok))
            return TOK_ERROR;
        if (!ok)
            return ctx.atom_false;
    }
    return ctx.atom_true;
}

// As in MIT, comparing characters compares what char->integer gives.
static bool compared_char(unsigned value, int *out)
{
    if (IS_CHAR(value))
        return expect_char_value(value, out, "char->integer");
    error_wrong_type(value, 1, "char->integer");
    return false;
}

unsigned char_compare(unsigned argc, unsigned *argv, cmp_op op,
                      bool case_insensitive)
{
    if (argc < 2) {
        show_error("char comparison: expected at least 2 arguments, got %u",
                   argc);
        return TOK_ERROR;
    }
    int prev;
    if (!compared_char(argv[0], &prev))
        return TOK_ERROR;
    if (case_insensitive)
        prev = (int)unicode_simple_foldcase((uint32_t)prev);

    for (unsigned i = 1; i < argc; i++) {
        int curr;
        if (!compared_char(argv[i], &curr))
            return TOK_ERROR;
        if (case_insensitive)
            curr = (int)unicode_simple_foldcase((uint32_t)curr);
        if (!APPLY_CMP_OP(op, prev, curr))
            return ctx.atom_false;
        prev = curr;
    }
    return ctx.atom_true;
}

static unsigned char fold_ascii_byte(unsigned char byte)
{
    return byte >= 'A' && byte <= 'Z' ? byte + ('a' - 'A') : byte;
}

static int compare_folded_bytes(const char *a, bool fold_a, const char *b,
                                bool fold_b)
{
    if (!fold_a && !fold_b)
        return strcmp(a, b);
    for (;; a++, b++) {
        unsigned char left = fold_a ? fold_ascii_byte(*a) : (unsigned char)*a;
        unsigned char right = fold_b ? fold_ascii_byte(*b) : (unsigned char)*b;
        if (left != right || !left)
            return (int)left - (int)right;
    }
}

static const char *comparison_operand(unsigned *cell, bool insensitive,
                                      bool *fold_ascii)
{
    const char *s = require_string_ptr(
        *cell, insensitive ? "string-foldcase" : "string comparison");
    *fold_ascii = false;
    if (!s || !insensitive)
        return s;
    if (scheme_utf8_is_ascii(s)) {
        *fold_ascii = true;
        return s;
    }
    *cell = string_foldcase_non_ascii(s);
    return *cell == TOK_ERROR ? NULL : GET_STRING_PTR(*cell);
}

unsigned string_compare(unsigned argc, unsigned *argv, cmp_op op,
                        bool case_insensitive)
{
    if (argc < 2) {
        show_error("string comparison: expected at least 2 arguments, got %u",
                   argc);
        return TOK_ERROR;
    }
    GC_GUARD;
    unsigned prev_cell = argv[0];
    if (case_insensitive)
        gc_protect(&prev_cell);
    bool fold_prev;
    const char *prev = comparison_operand(&prev_cell, case_insensitive,
                                          &fold_prev);
    if (!prev)
        return TOK_ERROR;

    for (unsigned i = 1; i < argc; i++) {
        // The previous operand has already been validated and folded.
        if (argv[i] == argv[i - 1]) {
            if (!APPLY_CMP_OP(op, 0, 0))
                return ctx.atom_false;
            continue;
        }
        unsigned curr_cell = argv[i];
        bool fold_curr;
        const char *curr = comparison_operand(&curr_cell, case_insensitive,
                                              &fold_curr);
        if (!curr)
            return TOK_ERROR;
        int cmp = compare_folded_bytes(prev, fold_prev, curr, fold_curr);
        if (!APPLY_CMP_OP(op, cmp, 0))
            return ctx.atom_false;
        prev_cell = curr_cell;
        prev = curr;
        fold_prev = fold_curr;
    }
    return ctx.atom_true;
}

// (%max-min first rest max?): max (or min) of first and the list rest, with
// the semantics stdlib.scm's %min/max documents. NaN is missing data, the
// last of equal operands wins for max and the first for min (signed zeros),
// and an inexact argument makes the result inexact once at the end. Returns
// #f when an argument is not an exact or inexact real, so the Scheme
// definition can report it as it always has.
static bool is_plain_real(unsigned x)
{
    return IS_EXACT_INT(x) || IS_RATIONAL(x) || IS_INEXACT(x);
}

static bool is_nan_real(unsigned x)
{
    return IS_INEXACT(x) && isnan(to_double(x));
}

unsigned prim_max_min(unsigned argc, unsigned *argv)
{
    (void)argc;
    bool is_max = argv[2] != CELL_ATOM_FALSE;
    const char *name = is_max ? "max" : "min";
    unsigned best = argv[0];
    if (!is_plain_real(best))
        return CELL_ATOM_FALSE;
    for (unsigned p = argv[1]; p; p = cdr(p)) {
        if (!IS_PAIR(p) || !is_plain_real(car(p)))
            return CELL_ATOM_FALSE;
    }
    // Real comparisons never allocate, so best stays valid until the end.
    bool any_inexact = IS_INEXACT(best);
    bool best_nan = is_nan_real(best);
    for (unsigned p = argv[1]; p; p = cdr(p)) {
        unsigned next = car(p);
        if (IS_INEXACT(next)) {
            any_inexact = true;
            if (isnan(to_double(next)))
                continue;
        }
        if (best_nan) {
            best = next;
            best_nan = false;
            continue;
        }
        bool greater;
        int64_t a, b;
        if (exact_int64_value(best, &a) && exact_int64_value(next, &b))
            greater = a > b;
        else if (!compare_number_pair(best, next, CMP_GT, name, &greater))
            return TOK_ERROR;
        if (is_max ? !greater : greater)
            best = next;
    }
    if (any_inexact && !IS_INEXACT(best))
        return store_inexact(to_double(best));
    return best;
}
