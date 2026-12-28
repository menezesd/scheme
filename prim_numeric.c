/**
 * @file prim_numeric.c
 * @brief Numeric arithmetic operations (+, -, *, /, mod, quotient, remainder,
 * abs)
 *
 * Implements the full numeric tower for arithmetic:
 * - Fast path: Pure int64_t arithmetic with overflow detection
 * - Bignum: Arbitrary precision for integer overflow
 * - Rational: Exact fractions when division doesn't produce integers
 * - Inexact: IEEE 754 doubles for transcendental operations
 * - Complex: Real + imaginary parts (can be any of the above)
 *
 * ## Exactness Propagation
 * Results are exact if all operands are exact, except for operations that
 * inherently produce inexact results (sqrt of non-perfect-square, etc.).
 *
 * ## Overflow Handling
 * Uses __builtin_*_overflow intrinsics for fast overflow detection,
 * promoting to bignum when int64_t overflows.
 */

#include "prim_internal.h"

#define RETURN_IF_ERROR(value)                                                 \
    do {                                                                       \
        if ((value) == TOK_ERROR)                                              \
            return TOK_ERROR;                                                  \
    } while (0)

static bool all_complex_args_exact(unsigned argc, unsigned *argv)
{
    for (unsigned i = 0; i < argc; i++) {
        if (!is_complex_exact(argv[i]))
            return false;
    }
    return true;
}

static bool finite_number(unsigned x)
{
    if (IS_COMPLEX(x))
        return finite_number(CELL_CAR(x)) && finite_number(CELL_CDR(x));
    return is_exact(x) || isfinite(to_double(x));
}

static unsigned exact_zero_times_complex(unsigned x)
{
    GC_GUARD;
    gc_protect(&x);
    unsigned real = CELL_CAR(x);
    unsigned real_result = finite_number(real) ? store(0)
                                               : store_inexact(0.0 * to_double(real));
    gc_protect(&real_result);
    unsigned imag = CELL_CDR(x);
    unsigned imag_result = finite_number(imag) ? store(0)
                                               : store_inexact(0.0 * to_double(imag));
    return store_complex(real_result, imag_result);
}

// Report whichever of an integer division's operands is not an exact
// integer, as MIT does: by the integer operation it reduces to.
static void report_integer_operands(unsigned xa, unsigned xb,
                                    const char *name)
{
    const char *op = name;
    if (strcmp(name, "quotient") == 0)
        op = "integer-quotient";
    else if (strcmp(name, "remainder") == 0 || strcmp(name, "modulo") == 0)
        op = "integer-remainder";
    bool first_bad = !(IS_EXACT_INT(xa) && is_numeric(xa));
    unsigned bad = first_bad ? xa : xb;
    if (is_numeric(bad) && !IS_COMPLEX(bad))
        error_not_integer(bad, name);
    else
        error_wrong_type(bad, first_bad ? 1 : 2, op);
}

static bool require_exact_integer_pair(unsigned xa, unsigned xb,
                                       const char *name)
{
    if (IS_EXACT_INT(xa) && IS_EXACT_INT(xb) && is_numeric(xa) &&
        is_numeric(xb))
        return true;

    report_integer_operands(xa, xb, name);
    return false;
}

static bool bignum_division_operands(unsigned xa, unsigned xb, bignum **a_out,
                                     bignum **b_out, const char *name)
{
    bignum *a = to_bignum(xa);
    bignum *b = to_bignum(xb);
    if (!a || !b) {
        bn_free(a);
        bn_free(b);
        show_error("%s: out of memory", name);
        return false;
    }
    if (bn_is_zero(b)) {
        bn_free(a);
        bn_free(b);
        error_division_by_zero(name);
        return false;
    }

    *a_out = a;
    *b_out = b;
    return true;
}

static unsigned divrem_values(unsigned q, unsigned r)
{
    unsigned values[2] = {q, r};
    return values_from_argv(2, values);
}

static unsigned bignum_truncate_divrem_values(unsigned xa, unsigned xb,
                                              const char *name)
{
    GC_GUARD;
    bignum *a, *b;
    if (!bignum_division_operands(xa, xb, &a, &b, name))
        return TOK_ERROR;

    bignum *r = NULL;
    bignum *q = bn_div(a, b, &r);
    bn_free(a);
    bn_free(b);
    if (!q || !r) {
        bn_free(q);
        bn_free(r);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    unsigned qv = store_integer(q);
    gc_protect(&qv);
    unsigned rv = store_integer(r);
    gc_protect(&rv);
    return divrem_values(qv, rv);
}

static unsigned bignum_floor_divrem_values(unsigned xa, unsigned xb,
                                           const char *name)
{
    GC_GUARD;
    bignum *a, *b;
    if (!bignum_division_operands(xa, xb, &a, &b, name))
        return TOK_ERROR;

    bignum *r = NULL;
    bignum *q = bn_div(a, b, &r);
    if (!q || !r) {
        bn_free(a);
        bn_free(b);
        bn_free(q);
        bn_free(r);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    if (!bn_is_zero(r) && bn_sign(a) != bn_sign(b)) {
        bignum *one = bn_from_int(1);
        bignum *adjusted_q = one ? bn_sub(q, one) : NULL;
        bignum *adjusted_r = adjusted_q ? bn_add(r, b) : NULL;
        bn_free(one);
        if (!adjusted_q || !adjusted_r) {
            bn_free(a);
            bn_free(b);
            bn_free(q);
            bn_free(r);
            bn_free(adjusted_q);
            bn_free(adjusted_r);
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        bn_free(q);
        bn_free(r);
        q = adjusted_q;
        r = adjusted_r;
    }

    bn_free(a);
    bn_free(b);
    unsigned qv = store_integer(q);
    gc_protect(&qv);
    unsigned rv = store_integer(r);
    gc_protect(&rv);
    return divrem_values(qv, rv);
}

// An exact integer argument as a read-only bignum. A bignum argument is
// borrowed rather than copied; any other integer is converted into *owned,
// which the caller frees.
static const bignum *integer_operand(unsigned x, bignum **owned)
{
    *owned = NULL;
    if (IS_BIGNUM(x))
        return get_bignum(x);
    *owned = to_bignum(x);
    return *owned;
}

// result += argv[start], argv[start + 1], ... in place (-= when subtracting)
static bool bignum_accumulate_args(bignum *result, unsigned argc,
                                   unsigned *argv, unsigned start,
                                   bool subtract, const char *name)
{
    for (unsigned i = start; i < argc; i++) {
        bignum *owned;
        const bignum *operand = integer_operand(argv[i], &owned);
        bool ok = operand && (subtract ? bn_sub_ip_checked(result, operand)
                                       : bn_add_ip_checked(result, operand));
        bn_free(owned);
        if (!ok) {
            show_error("%s: out of memory", name);
            return false;
        }
    }
    return true;
}

// The product of argc >= 1 exact integer arguments
static bignum *bignum_multiply_args(unsigned argc, unsigned *argv,
                                    const char *name)
{
    bignum *result = to_bignum(argv[0]);
    for (unsigned i = 1; result && i < argc; i++) {
        bignum *owned;
        const bignum *operand = integer_operand(argv[i], &owned);
        bignum *product = operand ? bn_mul(result, operand) : NULL;
        bn_free(owned);
        bn_free(result);
        result = product;
    }
    if (!result)
        show_error("%s: out of memory", name);
    return result;
}

typedef struct {
    double mantissa;
    int exponent;
} scaled_double;

// Form a*b + c*d with a separate power of two, so neither product has to
// fit in a double before the final complex quotient is calculated.
static scaled_double scaled_product_sum(double a, double b, double c, double d)
{
    int ae, be, ce, de;
    double am = frexp(a, &ae), bm = frexp(b, &be);
    double cm = frexp(c, &ce), dm = frexp(d, &de);
    bool first = a != 0.0 && b != 0.0;
    bool second = c != 0.0 && d != 0.0;
    if (!first && !second)
        return (scaled_double){a * b + c * d, 0};
    int e1 = ae + be, e2 = ce + de;
    int exponent = !first ? e2 : !second ? e1 : (e1 > e2 ? e1 : e2);
    double p = am * bm, q = cm * dm;
    double sum = (first ? scalbn(p, e1 - exponent) : a * b) +
                 (second ? scalbn(q, e2 - exponent) : c * d);
    // Retain the rounding residuals of both products. Without them, two
    // nearly equal products can round to the same value and cancel to zero.
    if (first)
        sum += scalbn(fma(am, bm, -p), e1 - exponent);
    if (second)
        sum += scalbn(fma(cm, dm, -q), e2 - exponent);
    int adjustment;
    double mantissa = frexp(sum, &adjustment);
    return (scaled_double){mantissa, exponent + adjustment};
}

static double scaled_quotient(scaled_double numerator, scaled_double denominator)
{
    return scalbn(numerator.mantissa / denominator.mantissa,
                  numerator.exponent - denominator.exponent);
}

static unsigned inexact_complex_div_value(unsigned argc, unsigned *argv)
{
    double real, imag;
    unsigned start;
    if (argc == 1) {
        real = 1.0;
        imag = 0.0;
        start = 0;
    } else {
        get_complex_parts(argv[0], &real, &imag);
        start = 1;
    }

    for (unsigned i = start; i < argc; i++) {
        double r, im;
        get_complex_parts(argv[i], &r, &im);
        // A real divisor has an exact zero imaginary component. Dividing
        // separately avoids artificial infinity*zero NaNs and preserves
        // the sign of an inexact zero divisor.
        if (!IS_COMPLEX(argv[i])) {
            real /= r;
            imag /= r;
            continue;
        }
        // fmax ignores a single NaN, so check components before either
        // zero-scale or infinite-scale shortcuts can hide one.
        if (isnan(real) || isnan(imag) || isnan(r) || isnan(im)) {
            real = nan("");
            imag = nan("");
            continue;
        }
        if (isinf(r) && isinf(im)) {
            real = nan("");
            imag = nan("");
            continue;
        }
        if (r == 0.0 && im == 0.0) {
            // IEEE semantics for inexact division by zero (R7RS 6.2.4)
            real = real / 0.0;
            imag = imag / 0.0;
            continue;
        }

        double numerator_scale = fmax(fabs(real), fabs(imag));
        if (numerator_scale == 0.0) {
            real = 0.0;
            imag = 0.0;
            continue;
        }
        double divisor_scale = fmax(fabs(r), fabs(im));
        if (isfinite(numerator_scale) && isinf(divisor_scale)) {
            real = 0.0;
            imag = 0.0;
            continue;
        }
        if (!isfinite(numerator_scale) || !isfinite(divisor_scale)) {
            // Preserve IEEE-754 propagation for NaN and infinite numerators.
            double divisor_norm = r * r + im * im;
            double new_real = (real * r + imag * im) / divisor_norm;
            double new_imag = (imag * r - real * im) / divisor_norm;
            real = new_real;
            imag = new_imag;
            continue;
        }
        scaled_double denominator = scaled_product_sum(r, r, im, im);
        scaled_double real_numerator = scaled_product_sum(real, r, imag, im);
        scaled_double imag_numerator = scaled_product_sum(imag, r, -real, im);
        real = scaled_quotient(real_numerator, denominator);
        imag = scaled_quotient(imag_numerator, denominator);
    }
    return make_complex_inexact(real, imag);
}

// ============================================================================
// Exact fractions
// ============================================================================

typedef enum {
    FRACTION_ADD,
    FRACTION_SUB,
    FRACTION_MUL,
    FRACTION_DIV,
} fraction_op;

// In lowest terms, with denom > 0.
typedef struct {
    bignum *num, *denom;
} fraction;

static void fraction_free(fraction *f)
{
    bn_free(f->num);
    bn_free(f->denom);
}

// The fraction x, a well-formed exact real number. False for lack of memory,
// here and below; f can be freed even so.
static bool fraction_load(fraction *f, unsigned x)
{
    unsigned num, denom;
    get_rational_cells(x, &num, &denom);
    f->num = to_bignum(num);
    f->denom = to_bignum(denom);
    return f->num && f->denom;
}

// Replace *slot by value.
static bool replace(bignum **slot, bignum *value)
{
    bn_free(*slot);
    *slot = value;
    return value != NULL;
}

// Divide *x by divisor, which goes into it.
static bool divide_out(bignum **x, const bignum *divisor)
{
    return bn_is_one(divisor) || replace(x, bn_div(*x, divisor, NULL));
}

// Divide *x and *y by their greatest common divisor.
static bool cancel(bignum **x, bignum **y)
{
    if (bn_is_one(*x) || bn_is_one(*y))
        return true;
    bignum *divisor = bn_gcd(*x, *y);
    bool ok = divisor && divide_out(x, divisor) && divide_out(y, divisor);
    bn_free(divisor);
    return ok;
}

// Add x to sum, or subtract it, changing x too. What can cancel is in the
// greatest common divisor of the denominators, which is quick to find if one
// of them is small, and there is mostly little of it (Knuth, 4.5.1).
static bool fraction_add(fraction *sum, fraction *x, bool subtract)
{
    bignum *common = bn_gcd(sum->denom, x->denom);
    bool ok = common && divide_out(&x->denom, common) &&
              replace(&sum->num, bn_mul(sum->num, x->denom)) &&
              divide_out(&sum->denom, common) &&
              replace(&x->num, bn_mul(x->num, sum->denom)) &&
              (subtract ? bn_sub_ip_checked(sum->num, x->num)
                        : bn_add_ip_checked(sum->num, x->num)) &&
              (bn_is_one(common) || cancel(&sum->num, &common)) &&
              replace(&sum->denom, bn_mul(sum->denom, x->denom)) &&
              (bn_is_one(common) ||
               replace(&sum->denom, bn_mul(sum->denom, common)));
    bn_free(common);
    return ok;
}

// Multiply product by x, changing x too.
static bool fraction_multiply(fraction *product, fraction *x)
{
    return cancel(&product->num, &x->denom) &&
           cancel(&x->num, &product->denom) &&
           replace(&product->num, bn_mul(product->num, x->num)) &&
           replace(&product->denom, bn_mul(product->denom, x->denom));
}

// Turn x, not zero, upside down.
static void fraction_invert(fraction *x)
{
    bignum *num = x->num;
    x->num = x->denom;
    x->denom = num;
    if (bn_sign(num) < 0) {
        bn_neg_ip(x->num);
        bn_neg_ip(x->denom);
    }
}

// Only pay for cross-cancellation if the unreduced products overflow.
// A common factor of 2^63 is outside the signed division range.
static bool cancel_words(int64_t *a, int64_t *b)
{
    uint64_t g = limb_gcd(safe_abs(*a), safe_abs(*b));
    if (g > INT64_MAX)
        return false;
    if (g > 1) {
        *a /= (int64_t)g;
        *b /= (int64_t)g;
    }
    return true;
}

// The same operation on fractions of machine words. False if a word does not
// hold everything, or the answer is an error.
static bool fold_small_fractions(unsigned argc, unsigned *argv, fraction_op op,
                                 int64_t *num, int64_t *denom)
{
    for (unsigned i = 0; i < argc; i++) {
        unsigned n_cell, d_cell;
        int64_t n, d;
        get_rational_cells(argv[i], &n_cell, &d_cell);
        if (!exact_int64_value(n_cell, &n) || !exact_int64_value(d_cell, &d))
            return false;
        if (op == FRACTION_ADD || op == FRACTION_SUB) {
            int64_t left, right;
            if (__builtin_mul_overflow(*num, d, &left) ||
                __builtin_mul_overflow(n, *denom, &right) ||
                (op == FRACTION_ADD
                     ? __builtin_add_overflow(left, right, num)
                     : __builtin_sub_overflow(left, right, num)))
                return false;
        } else {
            if (op == FRACTION_DIV) {
                int64_t swapped = n;
                n = d;
                d = swapped;
            }
            if (!d)
                return false;
            int64_t top, bottom;
            if (__builtin_mul_overflow(*num, n, &top) ||
                __builtin_mul_overflow(*denom, d, &bottom)) {
                if (!cancel_words(num, &d) || !cancel_words(&n, denom) ||
                    __builtin_mul_overflow(*num, n, &top) ||
                    __builtin_mul_overflow(*denom, d, &bottom))
                    return false;
            }
            *num = top;
            *denom = bottom;
            continue;
        }
        if (__builtin_mul_overflow(*denom, d, denom))
            return false;
    }
    return true;
}

// argv[0] op argv[1] op ..., or 0 op or 1 op the only one. All of them are
// exact reals, checked by the caller.
static unsigned fold_fractions(unsigned argc, unsigned *argv, fraction_op op,
                               const char *name)
{
    bool additive = op == FRACTION_ADD || op == FRACTION_SUB;
    // What the first argument itself is combined with, and how.
    int64_t num = additive ? 0 : 1, denom = 1;
    unsigned first = argc > 1;
    if (fold_small_fractions(first, argv, additive ? FRACTION_ADD
                                                   : FRACTION_MUL,
                             &num, &denom) &&
        fold_small_fractions(argc - first, argv + first, op, &num, &denom))
        return normalize_rational(num, denom);

    fraction result = {NULL, NULL};
    bool ok;
    if (first) {
        ok = fraction_load(&result, argv[0]);
    } else {
        result.num = bn_from_int(additive ? 0 : 1);
        result.denom = bn_from_int(1);
        ok = result.num && result.denom;
    }
    for (unsigned i = first; ok && i < argc; i++) {
        fraction x;
        ok = fraction_load(&x, argv[i]);
        if (ok && op == FRACTION_DIV) {
            if (bn_is_zero(x.num)) {
                fraction_free(&x);
                fraction_free(&result);
                ERROR_RETURN("Division by zero signalled by /.");
            }
            fraction_invert(&x);
        }
        ok = ok && (additive ? fraction_add(&result, &x, op == FRACTION_SUB)
                             : fraction_multiply(&result, &x));
        fraction_free(&x);
    }
    if (!ok) {
        fraction_free(&result);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    return store_fraction(result.num, result.denom);
}

unsigned prim_plus(unsigned argc, unsigned *argv)
{
    GC_GUARD;
    for (unsigned i = 0; i < argc; i++)
        gc_protect(&argv[i]);
    if (argc == 0)
        return store(0);

    // Fast path: try pure integer arithmetic with builtin overflow detection
    int64_t v = 0;
    for (unsigned i = 0; i < argc; i++) {
        unsigned x = argv[i];
        int64_t xi;
        if (!exact_int64_value(x, &xi))
            goto slow_path;
        if (__builtin_add_overflow(v, xi, &v))
            goto slow_path;
    }
    return store(v);

slow_path:;
    if (!check_numeric_argv(argc, argv, "+"))
        return TOK_ERROR;
    if (argc == 1)
        return argv[0];
    numeric_level level = classify_args_argv(argc, argv, NULL);

    switch (level) {
    case NUM_COMPLEX: {
        unsigned real_sum, imag_sum;
        get_complex_cells(argv[0], &real_sum, &imag_sum);
        gc_protect(&real_sum);
        gc_protect(&imag_sum);
        bool has_imaginary = IS_COMPLEX(argv[0]);
        for (unsigned i = 1; i < argc; i++) {
            unsigned r, im;
            get_complex_cells(argv[i], &r, &im);
            gc_protect(&r);
            gc_protect(&im);
            real_sum = binary_add(real_sum, r);
            RETURN_IF_ERROR(real_sum);
            if (IS_COMPLEX(argv[i])) {
                if (has_imaginary) {
                    imag_sum = binary_add(imag_sum, im);
                    RETURN_IF_ERROR(imag_sum);
                } else {
                    imag_sum = im;
                    has_imaginary = true;
                }
            }
            gc_unprotect(2);
        }
        return store_complex(real_sum, imag_sum);
    }
    case NUM_INEXACT: {
        double sum = -0.0; // IEEE additive identity, keeps (+ -0.0) negative
        for (unsigned i = 0; i < argc; i++)
            sum += to_double(argv[i]);
        return store_inexact(sum);
    }
    case NUM_RATIONAL:
        return fold_fractions(argc, argv, FRACTION_ADD, "+");
    case NUM_BIGNUM:
    case NUM_INTEGER: {
        // All-small-integer sums only get here when the fast path overflowed
        bignum *result = to_bignum(argv[0]);
        if (!result) {
            show_error("+: out of memory");
            return TOK_ERROR;
        }
        if (!bignum_accumulate_args(result, argc, argv, 1, false, "+")) {
            bn_free(result);
            return TOK_ERROR;
        }
        return store_integer(result);
    }
    }
    return store(0);
}

unsigned prim_mult(unsigned argc, unsigned *argv)
{
    GC_GUARD;
    for (unsigned i = 0; i < argc; i++)
        gc_protect(&argv[i]);
    if (argc == 0)
        return store(1);

    int64_t v = 1;
    for (unsigned i = 0; i < argc; i++) {
        unsigned x = argv[i];
        int64_t xi;
        if (!exact_int64_value(x, &xi))
            goto slow_path;
        if (__builtin_mul_overflow(v, xi, &v))
            goto slow_path;
    }
    return store(v);

slow_path:;
    if (!check_numeric_argv(argc, argv, "*"))
        return TOK_ERROR;
    if (argc == 1)
        return argv[0];
    bool exact;
    numeric_level level = classify_args_argv(argc, argv, &exact);

    // MIT: an exact zero times any finite number is an exact zero, even with
    // a flonum or an inexact complex (while 0 * inf and 0 * nan stay nan).
    if (!exact && (level == NUM_INEXACT || level == NUM_COMPLEX)) {
        bool has_exact_zero = false;
        for (unsigned i = 0; i < argc; i++) {
            int64_t xi;
            if (exact_int64_value(argv[i], &xi) && xi == 0) {
                has_exact_zero = true;
                break;
            }
        }
        if (has_exact_zero) {
            if (argc > 2) {
                // An earlier product may overflow to infinity before a later
                // exact zero is encountered, even when each input is finite.
                // Fold in order so that zero times that infinity stays NaN.
                // MIT applies each new factor on the left; that distinction
                // also matters for non-finite complex components.
                unsigned product = argv[0];
                gc_protect(&product);
                for (unsigned i = 1; i < argc; i++) {
                    product = binary_mul(argv[i], product);
                    RETURN_IF_ERROR(product);
                }
                return product;
            }
            bool all_finite = true;
            for (unsigned i = 0; i < argc; i++) {
                if (!finite_number(argv[i])) {
                    all_finite = false;
                    break;
                }
            }
            if (all_finite)
                return store(0);
            unsigned other = IS_COMPLEX(argv[0]) ? argv[0] : argv[1];
            if (IS_COMPLEX(other))
                return exact_zero_times_complex(other);
        }
    }

    switch (level) {
    case NUM_COMPLEX: {
        unsigned complex_count = 0, complex_index = 0;
        for (unsigned i = 0; i < argc; i++) {
            if (IS_COMPLEX(argv[i])) {
                complex_count++;
                complex_index = i;
            }
        }
        if (complex_count == 1) {
            if (argc == 2) {
                unsigned scalar_index = 1 - complex_index;
                unsigned component = CELL_CAR(argv[complex_index]);
                unsigned real = binary_mul(component, argv[scalar_index]);
                RETURN_IF_ERROR(real);
                gc_protect(&real);
                component = CELL_CDR(argv[complex_index]);
                unsigned imag = binary_mul(component, argv[scalar_index]);
                RETURN_IF_ERROR(imag);
                return store_complex(real, imag);
            }
            // Fold real factors in order. Each binary complex/real product
            // preserves its components' independent exactness.
            unsigned product = argv[0];
            gc_protect(&product);
            for (unsigned i = 1; i < argc; i++) {
                product = binary_mul(product, argv[i]);
                RETURN_IF_ERROR(product);
            }
            return product;
        }
        if (argc == 2) {
            bool left_imaginary = is_exact(CELL_CAR(argv[0])) &&
                                  is_zero_number(CELL_CAR(argv[0]));
            bool right_imaginary = is_exact(CELL_CAR(argv[1])) &&
                                   is_zero_number(CELL_CAR(argv[1]));
            if (left_imaginary || right_imaginary) {
                // A pure-imaginary factor rotates the other operand. Work
                // on cells so exact components never have to fit in a double.
                unsigned real = binary_mul(CELL_CDR(argv[0]), CELL_CDR(argv[1]));
                RETURN_IF_ERROR(real);
                gc_protect(&real);
                real = prim_minus(1, &real);
                RETURN_IF_ERROR(real);
                unsigned imag = left_imaginary
                    ? binary_mul(CELL_CDR(argv[0]), CELL_CAR(argv[1]))
                    : binary_mul(CELL_CAR(argv[0]), CELL_CDR(argv[1]));
                RETURN_IF_ERROR(imag);
                return store_complex(real, imag);
            }
        } else if (!all_complex_args_exact(argc, argv)) {
            bool has_imaginary_factor = false;
            for (unsigned i = 0; i < argc; i++) {
                if (IS_COMPLEX(argv[i]) && is_exact(CELL_CAR(argv[i])) &&
                    is_zero_number(CELL_CAR(argv[i]))) {
                    has_imaginary_factor = true;
                    break;
                }
            }
            if (has_imaginary_factor) {
                // Keep MIT's new-factor-first order: non-finite imaginary
                // products can have different shapes when operands swap.
                unsigned product = argv[0];
                gc_protect(&product);
                for (unsigned i = 1; i < argc; i++) {
                    product = binary_mul(argv[i], product);
                    RETURN_IF_ERROR(product);
                }
                return product;
            }
        }
        if (all_complex_args_exact(argc, argv)) {
            GC_GUARD;
            unsigned real_prod = store(1);
            gc_protect(&real_prod);
            unsigned imag_prod = store(0);
            gc_protect(&imag_prod);
            for (unsigned i = 0; i < argc; i++) {
                unsigned r, im;
                get_complex_cells(argv[i], &r, &im);
                gc_protect(&r);
                gc_protect(&im);
                unsigned ac = binary_mul(real_prod, r);
                RETURN_IF_ERROR(ac);
                gc_protect(&ac);
                unsigned bd = binary_mul(imag_prod, im);
                RETURN_IF_ERROR(bd);
                gc_protect(&bd);
                unsigned ad = binary_mul(real_prod, im);
                RETURN_IF_ERROR(ad);
                gc_protect(&ad);
                unsigned bc = binary_mul(imag_prod, r);
                RETURN_IF_ERROR(bc);
                gc_protect(&bc);
                unsigned new_real = binary_sub(ac, bd);
                RETURN_IF_ERROR(new_real);
                gc_protect(&new_real);
                unsigned new_imag = binary_add(ad, bc);
                RETURN_IF_ERROR(new_imag);
                gc_unprotect(5);
                real_prod = new_real;
                imag_prod = new_imag;
                gc_unprotect(2);
            }
            return make_complex_exact(real_prod, imag_prod);
        }

        double real, imag;
        get_complex_parts(argv[0], &real, &imag);
        // Track structural exact zeros even after converting the other
        // component to double; a huge exact factor can convert to infinity.
        bool real_product = !IS_COMPLEX(argv[0]);
        bool real_product_exact = real_product && is_exact(argv[0]);
        bool imaginary_product = IS_COMPLEX(argv[0]) &&
            is_exact(CELL_CAR(argv[0])) && is_zero_number(CELL_CAR(argv[0]));
        for (unsigned i = 1; i < argc; i++) {
            double r, im;
            get_complex_parts(argv[i], &r, &im);
            double nr, ni;
            bool next_real = false;
            if (!IS_COMPLEX(argv[i])) {
                bool keep_imaginary = imaginary_product && finite_number(argv[i]);
                nr = keep_imaginary ? 0.0 : real * r;
                ni = imag * r;
                imaginary_product = keep_imaginary;
                real_product_exact = real_product_exact && is_exact(argv[i]);
            } else if (real_product) {
                unsigned component = CELL_CAR(argv[i]);
                imaginary_product = (real_product_exact || isfinite(real)) &&
                                    is_exact(component) && is_zero_number(component);
                nr = imaginary_product ? 0.0 : real * r;
                ni = real * im;
            } else if (imaginary_product) {
                nr = -imag * im;
                ni = imag * r;
                next_real = isfinite(imag) && is_exact(CELL_CAR(argv[i])) &&
                            is_zero_number(CELL_CAR(argv[i]));
                imaginary_product = false;
            } else if (is_exact(CELL_CAR(argv[i])) &&
                       is_zero_number(CELL_CAR(argv[i]))) {
                nr = -imag * im;
                ni = real * im;
            } else {
                // Force each product to round before combining it. Compiler
                // contraction of only one term can otherwise change an
                // infinity cancellation into an infinity instead of NaN.
                volatile double ac = real * r, bd = imag * im;
                volatile double ad = real * im, bc = imag * r;
                nr = ac - bd;
                ni = ad + bc;
            }
            real = nr;
            imag = ni;
            if (IS_COMPLEX(argv[i])) {
                real_product = next_real;
                real_product_exact = false;
            }
        }
        if (imaginary_product) {
            unsigned zero = store(0);
            gc_protect(&zero);
            unsigned imaginary = store_inexact(imag);
            return store_complex(zero, imaginary);
        }
        return make_complex_result(real, imag, exact);
    }
    case NUM_INEXACT: {
        double prod = 1.0;
        for (unsigned i = 0; i < argc; i++)
            prod *= to_double(argv[i]);
        return store_inexact(prod);
    }
    case NUM_RATIONAL:
        return fold_fractions(argc, argv, FRACTION_MUL, "*");
    case NUM_BIGNUM:
    case NUM_INTEGER: {
        bignum *result = bignum_multiply_args(argc, argv, "*");
        if (!result)
            return TOK_ERROR;
        return store_integer(result);
    }
    }
    return store(1);
}

unsigned prim_minus(unsigned argc, unsigned *argv)
{
    GC_GUARD;
    for (unsigned i = 0; i < argc; i++)
        gc_protect(&argv[i]);
    // argc > 0: the primitive table's arity check (at least one argument)
    // runs before this, and the internal callers pass one or two.

    int64_t fast_res;
    if (exact_int64_value(argv[0], &fast_res)) {
        if (argc == 1) {
            if (fast_res == INT64_MIN)
                goto slow_path;
            return store(-fast_res);
        }
        for (unsigned i = 1; i < argc; i++) {
            unsigned x = argv[i];
            int64_t xi;
            if (!exact_int64_value(x, &xi))
                goto slow_path;
            if (__builtin_sub_overflow(fast_res, xi, &fast_res))
                goto slow_path;
        }
        return store(fast_res);
    }

slow_path:;
    if (!check_numeric_argv(argc, argv, "-"))
        return TOK_ERROR;
    numeric_level level = classify_args_argv(argc, argv, NULL);

    switch (level) {
    case NUM_COMPLEX: {
        if (argc == 1) {
            // Negate each component in its own numeric representation.
            // Converting an exact component to double can overflow and also
            // loses the distinction between exact and inexact zero.
            unsigned part = CELL_CAR(argv[0]);
            unsigned real = prim_minus(1, &part);
            RETURN_IF_ERROR(real);
            gc_protect(&real);
            part = CELL_CDR(argv[0]);
            unsigned imag = prim_minus(1, &part);
            RETURN_IF_ERROR(imag);
            return store_complex(real, imag);
        }
        unsigned real_res, imag_res;
        get_complex_cells(argv[0], &real_res, &imag_res);
        gc_protect(&real_res);
        gc_protect(&imag_res);
        bool has_imaginary = IS_COMPLEX(argv[0]);
        for (unsigned i = 1; i < argc; i++) {
            unsigned r, im;
            get_complex_cells(argv[i], &r, &im);
            gc_protect(&r);
            gc_protect(&im);
            real_res = binary_sub(real_res, r);
            RETURN_IF_ERROR(real_res);
            if (IS_COMPLEX(argv[i])) {
                if (has_imaginary) {
                    imag_res = binary_sub(imag_res, im);
                } else {
                    imag_res = prim_minus(1, &im);
                    has_imaginary = true;
                }
                RETURN_IF_ERROR(imag_res);
            }
            gc_unprotect(2);
        }
        return store_complex(real_res, imag_res);
    }
    case NUM_INEXACT: {
        double res = to_double(argv[0]);
        if (argc == 1)
            return store_inexact(-res);
        for (unsigned i = 1; i < argc; i++)
            res -= to_double(argv[i]);
        return store_inexact(res);
    }
    case NUM_RATIONAL:
        return fold_fractions(argc, argv, FRACTION_SUB, "-");
    case NUM_BIGNUM:
    case NUM_INTEGER: {
        // All-small-integer differences only get here when the fast path
        // overflowed (including negating INT64_MIN)
        bignum *result = to_bignum(argv[0]);
        if (!result) {
            show_error("-: out of memory");
            return TOK_ERROR;
        }
        if (argc == 1) {
            bn_neg_ip(result);
            return store_integer(result);
        }
        if (!bignum_accumulate_args(result, argc, argv, 1, true, "-")) {
            bn_free(result);
            return TOK_ERROR;
        }
        return store_integer(result);
    }
    }
    return store(0);
}

unsigned prim_div(unsigned argc, unsigned *argv)
{
    GC_GUARD;
    for (unsigned i = 0; i < argc; i++)
        gc_protect(&argv[i]);
    // argc > 0: the primitive table's arity check (at least one argument)
    // runs before this, and the internal callers pass one or two.

    int64_t fast_num;
    if (exact_int64_value(argv[0], &fast_num)) {
        int64_t denom = 1;
        if (argc == 1) {
            CHECK_DIV_ZERO(fast_num, "/");
            return normalize_rational(1, fast_num);
        }
        for (unsigned i = 1; i < argc; i++) {
            unsigned x = argv[i];
            int64_t d;
            if (!exact_int64_value(x, &d))
                goto slow_path;
            if (d == 0) {
                // Later inexact factors can turn the divisor product into
                // NaN, so only reject zero after checking every argument.
                for (unsigned j = i + 1; j < argc; j++) {
                    int64_t ignored;
                    if (!exact_int64_value(argv[j], &ignored))
                        goto slow_path;
                }
                ERROR_RETURN("Division by zero signalled by /.");
            }
            if (__builtin_mul_overflow(denom, d, &denom))
                goto slow_path;
        }
        return normalize_rational(fast_num, denom);
    }

slow_path:;
    if (!check_numeric_argv(argc, argv, "/"))
        return TOK_ERROR;
    // Multiple divisors are multiplied first, as in MIT Scheme. Besides
    // affecting rounding, their product can be an exact zero or a NaN even
    // when sequential divisions would produce a different result.
    if (argc > 2) {
        unsigned divisor = argv[1];
        gc_protect(&divisor);
        for (unsigned i = 2; i < argc; i++) {
            divisor = binary_mul(divisor, argv[i]);
            RETURN_IF_ERROR(divisor);
        }
        unsigned operands[2] = {argv[0], divisor};
        return prim_div(2, operands);
    }
    bool exact;
    numeric_level level = classify_args_argv(argc, argv, &exact);

    // Dividing exact zero by a pure inexact imaginary value retains exact
    // zero, including for inexact zero and infinity. With NaN, only the
    // imaginary component is NaN; the real component stays exact zero.
    if (argc == 2 && IS_COMPLEX(argv[1])) {
        int64_t numerator;
        unsigned real = CELL_CAR(argv[1]), imag = CELL_CDR(argv[1]);
        if (exact_int64_value(argv[0], &numerator) && numerator == 0 &&
            is_exact(real) && is_zero_number(real) && IS_INEXACT(imag)) {
            double imaginary = to_double(imag);
            if (isnan(imaginary)) {
                unsigned nan_imag = store_inexact(-imaginary);
                return store_complex(argv[0], nan_imag);
            }
            return store(0);
        }
    }

    // An exact zero numerator stays exact except when the divisor is NaN.
    {
        int64_t first;
        if (!exact && level == NUM_INEXACT && argc >= 2 &&
            exact_int64_value(argv[0], &first) && first == 0) {
            unsigned divisor = argv[1];
            if (is_exact(divisor) && is_zero_number(divisor))
                ERROR_RETURN("Division by zero signalled by /.");
            if (IS_INEXACT(divisor) && isnan(to_double(divisor)))
                return store_inexact(to_double(divisor));
            return store(0);
        }
    }

    switch (level) {
    case NUM_COMPLEX: {
        unsigned divisor_index = argc == 1 ? 0 : 1;
        if (IS_COMPLEX(argv[divisor_index])) {
            unsigned divisor_real = CELL_CAR(argv[divisor_index]);
            if (is_exact(divisor_real) && is_zero_number(divisor_real)) {
                // (a+bi)/(di) = b/d - (a/d)i. A real numerator has no
                // imaginary component, so its resulting real part is exact
                // zero even if the divisor is NaN or inexact zero.
                unsigned numerator = argc == 1 ? store(1) : argv[0];
                gc_protect(&numerator);
                unsigned numerator_real = IS_COMPLEX(numerator)
                                              ? CELL_CAR(numerator) : numerator;
                gc_protect(&numerator_real);
                unsigned real = IS_COMPLEX(numerator)
                    ? binary_div(CELL_CDR(numerator), CELL_CDR(argv[divisor_index]))
                    : store(0);
                RETURN_IF_ERROR(real);
                gc_protect(&real);
                unsigned negative_real = prim_minus(1, &numerator_real);
                RETURN_IF_ERROR(negative_real);
                gc_protect(&negative_real);
                unsigned imag = binary_div(negative_real, CELL_CDR(argv[divisor_index]));
                RETURN_IF_ERROR(imag);
                return store_complex(real, imag);
            }
        }
        if (argc == 2 && IS_COMPLEX(argv[0]) && !IS_COMPLEX(argv[1])) {
            // A real divisor acts independently on both components. Keep
            // exact values exact rather than converting the whole number.
            unsigned component = CELL_CAR(argv[0]);
            unsigned real = binary_div(component, argv[1]);
            RETURN_IF_ERROR(real);
            gc_protect(&real);
            component = CELL_CDR(argv[0]);
            unsigned imag = binary_div(component, argv[1]);
            RETURN_IF_ERROR(imag);
            return store_complex(real, imag);
        }
        if (all_complex_args_exact(argc, argv)) {
            GC_GUARD;
            unsigned real_res, imag_res;
            get_complex_cells(argv[0], &real_res, &imag_res);
            gc_protect(&real_res);
            gc_protect(&imag_res);
            if (argc == 1) {
                unsigned a2 = binary_mul(real_res, real_res);
                RETURN_IF_ERROR(a2);
                gc_protect(&a2);
                unsigned b2 = binary_mul(imag_res, imag_res);
                RETURN_IF_ERROR(b2);
                gc_protect(&b2);
                unsigned denom = binary_add(a2, b2);
                RETURN_IF_ERROR(denom);
                gc_protect(&denom);
                if (is_zero_number(denom)) {
                    ERROR_RETURN("Division by zero signalled by /.");
                }
                unsigned new_real = binary_div(real_res, denom);
                RETURN_IF_ERROR(new_real);
                gc_protect(&new_real);
                unsigned neg_imag = binary_sub(store(0), imag_res);
                RETURN_IF_ERROR(neg_imag);
                gc_protect(&neg_imag);
                unsigned new_imag = binary_div(neg_imag, denom);
                RETURN_IF_ERROR(new_imag);
                return make_complex_exact(new_real, new_imag);
            }
            for (unsigned i = 1; i < argc; i++) {
                unsigned c, d;
                get_complex_cells(argv[i], &c, &d);
                gc_protect(&c);
                gc_protect(&d);
                unsigned ac = binary_mul(real_res, c);
                RETURN_IF_ERROR(ac);
                gc_protect(&ac);
                unsigned bd = binary_mul(imag_res, d);
                RETURN_IF_ERROR(bd);
                gc_protect(&bd);
                unsigned bc = binary_mul(imag_res, c);
                RETURN_IF_ERROR(bc);
                gc_protect(&bc);
                unsigned ad = binary_mul(real_res, d);
                RETURN_IF_ERROR(ad);
                gc_protect(&ad);
                unsigned c2 = binary_mul(c, c);
                RETURN_IF_ERROR(c2);
                gc_protect(&c2);
                unsigned d2 = binary_mul(d, d);
                RETURN_IF_ERROR(d2);
                gc_protect(&d2);
                unsigned denom = binary_add(c2, d2);
                RETURN_IF_ERROR(denom);
                gc_protect(&denom);
                if (is_zero_number(denom)) {
                    ERROR_RETURN("Division by zero signalled by /.");
                }
                unsigned num_real = binary_add(ac, bd);
                RETURN_IF_ERROR(num_real);
                gc_protect(&num_real);
                unsigned num_imag = binary_sub(bc, ad);
                RETURN_IF_ERROR(num_imag);
                gc_protect(&num_imag);
                unsigned new_real = binary_div(num_real, denom);
                RETURN_IF_ERROR(new_real);
                gc_protect(&new_real);
                unsigned new_imag = binary_div(num_imag, denom);
                RETURN_IF_ERROR(new_imag);
                real_res = new_real;
                imag_res = new_imag;
                gc_unprotect(12);
            }
            return make_complex_exact(real_res, imag_res);
        }

        return inexact_complex_div_value(argc, argv);
    }
    case NUM_INEXACT: {
        // Inexact division by zero follows IEEE 754 per R7RS 6.2.4:
        // (/ 1.0 0.0) => +inf.0, (/ -1.0 0.0) => -inf.0, (/ 0.0 0.0) => +nan.0
        double res = to_double(argv[0]);
        if (argc == 1)
            return store_inexact(1.0 / res);
        for (unsigned i = 1; i < argc; i++)
            res /= to_double(argv[i]);
        return store_inexact(res);
    }
    case NUM_RATIONAL:
    case NUM_BIGNUM:
    case NUM_INTEGER:
        return fold_fractions(argc, argv, FRACTION_DIV, "/");
    }
    return store(0);
}

// R7RS 6.2.6: the division operators accept integer-valued inexact
// arguments, and any inexact operand makes the result(s) inexact
// (e.g. (quotient 7.0 2) => 3.0)
unsigned prim_divlike_inexact(unsigned (*fn)(unsigned, unsigned *),
                              unsigned argc, unsigned *argv, const char *name)
{
    if (argc != 2 || (!IS_INEXACT(argv[0]) && !IS_INEXACT(argv[1])))
        return fn(argc, argv);

    GC_GUARD;
    // Root both operands before converting either: the conversion allocates,
    // and callers such as binary_mod pass an unrooted argv.
    unsigned conv[2] = {argv[0], argv[1]};
    gc_protect(&conv[0]);
    gc_protect(&conv[1]);
    for (int i = 0; i < 2; i++) {
        if (IS_INEXACT(conv[i])) {
            double d = to_double(conv[i]);
            if (!isfinite(d) || floor(d) != d) {
                error_not_integer(conv[i], name);
                return TOK_ERROR;
            }
            unsigned v = prim_inexact_to_exact(conv[i]);
            if (v == TOK_ERROR)
                return TOK_ERROR;
            conv[i] = v;
        }
    }
    unsigned result = fn(2, conv);
    if (result == TOK_ERROR)
        return TOK_ERROR;
    gc_protect(&result);
    if (IS_MULTIVAL(result)) {
        unsigned vals = CELL_CAR(result);
        gc_protect(&vals);
        unsigned q = store_inexact(to_double(car(vals)));
        gc_protect(&q);
        unsigned r = store_inexact(to_double(cadr(vals)));
        gc_protect(&r);
        unsigned out[2] = {q, r};
        return values_from_argv(2, out);
    }
    return store_inexact(to_double(result));
}

unsigned prim_modulo(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned xa = argv[0], xb = argv[1];
    if (!require_exact_integer_pair(xa, xb, "modulo"))
        return TOK_ERROR;
    // Handle bignums
    if (EITHER_BIGNUM(xa, xb)) {
        bignum *a, *b;
        if (!bignum_division_operands(xa, xb, &a, &b, "modulo"))
            return TOK_ERROR;
        bignum *r = bn_mod(a, b);
        if (!r) {
            bn_free(a);
            bn_free(b);
            show_error("modulo: out of memory");
            return TOK_ERROR;
        }
        // Adjust sign for modulo semantics
        if ((bn_sign(r) < 0 && bn_sign(b) > 0) ||
            (bn_sign(r) > 0 && bn_sign(b) < 0)) {
            bignum *tmp = bn_add(r, b);
            if (!tmp) {
                bn_free(r);
                bn_free(a);
                bn_free(b);
                show_error("modulo: out of memory");
                return TOK_ERROR;
            }
            bn_free(r);
            r = tmp;
        }
        bn_free(a);
        bn_free(b);
        return store_integer(r);
    }
    int64_t a, b;
    if (!exact_int64_value(xa, &a) || !exact_int64_value(xb, &b)) {
        report_integer_operands(xa, xb, "modulo");
        return TOK_ERROR;
    }
    CHECK_DIV_ZERO(b, "modulo");
    if (a == INT64_MIN && b == -1)
        return store(0);
    int64_t r = a % b;
    if ((r < 0 && b > 0) || (r > 0 && b < 0))
        r += b;
    return store(r);
}

unsigned prim_remainder(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned xa = argv[0], xb = argv[1];
    if (!require_exact_integer_pair(xa, xb, "remainder"))
        return TOK_ERROR;
    // Handle bignums
    if (EITHER_BIGNUM(xa, xb)) {
        bignum *a, *b;
        if (!bignum_division_operands(xa, xb, &a, &b, "remainder"))
            return TOK_ERROR;
        bignum *r = bn_mod(a, b);
        if (!r) {
            bn_free(a);
            bn_free(b);
            show_error("remainder: out of memory");
            return TOK_ERROR;
        }
        bn_free(a);
        bn_free(b);
        return store_integer(r);
    }
    int64_t a, b;
    if (!exact_int64_value(xa, &a) || !exact_int64_value(xb, &b)) {
        report_integer_operands(xa, xb, "remainder");
        return TOK_ERROR;
    }
    CHECK_DIV_ZERO(b, "remainder");
    if (a == INT64_MIN && b == -1)
        return store(0);
    return store(a % b);
}

unsigned prim_quotient(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned xa = argv[0], xb = argv[1];
    if (!require_exact_integer_pair(xa, xb, "quotient"))
        return TOK_ERROR;
    // Handle bignums
    if (EITHER_BIGNUM(xa, xb)) {
        bignum *a, *b;
        if (!bignum_division_operands(xa, xb, &a, &b, "quotient"))
            return TOK_ERROR;
        bignum *q = bn_div(a, b, NULL);
        if (!q) {
            bn_free(a);
            bn_free(b);
            show_error("quotient: out of memory");
            return TOK_ERROR;
        }
        bn_free(a);
        bn_free(b);
        return store_integer(q);
    }
    int64_t a, b;
    if (!exact_int64_value(xa, &a) || !exact_int64_value(xb, &b)) {
        report_integer_operands(xa, xb, "quotient");
        return TOK_ERROR;
    }
    CHECK_DIV_ZERO(b, "quotient");
    if (a == INT64_MIN && b == -1) {
        bignum *result = bn_from_int(a);
        if (!result) {
            show_error("quotient: out of memory");
            return TOK_ERROR;
        }
        bn_neg_ip(result);
        return store_integer(result);
    }
    return store(a / b);
}

unsigned prim_truncate_divrem(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned xa = argv[0], xb = argv[1];
    if (!require_exact_integer_pair(xa, xb, "truncate/"))
        return TOK_ERROR;

    if (EITHER_BIGNUM(xa, xb))
        return bignum_truncate_divrem_values(xa, xb, "truncate/");

    int64_t a, b;
    if (!exact_int64_value(xa, &a) || !exact_int64_value(xb, &b)) {
        report_integer_operands(xa, xb, "truncate/");
        return TOK_ERROR;
    }
    CHECK_DIV_ZERO(b, "truncate/");
    if (a == INT64_MIN && b == -1) {
        bignum *q = bn_from_int(a);
        if (!q) {
            show_error("truncate/: out of memory");
            return TOK_ERROR;
        }
        bn_neg_ip(q);
        unsigned qv = store_integer(q);
        GC_GUARD;
        gc_protect(&qv);
        unsigned rv = store(0);
        gc_protect(&rv);
        return divrem_values(qv, rv);
    }
    GC_GUARD;
    unsigned qv = store(a / b);
    gc_protect(&qv);
    unsigned rv = store(a % b);
    gc_protect(&rv);
    return divrem_values(qv, rv);
}

unsigned prim_floor_divrem(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned xa = argv[0], xb = argv[1];
    if (!require_exact_integer_pair(xa, xb, "floor/"))
        return TOK_ERROR;

    if (EITHER_BIGNUM(xa, xb))
        return bignum_floor_divrem_values(xa, xb, "floor/");

    int64_t a, b;
    if (!exact_int64_value(xa, &a) || !exact_int64_value(xb, &b)) {
        report_integer_operands(xa, xb, "floor/");
        return TOK_ERROR;
    }
    CHECK_DIV_ZERO(b, "floor/");
    if (a == INT64_MIN && b == -1) {
        bignum *q = bn_from_int(a);
        if (!q) {
            show_error("floor/: out of memory");
            return TOK_ERROR;
        }
        bn_neg_ip(q);
        unsigned qv = store_integer(q);
        GC_GUARD;
        gc_protect(&qv);
        unsigned rv = store(0);
        gc_protect(&rv);
        return divrem_values(qv, rv);
    }

    int64_t q = a / b;
    int64_t r = a % b;
    if (r != 0 && ((a < 0 && b > 0) || (a > 0 && b < 0))) {
        q -= 1;
        r += b;
    }
    GC_GUARD;
    unsigned qv = store(q);
    gc_protect(&qv);
    unsigned rv = store(r);
    gc_protect(&rv);
    return divrem_values(qv, rv);
}

unsigned prim_abs(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    unsigned x = argv[0];
    if (IS_FIXNUM(x)) {
        int32_t n = FIXNUM_VALUE(x);
        return n < 0 ? store(-(int64_t)n) : store(n);
    }
    if (!IS_CELL(x)) {
        show_error("abs: not a real number");
        return TOK_ERROR;
    }
    switch (CELL_TYPE(x)) {
    case BT_NUM: {
        int64_t n = CELL_ID(x);
        return n < 0 ? negate_number(x) : x;
    }
    case BT_BIGNUM: {
        bignum *bn = get_bignum(x);
        if (!bn) {
            show_error("abs: invalid bignum");
            return TOK_ERROR;
        }
        bignum *result = bn_abs(bn);
        if (!result) {
            show_error("abs: out of memory");
            return TOK_ERROR;
        }
        return store_integer(result);
    }
    case BT_INEXACT: {
        double d = to_double(x);
        return store_inexact(fabs(d));
    }
    case BT_RATIONAL: {
        GC_GUARD;
        gc_protect(&x);
        unsigned num_cell = CELL_CAR(x);
        unsigned denom_cell = CELL_CDR(x);
        gc_protect(&num_cell);
        gc_protect(&denom_cell);
        if (is_negative_number(num_cell)) {
            num_cell = negate_number(num_cell);
            RETURN_IF_ERROR(num_cell);
            gc_protect(&num_cell);
        }
        return normalize_rational_cells(num_cell, denom_cell);
    }
    default:
        show_error("abs: not a real number");
        return TOK_ERROR;
    }
}
