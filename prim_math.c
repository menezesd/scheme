/**
 * @file prim_math.c
 * @brief Math functions (sqrt, sin, cos, exp, log, floor, ceiling, etc.)
 *        and random number generation (SRFI-27 style)
 *
 * Implements transcendental and mathematical functions:
 *
 * ## Trigonometric
 * sin, cos, tan, asin, acos, atan (including 2-argument atan)
 *
 * ## Exponential/Logarithmic
 * exp, log, expt (power function)
 *
 * ## Rounding
 * floor, ceiling, truncate, round
 *
 * ## Other
 * sqrt, abs (delegated from prim_numeric)
 *
 * ## Random Numbers (SRFI-27 compatible)
 * Uses xoshiro256** PRNG for high-quality randomness:
 * - random-integer: Random integer in [0, n)
 * - random-real: Random float in [0, 1)
 * - random-seed!: Seed the generator
 *
 * Results are inexact except where input allows exact result
 * (e.g., expt with integer arguments).
 */

#include "prim_internal.h"
#include <complex.h>
#include <float.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double complex complex_math_arg(double real, double imag)
{
    // C specifies the same representation as a two-element real array.
    // Constructing real + imag*I can lose signed zero or turn infinity
    // into NaN before libm gets to handle it.
    double parts[2] = {real, imag};
    double complex result;
    memcpy(&result, parts, sizeof(result));
    return result;
}

// xoshiro256** PRNG - fast, high-quality random number generator
// Based on: https://prng.di.unimi.it/
static uint64_t rng_state[4] = {0x853c49e6748fea9bULL, 0xda3e39cb94b95bdbULL,
                                0x647c4677a2884327ULL, 0xc3f5015f73e1f6f4ULL};

static inline uint64_t rotl(uint64_t x, int k)
{
    return (x << k) | (x >> (64 - k));
}

static uint64_t xoshiro256ss(void)
{
    uint64_t result = rotl(rng_state[1] * 5, 7) * 9;
    uint64_t t = rng_state[1] << 17;
    rng_state[2] ^= rng_state[0];
    rng_state[3] ^= rng_state[1];
    rng_state[1] ^= rng_state[2];
    rng_state[0] ^= rng_state[3];
    rng_state[2] ^= t;
    rng_state[3] = rotl(rng_state[3], 45);
    return result;
}

// A uniform random integer in [0, limit) for a positive limit: draw limbs,
// most significant first, masked to limit's bit length, until one is below.
static bignum *random_bignum_below(const bignum *limit)
{
    size_t len = limit->len;
    unsigned top_bits =
        (unsigned)(bn_bit_length(limit) - (len - 1) * LIMB_BITS);
    limb_t top_mask = top_bits == LIMB_BITS
                           ? LIMB_MAX
                           : (((limb_t)1 << top_bits) - 1);
    limb_t *limbs = malloc(len * sizeof(limb_t));
    if (!limbs)
        return NULL;

    for (;;) {
        for (size_t i = len; i > 0; i--)
            limbs[i - 1] = (limb_t)xoshiro256ss();
        limbs[len - 1] &= top_mask;
        bignum *candidate = bn_from_limbs(limbs, len, 0);
        if (!candidate || bn_cmp(candidate, limit) < 0) {
            free(limbs);
            return candidate;
        }
        bn_free(candidate);
    }
}

static unsigned random_integer_value(unsigned x, const char *name)
{
    int64_t n;
    bignum *bn = get_bignum(x);
    if (!exact_int64_value(x, &n) && !(bn && bn_to_int64(bn, &n) == 0)) {
        if (!bn) {
            show_error("%s: expected exact integer", name);
            return TOK_ERROR;
        }
        if (bn_sign(bn) <= 0) {
            show_error("%s: expected positive integer", name);
            return TOK_ERROR;
        }
        bignum *result = random_bignum_below(bn);
        if (!result) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        return store_integer(result);
    }
    if (n <= 0) {
        show_error("%s: expected positive integer", name);
        return TOK_ERROR;
    }

    // Reject the small prefix that would make the 2^64-sized generator
    // domain unevenly divisible by n.  Computing the threshold in unsigned
    // arithmetic also handles powers of two (where a naive UINT64_MAX-based
    // limit rejects one otherwise valid sample).
    uint64_t threshold = -(uint64_t)n % (uint64_t)n;
    uint64_t r;
    do {
        r = xoshiro256ss();
    } while (r < threshold);
    return store((int64_t)(r % (uint64_t)n));
}

static unsigned random_real_value(void)
{
    uint64_t r = xoshiro256ss() >> 11;
    double d = (double)r / (double)(1ULL << 53);
    return store_inexact(d);
}

static unsigned random_seed_value(unsigned x, const char *name)
{
    uint64_t seed;
    if (IS_FIXNUM(x)) {
        seed = (uint64_t)FIXNUM_VALUE(x);
    } else if (IS_NUM(x)) {
        seed = (uint64_t)CELL_ID(x);
    } else if (IS_BIGNUM(x)) {
        bignum *bn = get_bignum(x);
        if (!bn || bn_to_uint64(bn, &seed) != 0) {
            show_error("%s: %s", name,
                       bn ? "integer out of range" : "invalid bignum");
            return TOK_ERROR;
        }
    } else {
        show_error("%s: expected exact integer seed", name);
        return TOK_ERROR;
    }

    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        rng_state[i] = z ^ (z >> 31);
    }
    return x;
}

typedef enum {
    ROUND_FLOOR,
    ROUND_CEILING,
    ROUND_TRUNCATE,
    ROUND_NEAREST // Ties to even (R7RS round)
} round_mode;

typedef struct {
    unsigned id;
    round_mode mode;
    const char *name;
} rounding_func_entry;

static const rounding_func_entry rounding_funcs[] = {
    {PFLOOR, ROUND_FLOOR, "floor"},
    {PCEILING, ROUND_CEILING, "ceiling"},
    {PTRUNCATE, ROUND_TRUNCATE, "truncate"},
    {PROUND, ROUND_NEAREST, "round"},
    {0, 0, NULL}};

static const rounding_func_entry *find_rounding_func(unsigned prim_id)
{
    for (const rounding_func_entry *entry = rounding_funcs; entry->name;
         entry++) {
        if (entry->id == prim_id)
            return entry;
    }
    return NULL;
}

static bool bn_is_even(const bignum *a)
{
    return a->len == 0 || (a->limbs[0] & 1) == 0;
}

// Round an exact rational to an exact integer without any double conversion
// (doubles have only 53 mantissa bits, which silently corrupts wide values)
static unsigned exact_rational_round(unsigned x, round_mode mode,
                                     const char *name)
{
    int64_t small_num, small_den;
    if (exact_int64_value(CELL_CAR(x), &small_num) &&
        exact_int64_value(CELL_CDR(x), &small_den)) {
        if (small_den <= 0) {
            show_error("%s: invalid rational", name);
            return TOK_ERROR;
        }
        int64_t quotient = small_num / small_den;
        int64_t remainder = small_num % small_den;
        if (remainder) {
            if (mode == ROUND_FLOOR && remainder < 0)
                quotient--;
            else if (mode == ROUND_CEILING && remainder > 0)
                quotient++;
            else if (mode == ROUND_NEAREST) {
                // |remainder| < small_den <= INT64_MAX, so both the
                // negation and the subtraction are safe even for INT64_MIN.
                int64_t magnitude = remainder < 0 ? -remainder : remainder;
                int64_t complement = small_den - magnitude;
                if (magnitude > complement ||
                    (magnitude == complement && quotient % 2 != 0))
                    quotient += remainder < 0 ? -1 : 1;
            }
        }
        return store(quotient);
    }

    bignum *num = to_bignum(CELL_CAR(x));
    bignum *den = to_bignum(CELL_CDR(x));
    bignum *rem = NULL;
    bignum *q = NULL;
    if (!num || !den || bn_is_zero(den) || bn_sign(den) < 0 ||
        !(q = bn_div(num, den, &rem)) || !rem) {
        bn_free(num);
        bn_free(den);
        bn_free(q);
        bn_free(rem);
        show_error("%s: invalid rational", name);
        return TOK_ERROR;
    }

    // q is the truncated quotient; rem has the sign of num, |rem| < den
    limb_t one_limb = 1;
    const bignum one = {.limbs = &one_limb, .len = 1, .cap = 1};
    bool ok = true;
    if (!bn_is_zero(rem)) {
        switch (mode) {
        case ROUND_TRUNCATE:
            break;
        case ROUND_FLOOR:
            if (bn_sign(num) < 0)
                ok = bn_sub_ip_checked(q, &one);
            break;
        case ROUND_CEILING:
            if (bn_sign(num) > 0)
                ok = bn_add_ip_checked(q, &one);
            break;
        case ROUND_NEAREST: {
            // Work with the floor quotient qf and remainder rf in [0, den)
            if (bn_sign(num) < 0) {
                ok = bn_sub_ip_checked(q, &one); // q = floor(num/den)
                if (ok)
                    ok = bn_add_ip_checked(rem, den); // rem in [0, den)
            }
            if (ok) {
                // Compare 2*rem against den
                bignum *twice = bn_add(rem, rem);
                if (!twice) {
                    ok = false;
                } else {
                    int cmp = bn_cmp(twice, den);
                    bn_free(twice);
                    if (cmp > 0 || (cmp == 0 && !bn_is_even(q)))
                        ok = bn_add_ip_checked(q, &one);
                }
            }
            break;
        }
        }
    }

    bn_free(num);
    bn_free(den);
    bn_free(rem);
    if (!ok) {
        bn_free(q);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    return store_integer(q);
}

static unsigned apply_rounding(unsigned x, round_mode mode, const char *name)
{
    if (!require_real(x, name))
        return TOK_ERROR;
    if (IS_FIXNUM(x) || IS_NUM(x) || IS_BIGNUM(x))
        return x;
    if (IS_RATIONAL(x) && is_exact(x))
        return exact_rational_round(x, mode, name);
    double d = to_double(x);
    double r;
    switch (mode) {
    case ROUND_FLOOR:
        r = floor(d);
        break;
    case ROUND_CEILING:
        r = ceil(d);
        break;
    case ROUND_TRUNCATE:
        r = trunc(d);
        break;
    default:
        r = nearbyint(d); // Ties to even in the default rounding mode
        break;
    }
    return make_real_result(r, is_exact(x));
}

typedef double complex (*complex_unary_func)(double complex);

typedef struct {
    unsigned id;
    double (*real_func)(double);
    complex_unary_func complex_func;
    const char *name;
} unary_number_math_entry;

// True if v is the exact integer n. Inexact zero and one are other types.
static bool is_exact_small_integer(unsigned v, int64_t n)
{
    int64_t value;
    return exact_int64_value(v, &value) && value == n;
}

static unsigned apply_unary_number_math(unsigned x,
                                        const unary_number_math_entry *op)
{
    if (!require_number(x, op->name))
        return TOK_ERROR;
    if (!IS_COMPLEX(x))
        return store_inexact(op->real_func(to_double(x)));

    double real, imag;
    get_complex_parts(x, &real, &imag);
    if (op->id == PEXP && imag == 0.0)
        return store_inexact_rectangular(exp(real), imag);

    double complex result = op->complex_func(complex_math_arg(real, imag));
    double re = creal(result), im = cimag(result);
    // MIT's exponential definitions add conjugates for cos and subtract
    // them for sin. On the real axis these yield +0i and -0i respectively.
    if (op->id == PCOS && im == 0.0)
        im = 0.0;
    if (op->id == PSIN && imag == 0.0)
        im = -0.0;
    if (op->id == PTAN) {
        // tan is the quotient of the two. On the positive imaginary
        // axis the sum of opposite signed zeros gives +0 for its real part.
        if (imag == 0.0)
            im = -copysign(0.0, cos(real));
        else if (real == 0.0 && imag > 0.0)
            re = 0.0;
    }

    // With an exact zero real component, sin(iy) and tan(iy) are purely
    // imaginary while cos(iy) is real.
    if (is_exact_small_integer(CELL_CAR(x), 0)) {
        if (op->id == PCOS)
            return store_inexact(re);
        if (op->id == PSIN || op->id == PTAN)
            return store_complex(MAKE_FIXNUM(0), store_inexact(im));
    }
    return store_inexact_rectangular(re, im);
}

static unsigned atan_value(unsigned y_arg, unsigned x_arg, bool has_x,
                           const char *name)
{
    if (!require_number(y_arg, name))
        return TOK_ERROR;
    if (!has_x && IS_COMPLEX(y_arg)) {
        double real, imag;
        get_complex_parts(y_arg, &real, &imag);
        // Some libm implementations return pi/4 at these poles, where
        // the limiting real component is zero.
        double complex result = real == 0.0 && fabs(imag) == 1.0
                                    ? complex_math_arg(real, copysign(HUGE_VAL, imag))
                                    : catan(complex_math_arg(real, imag));
        if (is_exact_small_integer(CELL_CAR(y_arg), 0) && fabs(imag) <= 1.0)
            return store_complex(MAKE_FIXNUM(0), store_inexact(cimag(result)));
        return store_inexact_rectangular(creal(result),
                                          imag == 0.0 ? -0.0 : cimag(result));
    }
    if (!require_real(y_arg, name) || (has_x && !require_real(x_arg, name)))
        return TOK_ERROR;
    double y = to_double(y_arg);
    if (has_x)
        return store_inexact(atan2(y, to_double(x_arg)));
    return store_inexact(atan(y));
}

// Decompose a nonzero exact integer or rational as mantissa * 2^scale from
// its leading digits, so values beyond the double range can still feed log
// and expt without overflowing to infinity or flushing to zero.
static bool exact_scaled_double(unsigned arg, double *mantissa, double *scale,
                                bool *negative)
{
    unsigned num = IS_RATIONAL(arg) ? CELL_CAR(arg) : arg;
    double top;
    size_t omitted;
    if (!exact_integer_top_double(num, &top, &omitted, negative) || top == 0.0)
        return false;
    double m = top;
    double e = (double)omitted * LIMB_BITS;
    if (IS_RATIONAL(arg)) {
        bool denom_negative;
        if (!exact_integer_top_double(CELL_CDR(arg), &top, &omitted,
                                      &denom_negative) ||
            top == 0.0)
            return false;
        m /= top;
        e -= (double)omitted * LIMB_BITS;
        *negative = *negative != denom_negative;
    }
    *mantissa = m;
    *scale = e;
    return true;
}

// log|x| for an exact x outside the double range.
static bool exact_log_magnitude(unsigned arg, double *out, bool *negative)
{
    double mantissa, scale;
    if (!exact_scaled_double(arg, &mantissa, &scale, negative))
        return false;
    *out = log(mantissa) + scale * M_LN2;
    return true;
}

// |x|^y for an exact x outside the double range: (m * 2^s)^y is
// m^y * 2^(s*y), with s*y split into integer and fractional parts so the
// power of two stays exact.
static bool exact_pow_magnitude(unsigned arg, double y, double *out,
                                bool *negative)
{
    double mantissa, scale;
    if (!exact_scaled_double(arg, &mantissa, &scale, negative))
        return false;
    double t = scale * y;
    double t_error = fma(scale, y, -t);
    double whole = floor(t);
    double fraction = (t - whole) + t_error;
    double magnitude = pow(mantissa, y) * exp2(fraction);
    if (whole > INT_MAX)
        magnitude = HUGE_VAL;
    else if (whole < INT_MIN)
        magnitude = 0.0;
    else
        magnitude = ldexp(magnitude, (int)whole);
    *out = magnitude;
    return true;
}

// On the imaginary units log has an exact zero real component. For
// log1p, test the components before adding the exact one.
static bool exact_imaginary_unit(unsigned z, int shift)
{
    int64_t unit;
    return is_exact_small_integer(CELL_CAR(z), -shift) &&
           exact_int64_value(CELL_CDR(z), &unit) && (unit == 1 || unit == -1);
}

static unsigned log_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;

    if (IS_COMPLEX(arg)) {
        double real, imag;
        get_complex_parts(arg, &real, &imag);
        if (exact_imaginary_unit(arg, 0))
            return store_complex(MAKE_FIXNUM(0), store_inexact(imag * (M_PI / 2)));
        double complex result = clog(complex_math_arg(real, imag));
        return store_inexact_rectangular(creal(result), cimag(result));
    }

    if (is_exact_small_integer(arg, -1))
        return store_complex(MAKE_FIXNUM(0), store_inexact(M_PI));
    double x = to_double(arg);
    double magnitude;
    bool negative;
    if (!IS_INEXACT(arg) && (isinf(x) || x == 0.0) &&
        exact_log_magnitude(arg, &magnitude, &negative))
        return negative ? make_complex_inexact(magnitude, M_PI)
                        : store_inexact(magnitude);
    if (x < 0)
        return make_complex_inexact(log(-x), M_PI);
    return store_inexact(log(x));
}

static double sqrt1pm1_double(double x)
{
    if (x == 0.0 || x == HUGE_VAL)
        return x;
    return x / (sqrt(1.0 + x) + 1.0);
}

static double log1pexp_double(double x)
{
    if (x <= -37.0)
        return exp(x);
    if (x <= 18.0)
        return log1p(exp(x));
    if (x <= 33.3)
        return x + exp(-x);
    return x;
}

static double complex complex_log1p(double real, double imag)
{
    if (fabs(real) <= 0.5 && fabs(imag) <= 0.5) {
        // log|1+z| = log1p(2*Re(z) + |z|^2)/2. Forming 1+z
        // first would round away a small real component entirely.
        double log_abs = 0.5 * log1p(real * (2.0 + real) + imag * imag);
        return complex_math_arg(log_abs, atan2(imag, 1.0 + real));
    }
    return clog(complex_math_arg(1.0 + real, imag));
}

static unsigned log1p_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;
    if (!IS_COMPLEX(arg)) {
        double x = to_double(arg);
        if (is_exact_small_integer(arg, -2))
            return store_complex(MAKE_FIXNUM(0), store_inexact(M_PI));
        if (x < -1.0)
            return make_complex_inexact(log(-(1.0 + x)), M_PI);
        return store_inexact(log1p(x));
    }

    double real, imag;
    get_complex_parts(arg, &real, &imag);
    if (exact_imaginary_unit(arg, 1))
        return store_complex(MAKE_FIXNUM(0), store_inexact(imag * (M_PI / 2)));
    double complex result = complex_log1p(real, imag);
    return store_inexact_rectangular(creal(result), cimag(result));
}

static unsigned expm1_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;
    if (!IS_COMPLEX(arg))
        return store_inexact(expm1(to_double(arg)));

    double real, imag;
    get_complex_parts(arg, &real, &imag);
    if (imag == 0.0)
        return store_inexact_rectangular(expm1(real), imag);
    if (fabs(real) <= 0.5) {
        double half_sine = sin(imag / 2.0);
        double out_real = expm1(real) * cos(imag) - 2.0 * half_sine * half_sine;
        double out_imag = exp(real) * sin(imag);
        return store_inexact_rectangular(out_real, out_imag);
    }
    double complex result = cexp(complex_math_arg(real, imag));
    return store_inexact_rectangular(creal(result) - 1.0, cimag(result));
}

static unsigned sqrt1pm1_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;
    if (!IS_COMPLEX(arg)) {
        double x = to_double(arg);
        if (x < -1.0)
            return make_complex_inexact(-1.0, sqrt(-(1.0 + x)));
        return store_inexact(sqrt1pm1_double(x));
    }

    double real, imag;
    get_complex_parts(arg, &real, &imag);
    double complex root = csqrt(complex_math_arg(real + 1.0, imag));
    // Near zero, subtraction discards the small result. Rationalize there;
    // elsewhere subtraction avoids overflow in the rationalized numerator.
    if (fabs(real) <= 0.5 && fabs(imag) <= 0.5) {
        double complex result = complex_math_arg(real, imag) /
                                complex_math_arg(creal(root) + 1.0, cimag(root));
        return make_complex_inexact(creal(result), cimag(result));
    }
    return make_complex_inexact(creal(root) - 1.0, cimag(root));
}

static unsigned log1pexp_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;
    if (!IS_COMPLEX(arg))
        return store_inexact(log1pexp_double(to_double(arg)));

    double real, imag;
    get_complex_parts(arg, &real, &imag);
    double cos_imag = cos(imag);
    double sin_imag = sin(imag);
    if (real > 0.0) {
        double exp_neg_real = exp(-real);
        if (real <= 0.5) {
            // Near odd multiples of pi, cos(imag)+exp(-real) loses
            // both small terms. Retain them before taking the logarithm.
            double half_cosine = cos(imag / 2.0);
            double scaled_real = expm1(-real) + 2.0 * half_cosine * half_cosine;
            double complex scaled_log =
                clog(complex_math_arg(scaled_real, sin_imag));
            return make_complex_inexact(real + creal(scaled_log),
                                        cimag(scaled_log));
        }
        double complex correction = complex_log1p(exp_neg_real * cos_imag,
                                                  -exp_neg_real * sin_imag);
        double log_abs = real + creal(correction);
        double angle = atan2(sin_imag, cos_imag + exp_neg_real);
        return make_complex_inexact(log_abs, angle);
    }

    double exp_real = exp(real);
    if (real >= -0.5) {
        double half_cosine = cos(imag / 2.0);
        double sum_real =
            -expm1(real) + 2.0 * exp_real * half_cosine * half_cosine;
        double complex result =
            clog(complex_math_arg(sum_real, exp_real * sin_imag));
        return make_complex_inexact(creal(result), cimag(result));
    }
    double complex result =
        complex_log1p(exp_real * cos_imag, exp_real * sin_imag);
    return make_complex_inexact(creal(result), cimag(result));
}

// asin/acos outside [-1, 1] have complex values, and this numeric tower
// already returns them from sqrt, log and expt rather than a NaN
// (see log_value and sqrt_value). Complex arguments go the same way, which
// also brings asin/acos in line with sin/cos/tan accepting them.
static unsigned inverse_trig_value(unsigned x, bool is_asin, const char *name)
{
    if (!require_number(x, name))
        return TOK_ERROR;

    double real, imag;
    if (IS_COMPLEX(x)) {
        get_complex_parts(x, &real, &imag);
    } else {
        real = to_double(x);
        // Scheme chooses the lower side of the cut for real x > 1 and
        // the upper side for x < -1. Explicit complex arguments retain
        // the side selected by their imaginary component, including -0.0.
        imag = real > 1.0 ? -0.0 : 0.0;
        if (isnan(real) || (real >= -1.0 && real <= 1.0))
            return store_inexact(is_asin ? asin(real) : acos(real));
        // MIT gives acos of a real above one an exact zero real part,
        // even when the input is inexact. Explicit complex zeros select
        // a side of the cut and stay on the complex path below.
        if (!is_asin && real > 1.0 && isfinite(real))
            return store_complex(MAKE_FIXNUM(0), store_inexact(acosh(real)));
    }

    double complex arg = complex_math_arg(real, imag);
    double complex result = is_asin ? casin(arg) : cacos(arg);
    double re = creal(result), im = cimag(result);
    // Match the zero signs of MIT's logarithmic forms on the axes.
    // Keep libm's branch selection outside the real interval [-1, 1].
    if (is_asin && real == 0.0 && re == 0.0)
        re = imag > 0.0 ? -0.0 : 0.0;
    if (imag == 0.0 && fabs(real) <= 1.0)
        im = is_asin && real < 0.0 ? 0.0 : -0.0;
    return store_inexact_rectangular(re, im);
}

static const unary_number_math_entry unary_number_math_funcs[] = {
    {PEXP, exp, cexp, "exp"},
    {PSIN, sin, csin, "sin"},
    {PCOS, cos, ccos, "cos"},
    {PTAN, tan, ctan, "tan"},
    {0, NULL, NULL, NULL},
};

static const unary_number_math_entry *find_unary_number_math(unsigned prim_id)
{
    for (const unary_number_math_entry *entry = unary_number_math_funcs;
         entry->name; entry++) {
        if (entry->id == prim_id)
            return entry;
    }
    return NULL;
}

// ((n - 1) * x + base / x^(n - 1)) / n: a step of Newton's method towards the
// nth root of base.
static bignum *bn_nth_root_step(const bignum *base, const bignum *x, int64_t n)
{
    limb_t degree = (limb_t)n;
    const bignum divisor = {.limbs = &degree, .len = 1, .cap = 1};
    bignum *power = bn_pow(x, (uint64_t)(n - 1));
    bignum *sum = power ? bn_div(base, power, NULL) : NULL;
    bignum *weighted = sum ? bn_copy(x) : NULL;
    bool ok = weighted && bn_mul_limb_ip_checked(weighted, degree - 1) &&
              bn_add_ip_checked(sum, weighted);
    bignum *next = ok ? bn_div(sum, &divisor, NULL) : NULL;
    bn_free(power);
    bn_free(sum);
    bn_free(weighted);
    return next;
}

// The floor of the nth root of a positive base, or NULL if there is none or
// no memory for it. The caller must free it.
//
// Starting above the root, integer Newton steps decrease until the floor
// root is reached. Stop when the next step no longer decreases: non-perfect
// powers can cycle between adjacent integers instead of reaching a fixed
// point.
static bignum *bn_floor_nth_root(const bignum *base, int64_t n)
{
    if (n <= 0 || bn_sign(base) <= 0)
        return NULL;
    if (n == 1)
        return bn_copy(base);

    size_t bit_length = bn_bit_length(base);
    size_t degree = (size_t)n;
    if (bit_length > SIZE_MAX - (degree - 1))
        return NULL;
    size_t root_bits = (bit_length + degree - 1) / degree;

    bignum *guess;
    if (root_bits < 8) {
        guess = bn_from_uint(UINT64_C(1) << root_bits);
    } else {
        // Find the upper half of the root first, from the bits of base that
        // decide it. Rounded up it is above the root, and so close that a
        // step or two get there.
        size_t low_bits = root_bits / 2;
        bignum *high = bn_rshift(base, low_bits * degree);
        bignum *root = high ? bn_floor_nth_root(high, n) : NULL;
        bool ok = root && bn_add_limb_ip_checked(root, 1);
        guess = ok ? bn_lshift(root, low_bits) : NULL;
        bn_free(high);
        bn_free(root);
    }

    while (guess) {
        bignum *next = bn_nth_root_step(base, guess, n);
        if (next && bn_cmp(next, guess) >= 0) {
            bn_free(next);
            break;
        }
        bn_free(guess);
        guess = next;
    }
    return guess;
}

// The nth root of base if it is an integer, else NULL.
static bignum *bn_exact_nth_root(const bignum *base, int64_t n)
{
    bignum *guess = bn_floor_nth_root(base, n);
    if (!guess)
        return NULL;

    // Verify: guess^n == base
    bignum *check = bn_pow(guess, (uint64_t)n);
    if (!check) {
        bn_free(guess);
        return NULL;
    }

    if (bn_cmp(check, base) == 0) {
        bn_free(check);
        return guess; // Perfect nth power
    }

    bn_free(check);
    bn_free(guess);
    return NULL; // Not a perfect nth power
}

// Round sqrt(num/den) outside the normal range of a double input. Keep guard
// bits in the scaled integer root and use division/root remainders as a
// sticky bit, avoiding a prior rounding of num/den at a root midpoint.
static bool scaled_rational_sqrt(const bignum *num, const bignum *den,
                                 size_t half, bool large, double *result)
{
    const size_t precision = DBL_MANT_DIG + 2;
    const int minimum_unit = DBL_MIN_EXP - DBL_MANT_DIG;
    bool subnormal = !large && half >= (size_t)(1 - DBL_MIN_EXP);
    if (large && half > INT_MAX) {
        *result = HUGE_VAL;
        return true;
    }
    size_t shift = large ? 2 * (half - precision)
                         : 2 * (subnormal ? (size_t)(1 - minimum_unit)
                                          : half + precision);
    bignum *scaled = bn_lshift(large ? den : num, shift);
    if (!scaled)
        return false;
    bignum *remainder = NULL;
    bignum *quotient = large ? bn_div(num, scaled, &remainder)
                             : bn_div(scaled, den, &remainder);
    bn_free(scaled);
    if (!quotient || !remainder) {
        bn_free(quotient);
        bn_free(remainder);
        return false;
    }
    if (bn_is_zero(quotient)) {
        bn_free(quotient);
        bn_free(remainder);
        *result = 0.0;
        return true;
    }
    bignum *root = bn_floor_nth_root(quotient, 2);
    bignum *square = root ? bn_mul(root, root) : NULL;
    if (!root || !square) {
        bn_free(quotient);
        bn_free(remainder);
        bn_free(root);
        bn_free(square);
        return false;
    }
    bool sticky = !bn_is_zero(remainder) || bn_cmp(square, quotient) != 0;
    if (subnormal) {
        uint64_t bits;
        if (bn_to_uint64(root, &bits) != 0) {
            bn_free(quotient);
            bn_free(remainder);
            bn_free(root);
            bn_free(square);
            return false;
        }
        uint64_t rounded = bits >> 1;
        if ((bits & 1) && (sticky || (rounded & 1)))
            rounded++;
        *result = scalbn((double)rounded, minimum_unit);
    } else {
        double rounded = bn_to_double_with_sticky(root, sticky);
        int exponent = large ? (int)(half - precision) : -(int)(half + precision);
        *result = scalbn(rounded, exponent);
    }
    bn_free(quotient);
    bn_free(remainder);
    bn_free(root);
    bn_free(square);
    return true;
}

// Inexact square root of the non-negative rational num/den. Dividing by
// 4^half first brings the quotient near 1, so its correctly rounded
// conversion cannot overflow or underflow, and multiplying the root by
// 2^half is exact. Near the double overflow and underflow boundaries, compute
// the root directly so scaling does not erase midpoint distinctions.
static unsigned inexact_rational_sqrt(const bignum *num, const bignum *den,
                                      const char *name)
{
    if (!num || !den || bn_sign(num) < 0 || bn_sign(den) <= 0) {
        show_error("%s: invalid nonnegative rational", name);
        return TOK_ERROR;
    }
    size_t num_bits = bn_bit_length(num), den_bits = bn_bit_length(den);
    bool large = num_bits >= den_bits;
    size_t half = (large ? num_bits - den_bits : den_bits - num_bits) / 2;
    // At a bit-length difference of DBL_MAX_EXP the leading bits
    // decide whether the ratio overflows. For a finite input MIT takes
    // the square root of the rounded ratio, just as for smaller inputs.
    if (large && num_bits - den_bits == DBL_MAX_EXP) {
        double quotient;
        if (!bn_ratio_to_double(num, den, &quotient)) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        if (isfinite(quotient))
            return store_inexact(sqrt(quotient));
    }
    if ((large && num_bits - den_bits >= DBL_MAX_EXP) ||
        (!large && den_bits - num_bits >= (size_t)(DBL_MANT_DIG - DBL_MIN_EXP))) {
        double result;
        if (!scaled_rational_sqrt(num, den, half, large, &result)) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        return store_inexact(result);
    }
    bignum *scaled = bn_lshift(large ? den : num, 2 * half);
    double quotient;
    bool ok = scaled && bn_ratio_to_double(large ? num : scaled,
                                           large ? scaled : den, &quotient);
    bn_free(scaled);
    if (!ok) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    double result = sqrt(quotient);
    if (half > INT_MAX)
        result = large ? HUGE_VAL : 0.0;
    else
        result = scalbn(result, large ? (int)half : -(int)half);
    return store_inexact(result);
}

static bool negative_exact_real(unsigned x)
{
    return IS_RATIONAL(x) ? is_negative_number(CELL_CAR(x))
                          : IS_EXACT_INT(x) && is_negative_number(x);
}

static unsigned sqrt_value(unsigned arg, const char *name)
{
    if (!require_number(arg, name))
        return TOK_ERROR;

    if (IS_COMPLEX(arg)) {
        unsigned real = CELL_CAR(arg), imag = CELL_CDR(arg);
        if (is_zero_number(real) && is_exact(imag) && !is_zero_number(imag)) {
            // sqrt(iy) = (1 +/- i) sqrt(|y|/2). Divide in the exact
            // tower so perfect squares and extreme magnitudes survive.
            GC_GUARD;
            bool negative = negative_exact_real(imag);
            unsigned half = binary_div(imag, MAKE_FIXNUM(negative ? -2 : 2));
            if (half == TOK_ERROR)
                return TOK_ERROR;
            gc_protect(&half);
            unsigned root = sqrt_value(half, name);
            if (root == TOK_ERROR)
                return TOK_ERROR;
            gc_protect(&root);
            unsigned part = negative ? prim_minus(1, &root) : root;
            return part == TOK_ERROR ? TOK_ERROR : store_complex(root, part);
        }
        double a, b;
        get_complex_parts(arg, &a, &b);
        if (is_zero_number(imag) && negative_exact_real(real)) {
            GC_GUARD;
            unsigned root = sqrt_value(real, name);
            if (root == TOK_ERROR)
                return TOK_ERROR;
            unsigned part = CELL_CDR(root);
            gc_protect(&part);
            if (signbit(b))
                part = prim_minus(1, &part);
            if (part == TOK_ERROR)
                return TOK_ERROR;
            unsigned zero = store_inexact(0.0);
            return store_complex(zero, part);
        }
        if (a == 0 && b == 0)
            return store_inexact_rectangular(a, b);
        double complex result = csqrt(complex_math_arg(a, b));
        return store_inexact_rectangular(creal(result), cimag(result));
    }

    if (negative_exact_real(arg)) {
        // Negate in the exact tower before finding the magnitude's root.
        // Going through double first can turn a nearby non-square into a
        // square, or overflow a finite bignum whose square root is finite.
        GC_GUARD;
        unsigned magnitude = prim_minus(1, &arg);
        if (magnitude == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&magnitude);
        unsigned imag_part = sqrt_value(magnitude, name);
        if (imag_part == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&imag_part);
        unsigned real = store(0);
        return store_complex(real, imag_part);
    }

    if (IS_RATIONAL(arg)) {
        // The numerator is positive: negative rationals were handled above.
        // The denominator's root only matters if the numerator has one.
        bignum *num_bn = to_bignum(CELL_CAR(arg));
        bignum *denom_bn = to_bignum(CELL_CDR(arg));
        bignum *sqrt_num =
            num_bn && denom_bn ? bn_exact_nth_root(num_bn, 2) : NULL;
        bignum *sqrt_denom = sqrt_num ? bn_exact_nth_root(denom_bn, 2) : NULL;
        if (sqrt_denom) {
            bn_free(num_bn);
            bn_free(denom_bn);
            GC_GUARD;
            unsigned root_num = store_integer(sqrt_num);
            gc_protect(&root_num);
            unsigned root_denom = store_integer(sqrt_denom);
            gc_protect(&root_denom);
            return normalize_rational_cells(root_num, root_denom);
        }
        bn_free(sqrt_num);
        unsigned result = inexact_rational_sqrt(num_bn, denom_bn, name);
        bn_free(num_bn);
        bn_free(denom_bn);
        return result;
    }

    int64_t n;
    bool exact_integer_arg = false;
    if (IS_FIXNUM(arg)) {
        n = FIXNUM_VALUE(arg);
        exact_integer_arg = true;
    } else if (IS_NUM(arg)) {
        n = CELL_ID(arg);
        exact_integer_arg = true;
    }
    if (exact_integer_arg && n >= 0) {
        int64_t s = (int64_t)sqrt((double)n);
        uint64_t un = (uint64_t)n;
        // Double rounding of n and of the root can leave the estimate one
        // off for n > 2^53, so probe the neighbors before giving up.
        if ((uint64_t)s * (uint64_t)s == un)
            return store(s);
        if (s > 0 && (uint64_t)(s - 1) * (uint64_t)(s - 1) == un)
            return store(s - 1);
        if ((uint64_t)(s + 1) * (uint64_t)(s + 1) == un)
            return store(s + 1);
    }

    if (IS_BIGNUM(arg)) {
        bignum *bn = get_bignum(arg);
        // The integer square root answers both questions below, so compute
        // it once: the root is exact if it squares back to the operand.
        bignum *root = bn && !bn->sign ? bn_floor_nth_root(bn, 2) : NULL;
        if (root) {
            bignum *square = bn_mul(root, root);
            bool perfect = square && bn_cmp(square, bn) == 0;
            bn_free(square);
            if (perfect)
                return store_integer(root);
            // Operands beyond double range would convert to infinity below;
            // approximate through the integer square root instead, which
            // halves the exponent back into double range
            bool out_of_range = isinf(bn_to_double(bn));
            if (out_of_range) {
                // The root is a strict lower bound for a non-square. Its
                // fractional remainder breaks floating-point midpoint ties.
                double approx = bn_to_double_with_sticky(root, true);
                bn_free(root);
                return store_inexact(approx);
            }
            bn_free(root);
        }
    }

    double x = to_double(arg);
    if (x < 0) {
        GC_GUARD;
        unsigned real_part = store(0);
        gc_protect(&real_part);
        unsigned imag_part = store_inexact(sqrt(-x));
        gc_protect(&imag_part);
        return store_complex(real_part, imag_part);
    }
    return store_inexact(sqrt(x));
}

static unsigned inexact_expt_value(unsigned base_arg, unsigned exp_arg)
{
    bool base_complex = IS_COMPLEX(base_arg);
    bool exp_complex = IS_COMPLEX(exp_arg);

    double base_d = to_double(base_arg);
    double exp_d = to_double(exp_arg);

    // An exact base outside the double range would overflow to infinity (or
    // flush to zero) before pow() sees it. Work from its logarithm instead.
    double magnitude;
    bool negative;
    if (!base_complex && !exp_complex && !IS_INEXACT(base_arg) &&
        (isinf(base_d) || base_d == 0.0) &&
        exact_pow_magnitude(base_arg, exp_d, &magnitude, &negative)) {
        if (!negative)
            return store_inexact(magnitude);
        if (floor(exp_d) == exp_d)
            return store_inexact(fmod(exp_d, 2.0) != 0.0 ? -magnitude
                                                         : magnitude);
        return make_complex_inexact(magnitude * cos(M_PI * exp_d),
                                    magnitude * sin(M_PI * exp_d));
    }

    bool needs_complex = base_complex || exp_complex ||
                         (base_d < 0 && floor(exp_d) != exp_d);

    if (needs_complex) {
        double b_real, b_imag;
        get_complex_parts(base_arg, &b_real, &b_imag);
        double e_real, e_imag;
        get_complex_parts(exp_arg, &e_real, &e_imag);
        double complex result = cpow(complex_math_arg(b_real, b_imag),
                                     complex_math_arg(e_real, e_imag));
        return make_complex_inexact(creal(result), cimag(result));
    }

    return store_inexact(pow(base_d, exp_d));
}

static bool exact_expt_int64_exponent(unsigned exp_arg, int64_t *exp_out)
{
    if (IS_FIXNUM(exp_arg)) {
        *exp_out = FIXNUM_VALUE(exp_arg);
        return true;
    }
    if (IS_NUM(exp_arg)) {
        *exp_out = CELL_ID(exp_arg);
        return true;
    }
    return bn_to_int64(get_bignum(exp_arg), exp_out) == 0;
}

static unsigned exact_integer_expt_value(unsigned base_arg, int64_t exp_val)
{
    bool neg_exp = exp_val < 0;
    uint64_t e = neg_exp ? -(uint64_t)exp_val : (uint64_t)exp_val;

    GC_GUARD;
    unsigned result = store(1);
    unsigned base = base_arg;
    gc_protect(&result);
    gc_protect(&base);

    while (e > 0) {
        if (e & 1) {
            unsigned mul_argv[2] = {result, base};
            gc_protect(&mul_argv[0]);
            gc_protect(&mul_argv[1]);
            result = prim_mult(2, mul_argv);
            gc_unprotect(2);
            if (result == TOK_ERROR)
                return TOK_ERROR;
        }
        e >>= 1;
        if (e > 0) {
            unsigned sq_argv[2] = {base, base};
            gc_protect(&sq_argv[0]);
            gc_protect(&sq_argv[1]);
            base = prim_mult(2, sq_argv);
            gc_unprotect(2);
            if (base == TOK_ERROR)
                return TOK_ERROR;
        }
    }

    if (neg_exp) {
        unsigned one = store(1);
        gc_protect(&one);
        unsigned div_argv[2] = {one, result};
        gc_protect(&div_argv[0]);
        gc_protect(&div_argv[1]);
        return prim_div(2, div_argv);
    }

    return result;
}

static void free_bignum_pair(bignum *a, bignum *b)
{
    bn_free(a);
    bn_free(b);
}

static unsigned exact_rational_expt_result(bignum *num_power,
                                           bignum *den_power, bool neg_exp)
{
    GC_GUARD;
    unsigned result_num = store_integer(num_power);
    gc_protect(&result_num);
    unsigned result_den = store_integer(den_power);

    if (neg_exp) {
        unsigned temp = result_num;
        result_num = result_den;
        result_den = temp;
    }

    return normalize_rational_cells(result_num, result_den);
}

// MIT, and R7RS by leave, answer these exact arguments exactly: (exp 0) is 1,
// (sin 0) is 0, (log 1) is 0, and so on. Returns TOK_ERROR for no such case.
static unsigned exact_special_case(unsigned prim_id, unsigned argc,
                                   unsigned *argv)
{
    if (argc == 1) {
        switch (prim_id) {
        case PEXP:
        case PCOS:
            if (is_exact_small_integer(argv[0], 0))
                return MAKE_FIXNUM(1);
            break;
        case PSIN:
        case PTAN:
        case PLOG1P:
        case PEXPM1:
        case PASIN:
        case PATAN:
            if (is_exact_small_integer(argv[0], 0))
                return MAKE_FIXNUM(0);
            break;
        case PLOG:
        case PACOS:
            if (is_exact_small_integer(argv[0], 1))
                return MAKE_FIXNUM(0);
            break;
        default:
            break;
        }
    } else if (argc == 2 && prim_id == PATAN &&
               is_exact_small_integer(argv[0], 0)) {
        unsigned x = argv[1];
        if (!IS_COMPLEX(x) && is_exact(x)) {
            unsigned numerator = IS_RATIONAL(x) ? CELL_CAR(x) : x;
            if (!is_negative_number(numerator))
                return MAKE_FIXNUM(0);
        }
    }
    return TOK_ERROR;
}

unsigned apply_math_primitive(unsigned prim_id, unsigned argc,
                              unsigned *argv)
{
    unsigned exact_result = exact_special_case(prim_id, argc, argv);
    if (exact_result != TOK_ERROR)
        return exact_result;
    if (prim_id == PASIN || prim_id == PACOS) {
        bool is_asin = (prim_id == PASIN);
        const char *name = is_asin ? "asin" : "acos";
        return inverse_trig_value(argv[0], is_asin, name);
    }

    const rounding_func_entry *rounding_func = find_rounding_func(prim_id);
    if (rounding_func) {
        return apply_rounding(argv[0], rounding_func->mode,
                              rounding_func->name);
    }

    const unary_number_math_entry *unary_func =
        find_unary_number_math(prim_id);
    if (unary_func) {
        return apply_unary_number_math(argv[0], unary_func);
    }

    switch (prim_id) {
    case PSQRT: {
        return sqrt_value(argv[0], "sqrt");
    }
    case PEXPT: {
        // z^w = exp(w * log(z)) for complex numbers
        unsigned base_arg = argv[0];
        unsigned exp_arg = argv[1];
        if (!require_number(base_arg, "expt") ||
            !require_number(exp_arg, "expt"))
            return TOK_ERROR;

        // log(0) cannot be used to implement zero powers: multiplying its
        // infinity by a zero component produces NaN. Handle the Scheme
        // zero cases before entering either exponentiation algorithm.
        bool exact = is_exact(base_arg) && is_exact(exp_arg);
        if (is_zero_number(exp_arg))
            return exact ? store(1) : store_inexact(1.0);
        if (is_zero_number(base_arg)) {
            unsigned real_exp = IS_COMPLEX(exp_arg) ? CELL_CAR(exp_arg) : exp_arg;
            unsigned sign_value = IS_RATIONAL(real_exp) ? CELL_CAR(real_exp)
                                                        : real_exp;
            bool positive = IS_INEXACT(real_exp)
                                ? to_double(real_exp) > 0.0
                                : !is_zero_number(sign_value) &&
                                  !is_negative_number(sign_value);
            if (positive)
                return exact ? store(0) : store_inexact(0.0);
            show_error("expt: zero base requires zero exponent or positive real part");
            return TOK_ERROR;
        }

        // Exact base with exact integer exponent -> exact result
        // Covers integers, rationals, and complex with exact parts
        if (is_exact(base_arg) && IS_EXACT_INT(exp_arg)) {
            int64_t exp_val;
            if (exact_expt_int64_exponent(exp_arg, &exp_val))
                return exact_integer_expt_value(base_arg, exp_val);
            // The exponent is a bignum. Only a unit base has a representable
            // exact power; falling back to pow() would return an inexact
            // value with the wrong sign for (expt -1 odd-bignum).
            int64_t base_val;
            if (exact_int64_value(base_arg, &base_val) &&
                (base_val == 1 || base_val == -1)) {
                bignum *bn = get_bignum(exp_arg);
                bool odd = bn && bn->len > 0 && (bn->limbs[0] & 1) != 0;
                return store(base_val == -1 && odd ? -1 : 1);
            }
            show_error("expt: exponent too large for an exact result");
            return TOK_ERROR;
        }

        // Exact integer or rational base with exact rational exponent p/q
        // Try to compute exact (base^(1/q))^p if base is a perfect qth power
        if ((IS_EXACT_INT(base_arg) || IS_RATIONAL(base_arg)) &&
            IS_RATIONAL(exp_arg)) {
            int64_t exp_numer, exp_denom;
            if (!exact_int64_value(CELL_CAR(exp_arg), &exp_numer) ||
                !exact_int64_value(CELL_CDR(exp_arg), &exp_denom)) {
                goto inexact_expt;
            }

            // Only handle small roots (avoid expensive computation)
            if (exp_denom > 0 && exp_denom <= 1000) {
                bignum *num_root = NULL;
                bignum *den_root = NULL;

                if (IS_EXACT_INT(base_arg)) {
                    // Integer base - denominator is implicitly 1
                    bignum *base_bn = to_bignum(base_arg);
                    if (base_bn)
                        num_root = bn_exact_nth_root(base_bn, exp_denom);
                    bn_free(base_bn);
                    if (num_root)
                        den_root = bn_from_int(1);
                } else {
                    // Rational base - check both numerator and denominator
                    unsigned base_num = CELL_CAR(base_arg);
                    unsigned base_den = CELL_CDR(base_arg);
                    bignum *num_bn = to_bignum(base_num);
                    bignum *den_bn = to_bignum(base_den);
                    if (num_bn)
                        num_root = bn_exact_nth_root(num_bn, exp_denom);
                    if (num_root && den_bn)
                        den_root = bn_exact_nth_root(den_bn, exp_denom);
                    bn_free(num_bn);
                    bn_free(den_bn);
                }

                if (num_root && den_root) {
                    // Both are perfect qth powers
                    // Now compute (num_root/den_root)^|exp_numer|
                    bool neg_exp = exp_numer < 0;
                    uint64_t p =
                        neg_exp ? -(uint64_t)exp_numer : (uint64_t)exp_numer;

                    // Use repeated squaring: even a unit base can have an
                    // enormous numerator in its rational exponent.
                    bignum *num_power = bn_pow(num_root, p);
                    bignum *den_power = bn_pow(den_root, p);
                    if (!num_power || !den_power) {
                        free_bignum_pair(num_power, den_power);
                        free_bignum_pair(num_root, den_root);
                        show_error("expt: out of memory");
                        return TOK_ERROR;
                    }
                    free_bignum_pair(num_root, den_root);

                    return exact_rational_expt_result(num_power, den_power,
                                                      neg_exp);
                }

                free_bignum_pair(num_root, den_root);
            }
        }

    inexact_expt:;
        return inexact_expt_value(base_arg, exp_arg);
    }
    case PATAN: {
        return atan_value(argv[0], argc == 2 ? argv[1] : 0, argc == 2,
                          "atan");
    }
    case PLOG: {
        if (argc == 1)
            return log_value(argv[0], "log");
        // R7RS (log z1 z2) is the logarithm of z1 to base z2.
        GC_GUARD;
        unsigned base = argv[1];
        gc_protect(&base);
        unsigned numerator = log_value(argv[0], "log");
        if (numerator == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&numerator);
        unsigned denominator = log_value(base, "log");
        if (denominator == TOK_ERROR)
            return TOK_ERROR;
        gc_protect(&denominator);
        return binary_div(numerator, denominator);
    }
    case PLOG1P: {
        return log1p_value(argv[0], "log1p");
    }
    case PEXPM1: {
        return expm1_value(argv[0], "expm1");
    }
    case PSQRT1PM1: {
        return sqrt1pm1_value(argv[0], "sqrt1pm1");
    }
    case PLOG1PEXP: {
        return log1pexp_value(argv[0], "log1pexp");
    }
    // Random number generation (SRFI-27 style)
    case PRANDOMINTEGER: {
        return random_integer_value(argv[0], "random-integer");
    }
    case PRANDOMREAL: {
        return random_real_value();
    }
    case PRANDOMSEED: {
        return random_seed_value(argv[0], "random-seed!");
    }

    default:
        return TOK_ERROR;
    }
}
