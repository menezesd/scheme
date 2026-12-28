/**
 * @file bignum.c
 * @brief Arbitrary precision integer arithmetic
 *
 * Implements bignums for the Scheme numeric tower, supporting integers
 * larger than int64_t range.
 *
 * ## Representation
 * Bignums are stored as:
 * - sign: 0 = positive/zero, 1 = negative
 * - limbs[]: Array of 64-bit unsigned words (little-endian, least significant
 * first)
 * - len: Number of significant limbs
 * - cap: Allocated capacity
 *
 * ## Operations
 * All arithmetic operations produce new bignums; inputs are not modified.
 * The caller is responsible for freeing results with bn_free().
 *
 * ## Conversion
 * - bn_from_int: Convert int64_t to bignum
 * - bn_from_string, bn_to_string: From and to digits in some base
 * - bn_fits_int64: Is it in the range of int64_t?
 */

#include "bignum.h"
#include <ctype.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// ============================================================================
// Internal Helpers
// ============================================================================

// A zero with room for cap limbs, whose contents are undefined.
static bignum *bn_alloc(size_t cap)
{
    if (cap > SIZE_MAX / sizeof(limb_t))
        return NULL;
    bignum *b = malloc(sizeof(bignum));
    if (!b)
        return NULL;
    b->limbs = b->own;
    if (cap <= BN_OWN_LIMBS) {
        cap = BN_OWN_LIMBS;
    } else if (!(b->limbs = malloc(cap * sizeof(limb_t)))) {
        free(b);
        return NULL;
    }
    b->len = 0;
    b->cap = cap;
    b->sign = 0;
    return b;
}

static char *bn_alloc_string(size_t len)
{
    if (len == SIZE_MAX)
        return NULL;
    return malloc(len + 1);
}

static bool bn_ensure_cap(bignum *b, size_t cap)
{
    if (b->cap >= cap)
        return true;
    if (b->cap > SIZE_MAX / 2 || cap > SIZE_MAX / sizeof(limb_t))
        return false;
    size_t new_cap = b->cap * 2;
    if (new_cap < cap)
        new_cap = cap;
    if (new_cap > SIZE_MAX / sizeof(limb_t))
        return false;
    bool own = b->limbs == b->own;
    limb_t *new_limbs = realloc(own ? NULL : b->limbs, new_cap * sizeof(limb_t));
    if (!new_limbs)
        return false;
    if (own)
        memcpy(new_limbs, b->own, b->len * sizeof(limb_t));
    b->limbs = new_limbs;
    b->cap = new_cap;
    return true;
}

// Remove leading zeros
static void bn_normalize(bignum *b)
{
    while (b->len > 0 && b->limbs[b->len - 1] == 0) {
        b->len--;
    }
    if (b->len == 0) {
        b->sign = 0; // Zero is positive
    }
}

// Arithmetic on arrays of limbs, least significant limb first. The result may
// replace an operand: it then starts at the same place.

// dst = a + b, with an >= bn limbs. Returns the carry out of the last limb.
static limb_t limbs_add(limb_t *dst, const limb_t *a, size_t an,
                        const limb_t *b, size_t bn)
{
    limb_t carry = 0;
    size_t i = 0;
    for (; i < bn; i++) {
        dlimb_t sum = (dlimb_t)a[i] + b[i] + carry;
        dst[i] = (limb_t)sum;
        carry = (limb_t)(sum >> LIMB_BITS);
    }
    for (; i < an && carry; i++) {
        dst[i] = a[i] + 1;
        carry = dst[i] == 0;
    }
    if (dst != a)
        memcpy(dst + i, a + i, (an - i) * sizeof(limb_t));
    return carry;
}

// dst = a - b, with an >= bn limbs. Returns the borrow out of the last limb.
static limb_t limbs_sub(limb_t *dst, const limb_t *a, size_t an,
                        const limb_t *b, size_t bn)
{
    limb_t borrow = 0;
    size_t i = 0;
    for (; i < bn; i++) {
        dlimb_t difference = (dlimb_t)a[i] - b[i] - borrow;
        dst[i] = (limb_t)difference;
        borrow = (limb_t)(difference >> LIMB_BITS) & 1;
    }
    for (; i < an && borrow; i++) {
        borrow = a[i] == 0;
        dst[i] = a[i] - 1;
    }
    if (dst != a)
        memcpy(dst + i, a + i, (an - i) * sizeof(limb_t));
    return borrow;
}

// dst += a * m, over n limbs. Returns the limb carried out of the last.
static limb_t limbs_mul_add(limb_t *dst, const limb_t *a, size_t n, limb_t m)
{
    limb_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        dlimb_t product = (dlimb_t)a[i] * m + dst[i] + carry;
        dst[i] = (limb_t)product;
        carry = (limb_t)(product >> LIMB_BITS);
    }
    return carry;
}

// dst -= a * m, over n limbs. Returns the limb borrowed by the last.
static limb_t limbs_mul_sub(limb_t *dst, const limb_t *a, size_t n, limb_t m)
{
    limb_t borrow = 0;
    for (size_t i = 0; i < n; i++) {
        dlimb_t product = (dlimb_t)a[i] * m + borrow;
        limb_t low = (limb_t)product;
        borrow = (limb_t)(product >> LIMB_BITS) + (dst[i] < low);
        dst[i] -= low;
    }
    return borrow;
}

// Division of two limbs by one takes a divisor with its top bit set and its
// reciprocal, floor((B^2 - 1) / divisor) - B where B is one more than
// LIMB_MAX. See Moeller and Granlund, "Improved division by invariant
// integers".
static limb_t limb_reciprocal(limb_t divisor)
{
    return (limb_t)((((dlimb_t)~divisor << LIMB_BITS) | LIMB_MAX) / divisor);
}

// The quotient of high:low, where high < divisor, and its remainder.
static inline limb_t limb_divide(limb_t high, limb_t low, limb_t divisor,
                                 limb_t reciprocal, limb_t *remainder)
{
    dlimb_t product = (dlimb_t)reciprocal * high +
                      (((dlimb_t)(high + 1) << LIMB_BITS) | low);
    limb_t quotient = (limb_t)(product >> LIMB_BITS);
    limb_t rest = low - quotient * divisor;
    if (rest > (limb_t)product) {
        quotient--;
        rest += divisor;
    }
    if (__builtin_expect(rest >= divisor, 0)) {
        quotient++;
        rest -= divisor;
    }
    *remainder = rest;
    return quotient;
}

// The largest power of base that fits in a limb, and its exponent: the most
// digits one single-limb multiplication or division can handle at once.
static limb_t bn_digit_chunk(int base, int *digits)
{
    limb_t chunk = (limb_t)base;
    *digits = 1;
    while (chunk <= LIMB_MAX / (limb_t)base) {
        chunk *= (limb_t)base;
        (*digits)++;
    }
    return chunk;
}

// ============================================================================
// Creation and Destruction
// ============================================================================

bignum *bn_new(void)
{
    return bn_alloc(BN_OWN_LIMBS);
}

bignum *bn_from_int(int64_t val)
{
    bignum *b = bn_from_uint(val < 0 ? -(uint64_t)val : (uint64_t)val);
    if (b)
        b->sign = val < 0;
    return b;
}

bignum *bn_from_uint(uint64_t val)
{
    bignum *b = bn_alloc(1);
    if (!b)
        return NULL;
    b->limbs[0] = val;
    b->len = val != 0;
    return b;
}

bignum *bn_from_string(const char *str, int base)
{
    return str ? bn_from_string_len(str, strlen(str), base) : NULL;
}

bignum *bn_from_string_len(const char *str, size_t len, int base)
{
    if (!str || !len || base < 2 || base > 36)
        return NULL;

    const char *end = str + len;
    bignum *result = bn_new();
    if (!result)
        return NULL;

    int sign = 0;
    if (*str == '-') {
        sign = 1;
        str++;
    } else if (*str == '+') {
        str++;
    }

    // Gather digits a limb's worth at a time and fold each chunk into the
    // result with one in-place multiply-add, rather than one pass over the
    // result per digit.
    int chunk_digits;
    bn_digit_chunk(base, &chunk_digits);
    bool saw_digit = false;
    while (str < end) {
        limb_t chunk = 0, scale = 1;
        for (int i = 0; i < chunk_digits && str < end; i++, str++) {
            int digit;
            if (isdigit((unsigned char)*str)) {
                digit = *str - '0';
            } else if (isalpha((unsigned char)*str)) {
                digit = tolower((unsigned char)*str) - 'a' + 10;
            } else {
                bn_free(result);
                return NULL;
            }

            if (digit >= base) {
                bn_free(result);
                return NULL;
            }
            chunk = chunk * (limb_t)base + (limb_t)digit;
            scale *= (limb_t)base;
        }

        // result = result * base^(digits in chunk) + chunk
        if (!bn_mul_limb_ip_checked(result, scale) ||
            !bn_add_limb_ip_checked(result, chunk)) {
            bn_free(result);
            return NULL;
        }
        saw_digit = true;
    }
    if (!saw_digit) {
        bn_free(result);
        return NULL;
    }

    result->sign = sign;
    bn_normalize(result);
    return result;
}

bignum *bn_from_limbs(const limb_t *limbs, size_t len, int sign)
{
    bignum *b = bn_alloc(len > 0 ? len : 1);
    if (!b)
        return NULL;
    if (len > 0)
        memcpy(b->limbs, limbs, len * sizeof(limb_t));
    b->len = len;
    b->sign = sign != 0;
    bn_normalize(b);
    return b;
}

bignum *bn_copy(const bignum *a)
{
    if (!a)
        return NULL;
    bignum *b = bn_alloc(a->len > 0 ? a->len : 1);
    if (!b)
        return NULL;
    memcpy(b->limbs, a->limbs, a->len * sizeof(limb_t));
    b->len = a->len;
    b->sign = a->sign;
    return b;
}

void bn_free(bignum *a)
{
    if (a) {
        if (a->limbs != a->own)
            free(a->limbs);
        free(a);
    }
}

// ============================================================================
// Conversion
// ============================================================================

bool bn_fits_int64(const bignum *a)
{
    return a->len == 0 ||
           (a->len == 1 && a->limbs[0] <= (uint64_t)INT64_MAX + (a->sign != 0));
}

int bn_to_int64(const bignum *a, int64_t *out)
{
    if (!bn_fits_int64(a))
        return -1;
    uint64_t val = a->len ? a->limbs[0] : 0;
    if (!a->sign)
        *out = (int64_t)val;
    else if (val == (uint64_t)INT64_MAX + 1)
        *out = INT64_MIN;
    else
        *out = -(int64_t)val;
    return 0;
}

int bn_to_uint64(const bignum *a, uint64_t *out)
{
    if (a->len > 1 || (a->sign && a->len > 0))
        return -1;
    *out = a->len ? a->limbs[0] : 0;
    return 0;
}

static limb_t bn_div_limb(bignum *a, limb_t d);

// Digit-by-digit conversion for small numbers
static char *bn_to_string_simple(const bignum *a, int base)
{
    // Check for potential overflow in size calculation
    if (a->len > SIZE_MAX / LIMB_BITS) {
        return NULL;  // Number too large to convert to string
    }
    // Worst case is base 2: one digit per bit, plus sign and NUL.
    size_t max_digits = a->len * LIMB_BITS;
    if (max_digits > SIZE_MAX - 2)
        return NULL;
    char *buf = bn_alloc_string(max_digits + 1);
    if (!buf)
        return NULL;

    bignum *tmp = bn_copy(a);
    if (!tmp) {
        free(buf);
        return NULL;
    }

    // Divide in place by the largest power of base that fits in a limb, so
    // each pass over the number yields a whole chunk of digits.
    int chunk_digits;
    limb_t chunk = bn_digit_chunk(base, &chunk_digits);
    size_t pos = 0;
    while (!bn_is_zero(tmp)) {
        limb_t rem = bn_div_limb(tmp, chunk);
        // Every chunk but the most significant is zero padded to full width
        for (int i = 0; i < chunk_digits && (rem != 0 || !bn_is_zero(tmp));
             i++) {
            int digit = (int)(rem % (limb_t)base);
            rem /= (limb_t)base;
            buf[pos++] = (char)(digit < 10 ? '0' + digit : 'a' + (digit - 10));
        }
    }

    bn_free(tmp);

    // Add sign
    if (a->sign) {
        buf[pos++] = '-';
    }
    buf[pos] = '\0';

    // Reverse the string
    for (size_t i = 0; i < pos / 2; i++) {
        char t = buf[i];
        buf[i] = buf[pos - 1 - i];
        buf[pos - 1 - i] = t;
    }

    return buf;
}

// Divide-and-conquer conversion for base 10
// Split number at 10^k, convert each half recursively, concatenate
static char *bn_to_string_dc(const bignum *a, size_t num_digits)
{
    // Base case: use simple method for small numbers
    if (a->len <= 8 || num_digits <= 150) {
        return bn_to_string_simple(a, 10);
    }

    // Split at roughly half the digits
    size_t split = num_digits / 2;

    // Compute 10^split using binary exponentiation
    bignum *ten = bn_from_int(10);
    if (!ten)
        return NULL;
    bignum *divisor = bn_pow(ten, split);
    bn_free(ten);
    if (!divisor)
        return NULL;

    // Divide: a = hi * 10^split + lo
    bignum *lo = NULL;
    bignum *hi = bn_div(a, divisor, &lo);
    bn_free(divisor);
    if (!hi || !lo) {
        bn_free(hi);
        bn_free(lo);
        return NULL;
    }

    // Estimate digits in each half
    size_t hi_digits = num_digits - split;
    size_t lo_digits = split;

    // Recursively convert each half
    char *hi_str;
    if (bn_is_zero(hi)) {
        hi_str = bn_alloc_string(0);
        if (!hi_str) {
            bn_free(hi);
            bn_free(lo);
            return NULL;
        }
        hi_str[0] = '\0';
    } else {
        hi_str = bn_to_string_dc(hi, hi_digits);
    }
    bn_free(hi);
    if (!hi_str) {
        bn_free(lo);
        return NULL;
    }

    char *lo_str = bn_to_string_dc(lo, lo_digits);
    bn_free(lo);
    if (!lo_str) {
        free(hi_str);
        return NULL;
    }

    // Concatenate with zero-padding for low part
    size_t hi_len = strlen(hi_str);
    size_t lo_len = strlen(lo_str);
    size_t pad = (lo_len < split) ? split - lo_len : 0;

    if (hi_len > SIZE_MAX - pad || hi_len + pad > SIZE_MAX - lo_len ||
        hi_len + pad + lo_len == SIZE_MAX) {
        free(hi_str);
        free(lo_str);
        return NULL;
    }
    char *result = bn_alloc_string(hi_len + pad + lo_len);
    if (!result) {
        free(hi_str);
        free(lo_str);
        return NULL;
    }
    memcpy(result, hi_str, hi_len);
    memset(result + hi_len, '0', pad);
    memcpy(result + hi_len + pad, lo_str, lo_len + 1);

    free(hi_str);
    free(lo_str);

    return result;
}

char *bn_to_string(const bignum *a, int base)
{
    if (!a || base < 2 || base > 36)
        return NULL;

    if (a->len == 0) {
        char *s = bn_alloc_string(1);
        if (!s)
            return NULL;
        s[0] = '0';
        s[1] = '\0';
        return s;
    }

    // For base 10 and large numbers, use divide-and-conquer
    if (base == 10 && a->len > 8) {
        // Estimate decimal digits from the total number of significant bits.
        if (a->len > (SIZE_MAX - 1) / LIMB_BITS)
            return NULL;
        size_t bit_count = a->len * LIMB_BITS;
        double estimated_digits = (double)bit_count * 0.30103;
        if (estimated_digits > (double)(SIZE_MAX - 1))
            return NULL;
        size_t est_digits = (size_t)estimated_digits + 1;

        bignum *abs_a = bn_abs(a);
        if (!abs_a)
            return NULL;
        char *digits = bn_to_string_dc(abs_a, est_digits);
        bn_free(abs_a);
        if (!digits)
            return NULL;

        if (a->sign) {
            size_t len = strlen(digits);
            if (len > SIZE_MAX - 2) {
                free(digits);
                return NULL;
            }
            char *result = bn_alloc_string(len + 1);
            if (!result) {
                free(digits);
                return NULL;
            }
            result[0] = '-';
            memcpy(result + 1, digits, len + 1);
            free(digits);
            return result;
        }
        return digits;
    }

    // For other bases or small numbers, use simple method
    return bn_to_string_simple(a, base);
}

// ============================================================================
// Comparison
// ============================================================================

int bn_cmp_abs(const bignum *a, const bignum *b)
{
    if (a->len != b->len) {
        return a->len > b->len ? 1 : -1;
    }

    for (size_t i = a->len; i > 0; i--) {
        if (a->limbs[i - 1] != b->limbs[i - 1]) {
            return a->limbs[i - 1] > b->limbs[i - 1] ? 1 : -1;
        }
    }
    return 0;
}

int bn_cmp(const bignum *a, const bignum *b)
{
    // Handle signs
    if (a->sign != b->sign) {
        if (bn_is_zero(a) && bn_is_zero(b))
            return 0;
        return a->sign ? -1 : 1;
    }

    int cmp = bn_cmp_abs(a, b);
    return a->sign ? -cmp : cmp;
}

bool bn_is_zero(const bignum *a)
{
    return a->len == 0;
}

int bn_sign(const bignum *a)
{
    if (a->len == 0)
        return 0;
    return a->sign ? -1 : 1;
}

// ============================================================================
// Low-level Arithmetic (unsigned)
// ============================================================================

// result = |a| + |b|. It has room for one limb more than the longer of them,
// and may be one of them.
static void bn_add_abs(bignum *result, const bignum *a, const bignum *b)
{
    if (a->len < b->len) {
        const bignum *shorter = a;
        a = b;
        b = shorter;
    }
    size_t len = a->len;
    limb_t carry = limbs_add(result->limbs, a->limbs, len, b->limbs, b->len);
    if (carry)
        result->limbs[len++] = carry;
    result->len = len;
}

// result = |a| - |b|, where |a| >= |b|. It has room for as many limbs as a,
// and may be one of them.
static void bn_sub_abs(bignum *result, const bignum *a, const bignum *b)
{
    size_t len = a->len;
    limbs_sub(result->limbs, a->limbs, len, b->limbs, b->len);
    result->len = len;
    bn_normalize(result);
}

// ============================================================================
// Signed Arithmetic
// ============================================================================

// result = a + b. It has room for one limb more than the longer of them, and
// may be one of them.
static void bn_add_into(bignum *result, const bignum *a, const bignum *b)
{
    int sign = a->sign;
    if (sign == b->sign) {
        bn_add_abs(result, a, b);
    } else if (bn_cmp_abs(a, b) >= 0) {
        bn_sub_abs(result, a, b);
    } else {
        sign = b->sign;
        bn_sub_abs(result, b, a);
    }
    result->sign = result->len ? sign : 0;
}

bignum *bn_add(const bignum *a, const bignum *b)
{
    size_t len = a->len > b->len ? a->len : b->len;
    if (len == SIZE_MAX)
        return NULL;
    bignum *result = bn_alloc(len + 1);
    if (result)
        bn_add_into(result, a, b);
    return result;
}

bignum *bn_sub(const bignum *a, const bignum *b)
{
    // a - b = a + (-b). bn_add only reads its operands, so a negated view
    // of b sharing its limbs does instead of a copy.
    bignum neg_b = *b;
    neg_b.sign = !b->sign;
    return bn_add(a, &neg_b);
}

bignum *bn_neg(const bignum *a)
{
    bignum *result = bn_copy(a);
    if (!result)
        return NULL;
    if (result->len > 0) {
        result->sign = !result->sign;
    }
    return result;
}

bignum *bn_abs(const bignum *a)
{
    bignum *result = bn_copy(a);
    if (!result)
        return NULL;
    result->sign = 0;
    return result;
}

// ============================================================================
// Multiplication
// ============================================================================

// Schoolbook multiplication O(n^2)
static bignum *bn_mul_schoolbook(const bignum *a, const bignum *b)
{
    if (a->len == 0 || b->len == 0) {
        return bn_new();
    }

    if (a->len > SIZE_MAX - b->len)
        return NULL;
    size_t result_len = a->len + b->len;
    bignum *result = bn_alloc(result_len);
    if (!result)
        return NULL;
    result->len = result_len;
    memset(result->limbs, 0, b->len * sizeof(limb_t));
    for (size_t i = 0; i < a->len; i++)
        result->limbs[i + b->len] =
            limbs_mul_add(result->limbs + i, b->limbs, b->len, a->limbs[i]);

    bn_normalize(result);
    return result;
}

// Limbs [start, start + len) of |a| as a non-negative bignum, trimmed of
// leading zero limbs. The view shares a's storage: it must only be read,
// never freed or grown.
static bignum bn_limb_view(const bignum *a, size_t start, size_t len)
{
    bignum view = {.limbs = a->limbs + start, .len = len, .cap = len};
    bn_normalize(&view);
    return view;
}

// result += |src| * B^offset. The caller guarantees that the sum fits.
static void bn_add_at(bignum *result, const bignum *src, size_t offset)
{
    limb_t *dst = result->limbs + offset;
    limbs_add(dst, dst, result->len - offset, src->limbs, src->len);
}

static bignum *bn_mul_karatsuba(const bignum *a, const bignum *b);

// |a| * |b| for a at least twice as long as b: multiply b by successive
// b-sized slices of a. Splitting both operands at half of a's length would
// recurse on b's all-zero high half instead, which made such products
// several times slower than schoolbook multiplication.
static bignum *bn_mul_unbalanced(const bignum *a, const bignum *b)
{
    bignum *result = bn_alloc(a->len + b->len);
    if (!result)
        return NULL;
    result->len = a->len + b->len;
    memset(result->limbs, 0, result->len * sizeof(limb_t));
    for (size_t offset = 0; offset < a->len; offset += b->len) {
        size_t remaining = a->len - offset;
        bignum slice =
            bn_limb_view(a, offset, remaining < b->len ? remaining : b->len);
        bignum *part = bn_mul_karatsuba(&slice, b);
        if (!part) {
            bn_free(result);
            return NULL;
        }
        bn_add_at(result, part, offset);
        bn_free(part);
    }
    bn_normalize(result);
    return result;
}

// Karatsuba multiplication O(n^1.585) of |a| and |b|
static bignum *bn_mul_karatsuba(const bignum *a, const bignum *b)
{
    if (a->len < b->len) {
        const bignum *shorter = a;
        a = b;
        b = shorter;
    }
    // Base case: use schoolbook when the shorter operand is small
    if (b->len < KARATSUBA_THRESHOLD)
        return bn_mul_schoolbook(a, b);
    if (a->len > SIZE_MAX - b->len)
        return NULL;
    if (a->len >= 2 * b->len)
        return bn_mul_unbalanced(a, b);

    /*
     * The Toom-3 interpolation path is not used here: it has historically
     * produced incorrect products for some non-uniform large operands.  The
     * Karatsuba recurrence remains sub-quadratic and, unlike that path,
     * preserves exact arithmetic for every operand shape.
     */

    // Split both operands at half of the longer length. The halves are
    // views into the operands, so splitting copies nothing.
    size_t k = a->len / 2;
    bignum a0 = bn_limb_view(a, 0, k);
    bignum a1 = bn_limb_view(a, k, a->len - k);
    bignum b0 = bn_limb_view(b, 0, k);
    bignum b1 = bn_limb_view(b, k, b->len - k);

    // z0 = a0 * b0, z2 = a1 * b1, z1 = (a0 + a1) * (b0 + b1) - z0 - z2
    bignum *z0 = bn_mul_karatsuba(&a0, &b0);
    bignum *z2 = z0 ? bn_mul_karatsuba(&a1, &b1) : NULL;
    bignum *a_sum = z2 ? bn_add(&a0, &a1) : NULL;
    bignum *b_sum = a_sum ? bn_add(&b0, &b1) : NULL;
    bignum *z1 = b_sum ? bn_mul_karatsuba(a_sum, b_sum) : NULL;
    bn_free(a_sum);
    bn_free(b_sum);
    // z1 >= z0 + z2, so both subtractions happen in place
    bignum *result = z1 && bn_sub_ip_checked(z1, z0) &&
                             bn_sub_ip_checked(z1, z2)
                         ? bn_alloc(a->len + b->len)
                         : NULL;
    if (result) {
        // result = z0 + z1 * B^k + z2 * B^(2k). z0 has at most 2k limbs, so
        // z0 and z2 can be copied side by side before z1 is added across.
        result->len = a->len + b->len;
        memset(result->limbs, 0, result->len * sizeof(limb_t));
        memcpy(result->limbs, z0->limbs, z0->len * sizeof(limb_t));
        memcpy(result->limbs + 2 * k, z2->limbs, z2->len * sizeof(limb_t));
        bn_add_at(result, z1, k);
        bn_normalize(result);
    }
    bn_free(z0);
    bn_free(z1);
    bn_free(z2);
    return result;
}

bignum *bn_mul(const bignum *a, const bignum *b)
{
    bignum *result = bn_mul_karatsuba(a, b);
    if (!result)
        return NULL;
    result->sign = (a->sign != b->sign) && !bn_is_zero(result);
    return result;
}

// ============================================================================
// Division
// ============================================================================

// Leading zeros of a limb that is not zero
static unsigned clz_limb(limb_t x)
{
    return (unsigned)__builtin_clzll(x);
}

// a = |a| / d. Returns the remainder.
static limb_t bn_div_limb(bignum *a, limb_t d)
{
    if (a->len == 0)
        return 0;
    // Divide both, shifted so that the top bit of d is set.
    unsigned shift = clz_limb(d);
    d <<= shift;
    limb_t reciprocal = limb_reciprocal(d);
    limb_t rest = 0, above = a->limbs[a->len - 1];
    if (shift)
        rest = above >> (LIMB_BITS - shift);
    for (size_t i = a->len; i > 0; i--) {
        limb_t below = i > 1 ? a->limbs[i - 2] : 0;
        limb_t low = above << shift;
        if (shift)
            low |= below >> (LIMB_BITS - shift);
        a->limbs[i - 1] = limb_divide(rest, low, d, reciprocal, &rest);
        above = below;
    }
    bn_normalize(a);
    return rest >> shift;
}

size_t bn_bit_length(const bignum *a)
{
    if (bn_is_zero(a))
        return 0;
    return a->len * LIMB_BITS - clz_limb(a->limbs[a->len - 1]);
}

size_t bn_integer_length(const bignum *a)
{
    size_t bits = bn_bit_length(a);
    if (bits == 0 || bn_sign(a) >= 0)
        return bits;

    // For a negative number, count the bits in |a| - 1. Subtraction
    // reduces the bit length only when the magnitude is a power of two.
    limb_t top = a->limbs[a->len - 1];
    if ((top & (top - 1)) != 0)
        return bits;
    for (size_t i = 0; i < a->len - 1; i++) {
        if (a->limbs[i] != 0)
            return bits;
    }
    return bits - 1;
}

// The LIMB_BITS bits of |a| from bit `shift` up.
static limb_t bn_window(const bignum *a, size_t shift)
{
    size_t limb = shift / LIMB_BITS;
    unsigned offset = (unsigned)(shift % LIMB_BITS);
    limb_t bits = limb < a->len ? a->limbs[limb] >> offset : 0;
    if (offset && limb + 1 < a->len)
        bits |= a->limbs[limb + 1] << (LIMB_BITS - offset);
    return bits;
}

static double round_significand(uint64_t bits, unsigned discarded,
                                bool sticky, int exponent)
{
    uint64_t significand = bits >> discarded;
    if (discarded) {
        uint64_t halfway = UINT64_C(1) << (discarded - 1);
        uint64_t rest = bits & ((halfway << 1) - 1);
        if (rest > halfway ||
            (rest == halfway && (sticky || (significand & 1))))
            significand++;
    }
    return scalbn((double)significand, exponent);
}

double bn_to_double_with_sticky(const bignum *a, bool fractional_sticky)
{
    size_t length = bn_bit_length(a);
    if (length == 0)
        return 0.0;
    if (length > DBL_MAX_EXP)
        return a->sign ? -HUGE_VAL : HUGE_VAL;

    size_t drop = length > DBL_MANT_DIG + 1 ? length - DBL_MANT_DIG - 1 : 0;
    size_t first = drop / LIMB_BITS;
    unsigned offset = (unsigned)(drop % LIMB_BITS);
    uint64_t bits = bn_window(a, drop);

    bool sticky = fractional_sticky ||
                  (a->limbs[first] & ((UINT64_C(1) << offset) - 1)) != 0;
    // The low bits matter only when the guard bit is set at an exact tie.
    unsigned guard = length > DBL_MANT_DIG;
    if (guard && (bits & 3) == 1)
        for (size_t i = first; i > 0 && !sticky; i--)
            sticky = a->limbs[i - 1] != 0;

    double result = round_significand(bits, guard, sticky, (int)drop + (int)guard);
    return a->sign ? -result : result;
}

double bn_to_double(const bignum *a)
{
    return bn_to_double_with_sticky(a, false);
}

bool bn_ratio_to_double(const bignum *a, const bignum *b, double *out)
{
    size_t a_bits = bn_bit_length(a);
    size_t b_bits = bn_bit_length(b);
    if (b_bits == 0)
        return false;
    if (a_bits <= DBL_MANT_DIG && b_bits <= DBL_MANT_DIG) {
        *out = bn_to_double(a) / bn_to_double(b);
        return true;
    }

    const int min_exponent = DBL_MIN_EXP - DBL_MANT_DIG;
    bool negative = a->sign != b->sign;
    size_t difference = a_bits >= b_bits ? a_bits - b_bits : b_bits - a_bits;
    if (a_bits >= b_bits && difference > DBL_MAX_EXP) {
        *out = negative ? -HUGE_VAL : HUGE_VAL;
        return true;
    }
    if (a_bits < b_bits && difference > (size_t)(-min_exponent + 1)) {
        *out = negative ? -0.0 : 0.0;
        return true;
    }

    // The bit lengths bound the true binary exponent to two possibilities.
    // Divide at the finer scale with one extra bit for rounding. The quotient
    // indicates whether one or two bits must be discarded, and any remainder
    // makes an apparent halfway case strictly greater than halfway.
    int exponent = a_bits >= b_bits ? (int)difference : -(int)difference;
    int unit = exponent - DBL_MANT_DIG;
    if (unit < min_exponent)
        unit = min_exponent;
    int shift = 1 - unit;
    bignum *scaled = shift >= 0 ? bn_lshift(a, (size_t)shift)
                                : bn_lshift(b, (size_t)-shift);
    if (!scaled)
        return false;
    bignum *remainder = NULL;
    bignum *quotient = shift >= 0 ? bn_div(scaled, b, &remainder)
                                  : bn_div(a, scaled, &remainder);
    bn_free(scaled);
    if (!quotient) {
        bn_free(remainder);
        return false;
    }
    quotient->sign = 0;
    uint64_t bits;
    bool fits = bn_to_uint64(quotient, &bits) == 0;
    bool sticky = !bn_is_zero(remainder);
    bn_free(quotient);
    bn_free(remainder);
    if (!fits)
        return false;

    unsigned discarded = bits >= (UINT64_C(1) << (DBL_MANT_DIG + 1)) ? 2 : 1;
    double result = round_significand(bits, discarded, sticky,
                                      unit + (int)discarded - 1);
    *out = negative ? -result : result;
    return true;
}

// Long division using Knuth's Algorithm D
// This is O(n*m) where n is dividend length and m is divisor length
bignum *bn_div(const bignum *a, const bignum *b, bignum **remainder)
{
    if (remainder)
        *remainder = NULL;

    if (bn_is_zero(b)) {
        // Division by zero is an error; callers must pre-check. Returning
        // a dummy zero quotient hid the failure from direct bn_div users.
        return NULL;
    }

    int result_sign = (a->sign != b->sign);

    // The magnitudes are read directly: every path below either copies the
    // operand limbs it modifies or sets the signs of its results explicitly.
    if (bn_cmp_abs(a, b) < 0) {
        // |a| < |b|, quotient is 0
        if (remainder) {
            *remainder = bn_copy(a);
            if (!*remainder)
                return NULL;
        }
        return bn_new();
    }

    if (b->len == 1) {
        // Single-limb divisor - use fast path
        bignum *quot = bn_copy(a);
        if (!quot)
            return NULL;
        limb_t rem = bn_div_limb(quot, b->limbs[0]);
        quot->sign = result_sign && !bn_is_zero(quot);
        if (remainder) {
            *remainder = bn_from_uint(rem);
            if (!*remainder) {
                bn_free(quot);
                return NULL;
            }
            (*remainder)->sign = a->sign && rem != 0;
        }
        return quot;
    }

    // Knuth's Algorithm D
    size_t n = b->len;
    size_t m = a->len - n;

    // D1: Normalize - shift so divisor's top bit is set
    unsigned shift = clz_limb(b->limbs[n - 1]);

    // Shift both dividend and divisor left by 'shift' bits
    bignum *u = bn_lshift(a, shift);
    bignum *v = bn_lshift(b, shift);
    // Ensure u has m+n+1 limbs (may need extra limb from shift)
    if (!u || !v || a->len == SIZE_MAX || !bn_ensure_cap(u, m + n + 1)) {
        bn_free(u);
        bn_free(v);
        return NULL;
    }
    while (u->len < m + n + 1) {
        u->limbs[u->len++] = 0;
    }

    // Allocate quotient
    bignum *q = bn_alloc(m + 1);
    if (!q) {
        bn_free(u);
        bn_free(v);
        return NULL;
    }
    q->len = m + 1;

    // The two most significant limbs of the divisor
    limb_t v_n1 = v->limbs[n - 1], v_n2 = v->limbs[n - 2];
    limb_t reciprocal = limb_reciprocal(v_n1);

    // D2-D7: Main loop - compute each quotient digit
    for (size_t j = m + 1; j > 0; j--) {
        limb_t *digits = u->limbs + (j - 1);

        // D3: Estimate the quotient digit from the top two limbs of each,
        // which makes it at most one too large
        limb_t top = digits[n], qhat, rest;
        dlimb_t rhat;
        if (top >= v_n1) {
            qhat = LIMB_MAX;
            rhat = (dlimb_t)digits[n - 1] + v_n1;
        } else {
            qhat = limb_divide(top, digits[n - 1], v_n1, reciprocal, &rest);
            rhat = rest;
        }
        while (rhat <= LIMB_MAX &&
               (dlimb_t)qhat * v_n2 >
                   ((rhat << LIMB_BITS) | digits[n - 2])) {
            qhat--;
            rhat += v_n1;
        }

        // D4: Multiply and subtract
        limb_t borrow = limbs_mul_sub(digits, v->limbs, n, qhat);
        digits[n] = top - borrow;
        if (top < borrow) {
            // D6: It was too large: add back
            qhat--;
            digits[n] += limbs_add(digits, digits, n, v->limbs, n);
        }

        // D5: Store quotient digit
        q->limbs[j - 1] = qhat;
    }

    // D8: Unnormalize remainder
    bn_normalize(q);
    q->sign = result_sign && !bn_is_zero(q);

    if (remainder) {
        // Shift remainder right to undo normalization
        bignum *rem = bn_rshift(u, shift);
        if (!rem) {
            bn_free(q);
            bn_free(u);
            bn_free(v);
            return NULL;
        }
        rem->sign = a->sign && !bn_is_zero(rem);
        *remainder = rem;
    }

    bn_free(u);
    bn_free(v);

    return q;
}

bignum *bn_mod(const bignum *a, const bignum *b)
{
    bignum *rem = NULL;
    bignum *quot = bn_div(a, b, &rem);
    bn_free(quot);
    return rem;
}

// ============================================================================
// Bit Shifting
// ============================================================================

bignum *bn_lshift(const bignum *a, size_t bits)
{
    if (bn_is_zero(a) || bits == 0)
        return bn_copy(a);

    size_t limb_shift = bits / LIMB_BITS;
    size_t bit_shift = bits % LIMB_BITS;

    if (a->len > SIZE_MAX - 1 || limb_shift > SIZE_MAX - a->len - 1)
        return NULL;
    size_t new_len = a->len + limb_shift + 1;
    bignum *result = bn_alloc(new_len);
    if (!result)
        return NULL;

    result->sign = a->sign;

    // Shift by whole limbs
    memset(result->limbs, 0, limb_shift * sizeof(limb_t));

    // Shift remaining bits
    limb_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        dlimb_t val = ((dlimb_t)a->limbs[i] << bit_shift) | carry;
        result->limbs[i + limb_shift] = (limb_t)val;
        carry = (limb_t)(val >> LIMB_BITS);
    }
    result->limbs[a->len + limb_shift] = carry;

    result->len = new_len;
    bn_normalize(result);
    return result;
}

bignum *bn_rshift(const bignum *a, size_t bits)
{
    if (bn_is_zero(a))
        return bn_new();

    size_t limb_shift = bits / LIMB_BITS;
    size_t bit_shift = bits % LIMB_BITS;

    if (limb_shift >= a->len)
        return bn_new();

    size_t new_len = a->len - limb_shift;
    bignum *result = bn_alloc(new_len);
    if (!result)
        return NULL;

    result->sign = a->sign;

    for (size_t i = 0; i < new_len; i++) {
        result->limbs[i] = a->limbs[i + limb_shift] >> bit_shift;
        if (bit_shift > 0 && i + limb_shift + 1 < a->len) {
            result->limbs[i] |= a->limbs[i + limb_shift + 1]
                                << (LIMB_BITS - bit_shift);
        }
    }

    result->len = new_len;
    bn_normalize(result);
    return result;
}

bignum *bn_arshift(const bignum *a, size_t bits)
{
    if (!a)
        return NULL;
    if (!a->sign || bits == 0)
        return bn_rshift(a, bits);

    // Arithmetic right shift of a negative value is floor(a / 2^bits),
    // i.e. the negation of the rounded-up magnitude quotient.
    bignum *magnitude = bn_abs(a);
    if (!magnitude)
        return NULL;
    bool has_remainder = false;
    size_t limb_shift = bits / LIMB_BITS;
    size_t bit_shift = bits % LIMB_BITS;
    if (limb_shift >= magnitude->len) {
        has_remainder = !bn_is_zero(magnitude);
    } else {
        for (size_t i = 0; i < limb_shift; i++) {
            if (magnitude->limbs[i] != 0) {
                has_remainder = true;
                break;
            }
        }
        if (!has_remainder && bit_shift > 0) {
            limb_t mask = ((limb_t)1 << bit_shift) - 1;
            has_remainder = (magnitude->limbs[limb_shift] & mask) != 0;
        }
    }

    bignum *result = bn_rshift(magnitude, bits);
    bn_free(magnitude);
    if (!result)
        return NULL;
    if (has_remainder && !bn_add_limb_ip_checked(result, 1)) {
        bn_free(result);
        return NULL;
    }
    if (!bn_is_zero(result))
        result->sign = 1;
    return result;
}

static bool bn_to_twos_complement(const bignum *value, limb_t *digits,
                                  size_t width)
{
    if (!value || !digits || width == 0 || value->len > width)
        return false;
    memset(digits, 0, width * sizeof(limb_t));
    if (value->len > 0)
        memcpy(digits, value->limbs, value->len * sizeof(limb_t));
    if (!value->sign)
        return true;

    for (size_t i = 0; i < width; i++)
        digits[i] = ~digits[i];
    dlimb_t carry = 1;
    for (size_t i = 0; i < width && carry; i++) {
        dlimb_t sum = (dlimb_t)digits[i] + carry;
        digits[i] = (limb_t)sum;
        carry = sum >> LIMB_BITS;
    }
    return carry == 0;
}

static bignum *bn_from_twos_complement(limb_t *digits, size_t width)
{
    if (!digits || width == 0)
        return NULL;
    bool negative = (digits[width - 1] & ((limb_t)1 << (LIMB_BITS - 1))) != 0;
    if (negative) {
        for (size_t i = 0; i < width; i++)
            digits[i] = ~digits[i];
        dlimb_t carry = 1;
        for (size_t i = 0; i < width && carry; i++) {
            dlimb_t sum = (dlimb_t)digits[i] + carry;
            digits[i] = (limb_t)sum;
            carry = sum >> LIMB_BITS;
        }
    }

    bignum *result = bn_alloc(width);
    if (!result)
        return NULL;
    memcpy(result->limbs, digits, width * sizeof(limb_t));
    result->len = width;
    result->sign = negative ? 1 : 0;
    bn_normalize(result);
    return result;
}

static bignum *bn_bitwise_with_width(const bignum *a, const bignum *b,
                                     int op, size_t width)
{
    if (width == 0 || width > SIZE_MAX / sizeof(limb_t))
        return NULL;
    limb_t *ad = calloc(width, sizeof(limb_t));
    limb_t *bd = calloc(width, sizeof(limb_t));
    if (!ad || !bd) {
        free(ad);
        free(bd);
        return NULL;
    }
    bool ok = bn_to_twos_complement(a, ad, width) &&
              bn_to_twos_complement(b, bd, width);
    if (!ok) {
        free(ad);
        free(bd);
        return NULL;
    }
    for (size_t i = 0; i < width; i++) {
        if (op == 0)
            ad[i] &= bd[i];
        else if (op == 1)
            ad[i] |= bd[i];
        else if (op == 2)
            ad[i] ^= bd[i];
        else {
            free(ad);
            free(bd);
            return NULL;
        }
    }
    free(bd);
    bignum *result = bn_from_twos_complement(ad, width);
    free(ad);
    return result;
}

bignum *bn_bitwise(const bignum *a, const bignum *b, int op)
{
    if (!a || !b || a->len == SIZE_MAX || b->len == SIZE_MAX)
        return NULL;
    size_t width = a->len > b->len ? a->len : b->len;
    if (width == SIZE_MAX)
        return NULL;
    return bn_bitwise_with_width(a, b, op, width + 1);
}

bignum *bn_bitwise_not(const bignum *a)
{
    if (!a || a->len == SIZE_MAX)
        return NULL;
    size_t width = a->len + 1;
    if (width == 0)
        return NULL;
    limb_t *digits = calloc(width, sizeof(limb_t));
    if (!digits)
        return NULL;
    if (!bn_to_twos_complement(a, digits, width)) {
        free(digits);
        return NULL;
    }
    for (size_t i = 0; i < width; i++)
        digits[i] = ~digits[i];
    bignum *result = bn_from_twos_complement(digits, width);
    free(digits);
    return result;
}

// ============================================================================
// Other Operations
// ============================================================================

// One Euclid step on (x, y), x >= y > 0, replacing them with (y, x mod y).
static bool bn_gcd_mod_step(bignum **xp, bignum **yp)
{
    bignum *rem = bn_mod(*xp, *yp);
    if (!rem)
        return false;
    bn_free(*xp);
    *xp = *yp;
    *yp = rem;
    return true;
}

// One step of Lehmer's algorithm on x >= y > 0 with x longer than one
// limb: the leading 62 bits of both numbers decide a run of Euclid
// quotients (Collins' condition: the quotient must agree at both extremes
// of the uncertainty), which is then applied to the full numbers as a single
// linear combination. Falls back to an ordinary division step when no
// quotient could be decided or anything looks inconsistent.
static bool bn_gcd_step(bignum **xp, bignum **yp)
{
    bignum *x = *xp, *y = *yp;
    size_t shift = bn_bit_length(x) - 62;
    // The bits of x end there, so those of y, which is no larger, do too.
    int64_t xh = (int64_t)bn_window(x, shift);
    int64_t yh = (int64_t)bn_window(y, shift);
    int64_t A = 1, B = 0, C = 0, D = 1;
    while (yh + C != 0 && yh + D != 0) {
        int64_t q = (xh + A) / (yh + C);
        if (q != (xh + B) / (yh + D))
            break;
        __int128 t1 = (__int128)A - (__int128)q * C;
        __int128 t2 = (__int128)B - (__int128)q * D;
        __int128 t3 = (__int128)xh - (__int128)q * yh;
        A = C;
        C = (int64_t)t1;
        B = D;
        D = (int64_t)t2;
        xh = yh;
        yh = (int64_t)t3;
    }
    if (B == 0)
        return bn_gcd_mod_step(xp, yp);

    size_t n = x->len;
    limb_t *nx = malloc(2 * n * sizeof(limb_t));
    if (!nx)
        return false;
    limb_t *ny = nx + n;
    __int128 c1 = 0, c2 = 0;
    for (size_t i = 0; i < n; i++) {
        __int128 xi = x->limbs[i];
        __int128 yi = i < y->len ? y->limbs[i] : 0;
        c1 += A * xi + B * yi;
        c2 += C * xi + D * yi;
        nx[i] = (limb_t)(unsigned __int128)c1;
        ny[i] = (limb_t)(unsigned __int128)c2;
        c1 >>= LIMB_BITS;
        c2 >>= LIMB_BITS;
    }
    bool consistent = c1 == 0 && c2 == 0;
    bignum *newx = consistent ? bn_from_limbs(nx, n, 0) : NULL;
    bignum *newy = consistent ? bn_from_limbs(ny, n, 0) : NULL;
    free(nx);
    if (!newx || !newy || bn_cmp_abs(newx, newy) < 0) {
        bn_free(newx);
        bn_free(newy);
        return bn_gcd_mod_step(xp, yp);
    }
    bn_free(x);
    bn_free(y);
    *xp = newx;
    *yp = newy;
    return true;
}

bignum *bn_gcd(const bignum *a, const bignum *b)
{
    bignum *x = bn_abs(a);
    bignum *y = bn_abs(b);
    if (!x || !y) {
        bn_free(x);
        bn_free(y);
        return NULL;
    }
    if (bn_cmp_abs(x, y) < 0) {
        bignum *t = x;
        x = y;
        y = t;
    }

    while (!bn_is_zero(y)) {
        if (y->len == 1) {
            // One remainder suffices to finish in machine words. Both
            // operands are private copies, so reuse y for the result.
            limb_t d = y->limbs[0];
            limb_t n = x->len == 1 ? x->limbs[0] : bn_div_limb(x, d);
            y->limbs[0] = limb_gcd(d, n);
            bn_free(x);
            return y;
        }
        if (!bn_gcd_step(&x, &y)) {
            bn_free(x);
            bn_free(y);
            return NULL;
        }
    }

    bn_free(y);
    return x;
}

bignum *bn_pow(const bignum *base, uint64_t exp)
{
    if (exp == 0)
        return bn_from_int(1);

    bignum *result = bn_from_int(1);
    bignum *b = bn_copy(base);
    if (!result || !b) {
        bn_free(result);
        bn_free(b);
        return NULL;
    }

    while (exp > 0) {
        if (exp & 1) {
            bignum *tmp = bn_mul(result, b);
            bn_free(result);
            result = tmp;
            if (!result) {
                bn_free(b);
                return NULL;
            }
        }
        exp >>= 1;
        if (exp > 0) {
            bignum *tmp = bn_mul(b, b);
            bn_free(b);
            b = tmp;
            if (!b) {
                bn_free(result);
                return NULL;
            }
        }
    }

    bn_free(b);
    return result;
}

// ============================================================================
// In-place Operations
// ============================================================================

bool bn_add_ip_checked(bignum *a, const bignum *b)
{
    size_t len = a->len > b->len ? a->len : b->len;
    if (len == SIZE_MAX || !bn_ensure_cap(a, len + 1))
        return false;
    bn_add_into(a, a, b);
    return true;
}

bool bn_sub_ip_checked(bignum *a, const bignum *b)
{
    // a - b = a + (-b)
    bignum neg_b = *b;
    neg_b.sign = !b->sign;
    return bn_add_ip_checked(a, &neg_b);
}

// In-place multiplication by a single limb
bool bn_mul_limb_ip_checked(bignum *a, limb_t b)
{
    if (b == 0) {
        a->len = 0;
        a->sign = 0;
        return true;
    }
    if (b == 1 || a->len == 0) {
        return true;
    }

    if (a->len == SIZE_MAX || !bn_ensure_cap(a, a->len + 1))
        return false;

    limb_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        dlimb_t prod = (dlimb_t)a->limbs[i] * b + carry;
        a->limbs[i] = (limb_t)prod;
        carry = (limb_t)(prod >> LIMB_BITS);
    }
    if (carry)
        a->limbs[a->len++] = carry;
    return true;
}

// In-place add a single limb
bool bn_add_limb_ip_checked(bignum *a, limb_t b)
{
    const bignum operand = {.limbs = &b, .len = b != 0, .cap = 1};
    return bn_add_ip_checked(a, &operand);
}

// In-place negate
void bn_neg_ip(bignum *a)
{
    if (a->len > 0) {
        a->sign = !a->sign;
    }
}
