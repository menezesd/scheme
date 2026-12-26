/**
 * @file prim_list.c
 * @brief List operations (append, reverse, cxr, member/assoc, list-tail)
 *
 * Besides append and reverse below, this file holds the car/cdr compositions
 * (caar ... cddddr), memq/memv/member, assq/assv/assoc and list-tail/list-ref.
 * Those were Scheme procedures in stdlib.scm, and on the hot paths of most
 * list code a full procedure call (or a Scheme loop per element) cost far
 * more than the work itself. None of them allocates.
 *
 * Implements standard Scheme list operations:
 *
 * ## append
 * (append list1 list2 ... listN) -> concatenated list
 * - Copies the spine of all lists except the last
 * - Last argument can be any object (result may be improper list)
 * - Shares structure with the last argument (no copy)
 *
 * ## reverse
 * (reverse list) -> reversed copy
 * - Creates a new list with elements in reverse order
 * - Does not modify the original list
 *
 * Both operations are GC-safe: all local variables are protected
 * across allocations using gc_protect/gc_unprotect.
 */

#include "prim_internal.h"
#include "primitives.h"

unsigned prim_append(unsigned argc, unsigned *argv)
{
    if (argc == 0)
        return 0;
    if (argc == 1)
        return argv[0];
    GC_GUARD;
    // Any list argument may be moved while the copied spines are allocated.
    // Root the complete argument vector before the first allocation so both
    // the current and not-yet-processed lists remain valid.
    for (unsigned i = 0; i < argc; i++)
        gc_protect(&argv[i]);
    unsigned result = 0, tail = 0;
    gc_protect(&result);
    gc_protect(&tail);

    for (unsigned i = 0; i + 1 < argc; i++) {
        if (!list_append_copy(&result, &tail, argv[i], "append"))
            return TOK_ERROR;
    }

    unsigned last = argv[argc - 1];
    if (tail) {
        cell_set_cdr(tail, last);
    }
    return result ? result : last;
}

// Like append, but consume its arguments from a list without expanding them
// onto the VM stack. The final element remains shared and may be any object.
unsigned prim_concatenate(unsigned lists)
{
    unsigned count;
    if (!list_length_checked(lists, &count, "concatenate"))
        return TOK_ERROR;
    if (!count)
        return 0;
    GC_GUARD;
    unsigned result = 0, tail = 0;
    gc_protect(&lists);
    gc_protect(&result);
    gc_protect(&tail);
    while (--count) {
        if (!list_append_copy(&result, &tail, car(lists), "append"))
            return TOK_ERROR;
        lists = cdr(lists);
    }
    unsigned last = car(lists);
    if (tail)
        cell_set_cdr(tail, last);
    return result ? result : last;
}

unsigned prim_reverse(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    return list_reverse_copy(argv[0]);
}

// (%sort-fixnums list descending?): the list sorted by < (or >), when it is a
// proper list of integers in fixnum range; #f otherwise, so the caller falls
// back to the general merge sort. Boxed and immediate integers compare by
// value, so equal keys are indistinguishable and stability is moot.
static int fixnum_cmp_asc(const void *a, const void *b)
{
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static int fixnum_cmp_desc(const void *a, const void *b)
{
    return fixnum_cmp_asc(b, a);
}

// Four stable byte passes alternate between the result and scratch space.
// Flip the payload sign bit for unsigned ordering, and invert the digits
// for descending order. The elements themselves stay tagged throughout.
static void radix_sort_fixnums(unsigned *data, unsigned *scratch, unsigned n,
                               bool descending)
{
    unsigned mask = MAKE_FIXNUM(FIXNUM_MIN) ^ (descending ? ~0u : 0u);
    for (unsigned shift = 0; shift < 32; shift += 8) {
        unsigned offsets[256] = {0};
        for (unsigned i = 0; i < n; i++)
            offsets[((data[i] ^ mask) >> shift) & 255u]++;
        unsigned pos = 0;
        for (unsigned i = 0; i < 256; i++) {
            unsigned count = offsets[i];
            offsets[i] = pos;
            pos += count;
        }
        for (unsigned i = 0; i < n; i++) {
            unsigned digit = ((data[i] ^ mask) >> shift) & 255u;
            scratch[offsets[digit]++] = data[i];
        }
        unsigned *tmp = data;
        data = scratch;
        scratch = tmp;
    }
}

// The private sort primitives also accept vectors. Build the result
// directly, without allocating a list spine or changing the input.
static unsigned sort_fixnum_vector(unsigned vec, bool descending)
{
    if (!vector_data_well_formed(GET_VECTOR_PTR(vec)))
        return CELL_ATOM_FALSE;
    unsigned n = vector_len(vec);
    if (!n)
        return alloc_vector(0);
    int32_t *keys = malloc((size_t)n * sizeof(*keys));
    if (!keys)
        return CELL_ATOM_FALSE;
    const unsigned *data = vector_data_ptr(vec);
    for (unsigned i = 0; i < n; i++) {
        int64_t value;
        if (!exact_int64_value(data[i], &value) || !FITS_FIXNUM(value)) {
            free(keys);
            return CELL_ATOM_FALSE;
        }
        keys[i] = (int32_t)value;
    }
    unsigned result = alloc_vector(n);
    if (result != TOK_ERROR) {
        unsigned *out = vector_data_ptr(result);
        // For small inputs avoid the fixed cost of the counting tables.
        if (n < 256)
            qsort(keys, n, sizeof(*keys), descending ? fixnum_cmp_desc : fixnum_cmp_asc);
        for (unsigned i = 0; i < n; i++)
            out[i] = MAKE_FIXNUM(keys[i]);
        if (n >= 256)
            radix_sort_fixnums(out, (unsigned *)keys, n, descending);
    }
    free(keys);
    return result;
}

unsigned prim_sort_fixnums(unsigned argc, unsigned *argv)
{
    (void)argc;
    if (IS_VECTOR(argv[0]))
        return sort_fixnum_vector(argv[0], argv[1] != CELL_ATOM_FALSE);
    unsigned count = 0;
    // Brent's cycle check shares the validation traversal and uses no
    // allocation; malformed and cyclic inputs both take the fallback.
    unsigned checkpoint = argv[0];
    for (unsigned p = argv[0]; p;) {
        int64_t value;
        if (!IS_PAIR(p) || !exact_int64_value(car(p), &value) ||
            !FITS_FIXNUM(value) || ++count > 100000000u)
            return CELL_ATOM_FALSE;
        p = cdr(p);
        if (p == checkpoint)
            return CELL_ATOM_FALSE;
        if (list_checkpoint_due(count))
            checkpoint = p;
    }
    if (count == 0)
        return 0;
    int32_t *keys = malloc(count * sizeof(int32_t));
    if (!keys)
        return CELL_ATOM_FALSE;
    unsigned i = 0;
    for (unsigned p = argv[0]; p; p = cdr(p)) {
        int64_t value;
        // The first pass validated every value; no Scheme allocation occurs
        // between the two passes, so the list cannot move or change here.
        if (!exact_int64_value(car(p), &value)) {
            free(keys);
            return CELL_ATOM_FALSE;
        }
        keys[i++] = (int32_t)value;
    }
    bool descending = argv[1] != CELL_ATOM_FALSE;
    qsort(keys, count, sizeof(int32_t),
          descending ? fixnum_cmp_desc : fixnum_cmp_asc);
    unsigned result = list_from_fixnums(keys, count);
    free(keys);
    return result;
}

// (%sort-strings list descending?): a fresh list of the strings in list,
// stably sorted by string<? (or string>?), when list is a proper list of
// strings; #f otherwise, so the caller falls back to the general merge sort.
// string<? compares the UTF-8 bytes with strcmp, which orders by code point;
// the sort uses the same comparison. Unlike fixnums, equal strings are
// distinguishable, so the merge takes from the right run only when its head
// is strictly less, as the Scheme merge sort does.
typedef struct {
    const char *text;
    unsigned cell;
    uint32_t prefix;
} string_sort_entry;

// Cache the first four bytes in lexical order. Only tied prefixes need
// another visit to the string buffers during the merge.
static uint32_t string_sort_prefix(const char *s)
{
    uint32_t prefix = 0;
    for (unsigned i = 0; i < 4 && s[i]; i++)
        prefix |= (uint32_t)(unsigned char)s[i] << (24 - 8 * i);
    return prefix;
}

static bool string_entry_before(const string_sort_entry *a,
                                const string_sort_entry *b, bool descending)
{
    if (a->prefix != b->prefix)
        return descending ? a->prefix > b->prefix : a->prefix < b->prefix;
    int cmp = strcmp(a->text, b->text);
    return descending ? cmp > 0 : cmp < 0;
}

static void merge_sort_strings(string_sort_entry *items,
                               string_sort_entry *scratch, size_t n,
                               bool descending)
{
    if (n < 2)
        return;
    size_t half = n / 2;
    merge_sort_strings(items, scratch, half, descending);
    merge_sort_strings(items + half, scratch, n - half, descending);
    if (!string_entry_before(&items[half], &items[half - 1], descending))
        return;

    // Save only the left run. Until it runs out, the write position stays
    // strictly before the unread right run. Ties always take the left entry.
    memcpy(scratch, items, half * sizeof(*items));
    size_t left = 0, right = half, out = 0;
    while (left < half && right < n) {
        if (string_entry_before(&items[right], &scratch[left], descending))
            items[out++] = items[right++];
        else
            items[out++] = scratch[left++];
    }
    if (left < half)
        memcpy(items + out, scratch + left, (half - left) * sizeof(*items));
}

static const char *sortable_string_text(unsigned value)
{
    if (!IS_STRING(value))
        return NULL;
    const char *s = GET_STRING_PTR(value);
    if (!s || (!string_cell_is_view(value) && !string_is_registered(s)))
        return NULL;
    return s;
}

static unsigned sort_string_vector(unsigned vec, bool descending)
{
    if (!vector_data_well_formed(GET_VECTOR_PTR(vec)))
        return CELL_ATOM_FALSE;
    unsigned n = vector_len(vec);
    if (n > 100000000u)
        return CELL_ATOM_FALSE;
    // Copy before gathering pointers. No Scheme allocation during the merge.
    unsigned result = make_vector_slice(vec, 0, n);
    if (result == TOK_ERROR || !n)
        return result;
    string_sort_entry *items = checked_malloc_array(n + n / 2, sizeof(*items));
    if (!items)
        return CELL_ATOM_FALSE;
    unsigned *data = vector_data_ptr(result);
    for (unsigned i = 0; i < n; i++) {
        items[i].cell = data[i];
        items[i].text = sortable_string_text(data[i]);
        if (!items[i].text) {
            free(items);
            return CELL_ATOM_FALSE;
        }
        items[i].prefix = string_sort_prefix(items[i].text);
    }
    merge_sort_strings(items, items + n, n, descending);
    for (unsigned i = 0; i < n; i++)
        vector_set_elem(result, i, items[i].cell);
    free(items);
    return result;
}

unsigned prim_sort_strings(unsigned argc, unsigned *argv)
{
    (void)argc;
    unsigned list = argv[0];
    bool descending = argv[1] != CELL_ATOM_FALSE;
    if (IS_VECTOR(list))
        return sort_string_vector(list, descending);
    unsigned count = 0, checkpoint = list;
    for (unsigned p = list; p;) {
        if (!IS_PAIR(p) || !sortable_string_text(car(p)) ||
            ++count > 100000000u)
            return CELL_ATOM_FALSE;
        p = cdr(p);
        if (p == checkpoint)
            return CELL_ATOM_FALSE;
        if (list_checkpoint_due(count))
            checkpoint = p;
    }
    if (count == 0)
        return 0;
    string_sort_entry *items = checked_malloc_array(count + count / 2, sizeof(*items));
    if (!items)
        return CELL_ATOM_FALSE;

    // Build the result's spine first: once it exists nothing allocates, so
    // the cells and text pointers gathered below stay valid while sorting.
    GC_GUARD;
    gc_protect(&list);
    unsigned result = 0;
    gc_protect(&result);
    for (unsigned i = 0; i < count; i++)
        result = alloc_cons(0, result);

    unsigned i = 0;
    for (unsigned p = list; p; p = cdr(p), i++) {
        items[i].cell = car(p);
        items[i].text = GET_STRING_PTR(items[i].cell);
        items[i].prefix = string_sort_prefix(items[i].text);
    }
    merge_sort_strings(items, items + count, count, descending);
    i = 0;
    for (unsigned p = result; p; p = cdr(p), i++)
        cell_set_car(p, items[i].cell);
    free(items);
    return result;
}

// (%iota-fixnums count start step): the list start, start+step, ... when
// the arguments and every element fit fixnums; #f otherwise, so the caller
// falls back to the general iota. Procedure arguments may be boxed integers.
unsigned prim_iota_fixnums(unsigned argc, unsigned *argv)
{
    (void)argc;
    int64_t count, start, step;
    if (!exact_int64_value(argv[0], &count) ||
        !exact_int64_value(argv[1], &start) ||
        !exact_int64_value(argv[2], &step) ||
        !FITS_FIXNUM(start) || !FITS_FIXNUM(step))
        return CELL_ATOM_FALSE;
    if (count < 0 || count > 50000000)
        return CELL_ATOM_FALSE;
    if (count == 0)
        return 0;
    int64_t last = start + (count - 1) * step;
    const int64_t lim = (int64_t)1 << 30;
    if (start < -lim || start >= lim || last < -lim || last >= lim)
        return CELL_ATOM_FALSE;
    return list_from_fixnum_progression(last, step, (unsigned)count);
}

// ============================================================================
// c[ad]{2,4}r
// ============================================================================

static const char *const cxr_names[] = {
    "caar",   "cadr",   "cdar",   "cddr",   "caaar",  "caadr",  "cadar",
    "caddr",  "cdaar",  "cdadr",  "cddar",  "cdddr",  "caaaar", "caaadr",
    "caadar", "caaddr", "cadaar", "cadadr", "caddar", "cadddr", "cdaaar",
    "cdaadr", "cdadar", "cdaddr", "cddaar", "cddadr", "cdddar", "cddddr"};

_Static_assert(sizeof(cxr_names) / sizeof(cxr_names[0]) ==
                   PCDDDDR - PCAAR + 1,
               "cxr_names must list every cxr primitive in enum order");

// Within a level, a primitive's offset spells its name in binary, a = 0 and
// d = 1, first letter most significant. The accessors apply right to left, so
// the least significant bit is the first one taken. Like car and cdr, every
// failure is reported under the procedure's own name.
unsigned prim_cxr(unsigned prim_id, unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    const char *name = cxr_names[prim_id - PCAAR];
    unsigned level, path;
    if (prim_id <= PCDDR) {
        level = 2;
        path = prim_id - PCAAR;
    } else if (prim_id <= PCDDDR) {
        level = 3;
        path = prim_id - PCAAAR;
    } else {
        level = 4;
        path = prim_id - PCAAAAR;
    }
    unsigned x = argv[0];
    for (unsigned i = 0; i < level; i++, path >>= 1) {
        if (!IS_PAIR(x)) {
            error_wrong_type(argv[0], 1, name);
            return TOK_ERROR;
        }
        x = (path & 1) ? cdr(x) : car(x);
    }
    return x;
}

// ============================================================================
// memq, memv, member, assq, assv, assoc
// ============================================================================

typedef enum { MATCH_IDENTITY, MATCH_EQ, MATCH_EQV, MATCH_EQUAL } match_kind;

static inline bool is_eqv_number(unsigned x)
{
    if (!IS_CELL(x))
        return false;
    switch (CELL_TYPE(x)) {
    case BT_BIGNUM:
    case BT_INEXACT:
    case BT_RATIONAL:
    case BT_COMPLEX:
        return true;
    default:
        return false;
    }
}

// The cheapest comparison that agrees with the requested one for this key.
// Keys are mostly symbols, characters and small numbers, for which eqv? and
// equal? are eq?, and anything else that eq? compares by identity alone.
static match_kind effective_match(match_kind kind, unsigned key)
{
    if (kind == MATCH_EQUAL && !IS_FIXNUM(key) && IS_CELL(key)) {
        switch (CELL_TYPE(key)) {
        case BT_NUM:
        case BT_CHAR:
        case BT_ATOM:
        case BT_FUNCTION:
        case BT_BUILTIN:
            kind = MATCH_EQ;
            break;
        case BT_BIGNUM:
        case BT_INEXACT:
        case BT_RATIONAL:
        case BT_COMPLEX:
            kind = MATCH_EQV;
            break;
        default:
            break;
        }
    }
    if (kind == MATCH_EQV && !is_eqv_number(key))
        kind = MATCH_EQ;
    if (kind == MATCH_EQ && !eq_compares_payload(key))
        kind = MATCH_IDENTITY;
    return kind;
}

static inline bool keys_match(match_kind kind, unsigned key, unsigned x)
{
    switch (kind) {
    case MATCH_IDENTITY:
        return x == key;
    case MATCH_EQ:
        return values_eq(key, x);
    case MATCH_EQV:
        return values_eqv(key, x);
    default:
        return deep_equal(key, x);
    }
}

// One walk, testing each element before moving on. A cycle is detected with
// Brent's algorithm: the walk keeps a checkpoint that it moves to its current
// position whenever the steps taken since the last move reach the next power
// of two, and only a circular list comes back to it. By then the walk has
// been once round the cycle, so every element has been tested and a key that
// is present is found whatever the list's shape. Never allocates.
static unsigned list_search(unsigned key, unsigned lst, match_kind kind,
                            bool assoc, const char *name)
{
    kind = effective_match(kind, key);
    unsigned checkpoint = lst;
    unsigned steps = 0;
    while (IS_PAIR(lst)) {
        unsigned x = car(lst);
        if (assoc) {
            if (!IS_PAIR(x)) {
                // As MIT: the part of the list whose car is not a pair.
                error_wrong_type(lst, 0, name);
                return TOK_ERROR;
            }
            if (keys_match(kind, key, car(x)))
                return x;
        } else if (keys_match(kind, key, x)) {
            return lst;
        }
        lst = cdr(lst);
        if (lst == checkpoint) {
            show_error("%s: circular list", name);
            return TOK_ERROR;
        }
        if (list_checkpoint_due(++steps))
            checkpoint = lst;
    }
    if (lst) {
        error_wrong_type(lst, 0, name); // the improper tail, as MIT reports
        return TOK_ERROR;
    }
    return CELL_ATOM_FALSE;
}

unsigned prim_member_search(unsigned prim_id, unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    static const struct {
        const char *name;
        match_kind kind;
        bool assoc;
    } searches[] = {
        [PMEMQ - PMEMQ] = {"memq", MATCH_EQ, false},
        [PMEMV - PMEMQ] = {"memv", MATCH_EQV, false},
        [PMEMBER - PMEMQ] = {"member", MATCH_EQUAL, false},
        [PASSQ - PMEMQ] = {"assq", MATCH_EQ, true},
        [PASSV - PMEMQ] = {"assv", MATCH_EQV, true},
        [PASSOC - PMEMQ] = {"assoc", MATCH_EQUAL, true},
    };
    unsigned which = prim_id - PMEMQ;
    return list_search(argv[0], argv[1], searches[which].kind,
                       searches[which].assoc, searches[which].name);
}

// ============================================================================
// list-tail, list-ref
// ============================================================================

// k must be an exact nonnegative integer. *big is set to a k too large for
// int64 (and *small to INT64_MAX): past the end of any list the heap can
// hold, unless the list is circular.
static bool list_index_arg(unsigned k, int64_t *small, const bignum **big,
                           const char *name)
{
    bool valid = false;
    *big = NULL;
    if (IS_FIXNUM(k)) {
        *small = FIXNUM_VALUE(k);
        valid = *small >= 0;
    } else if (IS_NUM(k)) {
        *small = CELL_ID(k);
        valid = *small >= 0;
    } else if (IS_BIGNUM(k) && get_bignum(k)) {
        const bignum *bn = get_bignum(k);
        if (bn_to_int64(bn, small) == 0) {
            valid = *small >= 0;
        } else if (bn_sign(bn) > 0) {
            *big = bn;
            *small = INT64_MAX;
            valid = true;
        }
    }
    if (!valid)
        error_wrong_type(k, 2, name);
    return valid;
}

// The tail of lst after k cdrs, each of which must be taken of a pair. A walk
// that comes back to its checkpoint (as in list_search) has just gone once
// round a cycle of `steps` pairs, and the rest of the walk only goes round
// it, so k is reduced modulo the cycle's length. That also gives a bignum
// index into a circular list its value.
static unsigned list_tail_cell(unsigned lst, int64_t k, const bignum *big,
                               const char *name)
{
    unsigned checkpoint = lst;
    unsigned steps = 0, limit = 1;
    int64_t taken = 0;
    while (big || taken < k) {
        if (!IS_PAIR(lst)) {
            // MIT reports the cdr that walked off the list.
            (void)name;
            error_wrong_type(lst, 1, "cdr");
            return TOK_ERROR;
        }
        lst = cdr(lst);
        taken++;
        steps++;
        if (lst == checkpoint) {
            int64_t remaining = 0;
            if (big) {
                bignum *cycle = bn_from_int((int64_t)steps);
                bignum *done = bn_from_int(taken);
                bignum *left = cycle && done ? bn_sub(big, done) : NULL;
                bignum *rem = left ? bn_mod(left, cycle) : NULL;
                bool ok = rem && bn_to_int64(rem, &remaining) == 0;
                bn_free(cycle);
                bn_free(done);
                bn_free(left);
                bn_free(rem);
                if (!ok) {
                    show_error("%s: out of memory", name);
                    return TOK_ERROR;
                }
            } else {
                remaining = (k - taken) % (int64_t)steps;
            }
            while (remaining-- > 0)
                lst = cdr(lst);
            return lst;
        }
        if (steps == limit) {
            checkpoint = lst;
            limit <<= 1;
            steps = 0;
        }
    }
    return lst;
}

unsigned prim_list_tail(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    int64_t k;
    const bignum *big;
    if (!list_index_arg(argv[1], &k, &big, "list-tail"))
        return TOK_ERROR;
    return list_tail_cell(argv[0], k, big, "list-tail");
}

unsigned prim_list_ref(unsigned argc, unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    int64_t k;
    const bignum *big;
    if (!list_index_arg(argv[1], &k, &big, "list-ref"))
        return TOK_ERROR;
    unsigned tail = list_tail_cell(argv[0], k, big, "list-ref");
    if (tail == TOK_ERROR)
        return TOK_ERROR;
    if (!IS_PAIR(tail)) {
        error_wrong_type(tail, 1, "car"); // as MIT, which takes its car
        return TOK_ERROR;
    }
    return car(tail);
}
