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

unsigned prim_sort_fixnums(unsigned argc, unsigned *argv)
{
    (void)argc;
    unsigned count = 0;
    // Brent's cycle check shares the validation traversal and uses no
    // allocation; malformed and cyclic inputs both take the fallback.
    unsigned checkpoint = argv[0], distance = 0, stride = 1;
    for (unsigned p = argv[0]; p;) {
        int64_t value;
        if (!IS_PAIR(p) || !exact_int64_value(car(p), &value) ||
            !FITS_FIXNUM(value) || ++count > 100000000u)
            return CELL_ATOM_FALSE;
        p = cdr(p);
        distance++;
        if (p && p == checkpoint)
            return CELL_ATOM_FALSE;
        if (distance == stride) {
            checkpoint = p;
            stride *= 2;
            distance = 0;
        }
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
            show_error("%s: not a pair", name);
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
    unsigned steps = 0, limit = 1;
    while (IS_PAIR(lst)) {
        unsigned x = car(lst);
        if (assoc) {
            if (!IS_PAIR(x)) {
                show_error("%s: improper association list", name);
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
        if (++steps == limit) {
            checkpoint = lst;
            limit <<= 1;
            steps = 0;
        }
    }
    if (lst) {
        if (assoc)
            show_error("%s: improper association list", name);
        else
            show_error("%s: improper list", name);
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
        show_error("%s: expected nonnegative integer", name);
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
            show_error("%s: index out of bounds", name);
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
        show_error("list-ref: index out of bounds");
        return TOK_ERROR;
    }
    return car(tail);
}
