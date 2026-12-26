/**
 * @file prim_vector.c
 * @brief Vector operations (make-vector, vector-ref, vector-set!, etc.)
 */

#include "prim_internal.h"
#include <limits.h>
#include <string.h>

// argpos: the vector's position among the procedure's arguments, for MIT's
// error message (0: "an argument").
static bool require_vector_arg(unsigned value, unsigned argpos,
                               const char *name)
{
    if (IS_VECTOR(value) && vector_data_well_formed(GET_VECTOR_PTR(value)))
        return true;
    error_wrong_type(value, argpos, name);
    return false;
}

static bool require_vector(unsigned value, const char *name)
{
    return require_vector_arg(value, 1, name);
}

// The index argument of vector-ref and vector-set!, their second.
static bool vector_index(unsigned value, unsigned vec, int64_t *idx,
                         const char *name)
{
    if (!exact_int64_value(value, idx)) {
        if (IS_EXACT_INT(value))
            error_bad_range(value, 2, name);
        else
            error_wrong_type(value, 2, name);
        return false;
    }
    if (*idx < 0 || (uint64_t)*idx >= (uint64_t)vector_len(vec)) {
        error_bad_range(value, 2, name);
        return false;
    }
    return true;
}

static unsigned make_filled_vector(unsigned len_arg, unsigned fill,
                                   const char *name)
{
    int64_t len64;
    if (!expect_nonneg_int64(len_arg, &len64, name))
        return TOK_ERROR;
    if ((uint64_t)len64 > UINT_MAX) {
        show_error("%s: length too large", name);
        return TOK_ERROR;
    }
    return make_vector((unsigned)len64, fill);
}

// One optional index argument of vector_range: out of range, as MIT says,
// unless it is not an integer at all.
static bool vector_range_index(unsigned arg, int64_t *out, int64_t limit,
                               unsigned argpos, const char *who)
{
    if (!exact_int64_value(arg, out)) {
        if (IS_BIGNUM(arg))
            error_bad_range(arg, argpos, who);
        else
            error_wrong_type(arg, argpos, who);
        return false;
    }
    if (*out < 0 || *out > limit) {
        error_bad_range(arg, argpos, who);
        return false;
    }
    return true;
}

// Parse optional start/end arguments (argv[first], argv[first+1]) against
// the vector's length, defaulting to the full range. A bad one is reported
// as MIT reports it: as argument start_pos (start) or start_pos + 1 (end) of
// who, the subvector procedure MIT implements the operation with (start_pos
// 0: "an argument" for both).
static bool vector_range(unsigned argc, unsigned *argv, unsigned first,
                         unsigned vec, int64_t *start, int64_t *end,
                         const char *who, unsigned start_pos)
{
    unsigned len = vector_len(vec);
    *start = 0;
    *end = len;
    if (argc > first + 1 &&
        !vector_range_index(argv[first + 1], end, len,
                            start_pos ? start_pos + 1 : 0, who))
        return false;
    if (argc > first &&
        !vector_range_index(argv[first], start, *end, start_pos, who))
        return false;
    return true;
}

static unsigned make_list_from_vector(unsigned vec, int64_t start,
                                      int64_t end)
{
    if (start == end)
        return 0;
    GC_GUARD;
    gc_protect(&vec);
    // GC can move the vector cell, but its rooted external payload stays
    // in place and its elements are updated before allocation resumes.
    const unsigned *data = vector_data_ptr(vec);
    return make_list_from_argv((unsigned)(end - start), data + start);
}

static unsigned copy_vector_range(unsigned argc, unsigned *argv)
{
    const char *name = "vector-copy!";
    unsigned to = argv[0], from = argv[2];
    int64_t at, start, end;
    if (!require_vector_arg(from, 3, name) ||
        !vector_range(argc, argv, 3, from, &start, &end, name, 4) ||
        !require_vector_arg(to, 1, name) ||
        !expect_nonneg_int64(argv[1], &at, name))
        return TOK_ERROR;
    int64_t count = end - start;
    if (at > vector_len(to) || count > vector_len(to) - at) {
        error_bad_range(argv[1], 2, name);
        return TOK_ERROR;
    }
    if (!count || (to == from && at == start))
        return 0;

    unsigned *dst = vector_data_ptr(to);
    const unsigned *src = vector_data_ptr(from) + start;
    // Self-copies only move tracked references. A dirty destination card
    // will already be scanned in full by the next minor collection. A
    // clean old source card cannot contain nursery references.
    if (to != from && ctx.card_table && is_in_old_gen(to) &&
        !CARD_IS_DIRTY(ctx.card_table, to / CARD_SIZE) &&
        (!is_in_old_gen(from) || CARD_IS_DIRTY(ctx.card_table, from / CARD_SIZE))) {
        for (int64_t i = 0; i < count; i++) {
            if (is_in_nursery(src[i])) {
                write_barrier(to, src[i]);
                break;
            }
        }
    }
    memmove(dst + at, src, (size_t)count * sizeof(*dst));
    return 0;
}

unsigned apply_vector_primitive(unsigned prim_id, unsigned argc,
                                unsigned *argv)
{
    switch (prim_id) {
    case PMAKEVEC: {
        // MIT fills with #f when no fill is given.
        unsigned fill = (argc == 2) ? argv[1] : CELL_ATOM_FALSE;
        return make_filled_vector(argv[0], fill, "make-vector");
    }
    case PVECTOR: {
        return make_vector_from_argv(argc, argv);
    }
    case PVECSPLICE:
        return make_vector_from_list(argv[0], "append", false);
    case PVECAPPEND:
        return make_vector_from_vectors(argc, argv);
    case PVECCOPYRANGE:
        return copy_vector_range(argc, argv);
    case PVECSLICE: {
        unsigned vec = argv[0];
        int64_t start, end;
        if (!require_vector(vec, "vector-copy") ||
            !vector_range(argc, argv, 1, vec, &start, &end, "vector-copy", 0))
            return TOK_ERROR;
        return make_vector_slice(vec, (unsigned)start, (unsigned)end);
    }
    case PVECREF: {
        unsigned vec = argv[0];
        if (!require_vector(vec, "vector-ref"))
            return TOK_ERROR;
        int64_t idx;
        if (!vector_index(argv[1], vec, &idx, "vector-ref"))
            return TOK_ERROR;
        return vector_data_ptr(vec)[idx];
    }
    case PVECSET: {
        unsigned vec = argv[0];
        if (!require_vector(vec, "vector-set!"))
            return TOK_ERROR;
        int64_t idx;
        if (!vector_index(argv[1], vec, &idx, "vector-set!"))
            return TOK_ERROR;
        unsigned val = argv[2];
        vector_set_elem(vec, (unsigned)idx, val);
        return val;
    }
    case PVECLEN: {
        unsigned vec = argv[0];
        if (!require_vector(vec, "vector-length"))
            return TOK_ERROR;
        return store(vector_len(vec));
    }
    case PVECFILL: {
        unsigned vec = argv[0];
        if (!require_vector(vec, "vector-fill!"))
            return TOK_ERROR;
        int64_t start, end;
        if (!vector_range(argc, argv, 2, vec, &start, &end,
                          "subvector-fill!", 2))
            return TOK_ERROR;
        if (argv[1])
            vector_fill_range(vec, (unsigned)start, (unsigned)end, argv[1]);
        else if (start != end)
            memset(vector_data_ptr(vec) + start, 0, // lint-gc: ok zero adds no nursery references
                   (size_t)(end - start) * sizeof(unsigned));
        return 0;
    }
    case PLIST2VEC:
    case PREVLIST2VEC:
        return make_vector_from_list(argv[0], "list->vector",
                                     prim_id == PREVLIST2VEC);
    case PVEC2LIST: {
        unsigned vec = argv[0];
        if (!require_vector(vec, "vector->list"))
            return TOK_ERROR;
        int64_t start, end;
        if (!vector_range(argc, argv, 1, vec, &start, &end,
                          "subvector->list", 2))
            return TOK_ERROR;
        return make_list_from_vector(vec, start, end);
    }
    default:
        return TOK_ERROR;
    }
}
