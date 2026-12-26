/**
 * @file prim_string.c
 * @brief String operations (string-append, substring, etc.)
 */

#include "prim_internal.h"
#include "utf8.h"
#include "unicode_norm_tables.h"

#define STRING_APPEND_STACK_LENGTHS 64
#define CP_BUFFER_STACK_CAP 128

static void free_string_append_lengths(size_t *lengths, size_t *stack_lengths)
{
    if (lengths != stack_lengths)
        free(lengths);
}

unsigned prim_string_append(unsigned argc, unsigned *argv)
{
    if (argc <= 1) {
        const char *input = argc ? require_string_ptr(argv[0], "string-append")
                                 : "";
        if (!input)
            return TOK_ERROR;
        char *copy = checked_string_copy(input);
        if (!copy) {
            show_error("string-append: out of memory");
            return TOK_ERROR;
        }
        return make_string_immutable_owned(copy);
    }

    // First pass: validate and compute total length, cache individual lengths
    size_t total = 0;
    size_t stack_lengths[STRING_APPEND_STACK_LENGTHS];
    size_t *lengths = (argc <= STRING_APPEND_STACK_LENGTHS)
                          ? stack_lengths
                          : checked_malloc_array(argc, sizeof(size_t));
    if (!lengths) {
        show_error("string-append: out of memory");
        return TOK_ERROR;
    }

    for (unsigned i = 0; i < argc; i++) {
        char *s = require_string_ptr(argv[i], "string-append");
        if (!s) {
            free_string_append_lengths(lengths, stack_lengths);
            return TOK_ERROR;
        }
        lengths[i] = *s ? scheme_utf8_byte_length(s) : 0;
        if (lengths[i] > SIZE_MAX - total - 1) {
            free_string_append_lengths(lengths, stack_lengths);
            show_error("string-append: result too large");
            return TOK_ERROR;
        }
        total += lengths[i];
    }

    char *result = checked_malloc_flex(0, total + 1, 1);
    if (!result) {
        free_string_append_lengths(lengths, stack_lengths);
        show_error("string-append: out of memory");
        return TOK_ERROR;
    }

    // Second pass: copy using cached lengths and memcpy
    char *pos = result;
    for (unsigned i = 0; i < argc; i++) {
        if (lengths[i] == 0)
            continue;
        memcpy(pos, GET_STRING_PTR(argv[i]), lengths[i]);
        pos += lengths[i];
    }
    *pos = '\0';

    free_string_append_lengths(lengths, stack_lengths);

    return make_string_immutable_owned(result);
}

// Concatenate a list directly, without expanding it into VM arguments.
unsigned prim_string_concatenate(unsigned strings)
{
    unsigned count;
    if (!list_length_checked(strings, &count, "string-append*"))
        return TOK_ERROR;
    size_t total = 0;
    unsigned rest = strings;
    for (unsigned i = 0; i < count; i++, rest = cdr(rest)) {
        const char *s = require_string_ptr(car(rest), "string-append*");
        if (!s)
            return TOK_ERROR;
        size_t length = *s ? scheme_utf8_byte_length(s) : 0;
        if (length > SIZE_MAX - total - 1) {
            show_error("string-append*: result too large");
            return TOK_ERROR;
        }
        total += length;
    }
    char *result = checked_malloc_flex(0, total + 1, 1);
    if (!result) {
        show_error("string-append*: out of memory");
        return TOK_ERROR;
    }
    char *pos = result;
    rest = strings;
    for (unsigned i = 0; i < count; i++, rest = cdr(rest)) {
        const char *s = GET_STRING_PTR(car(rest));
        size_t length = *s ? scheme_utf8_byte_length(s) : 0;
        memcpy(pos, s, length);
        pos += length;
    }
    *pos = '\0';
    return make_string_immutable_owned(result);
}

static bool utf8_decode_next_codepoint_string(const char *s, size_t byte_len,
                                              size_t *offset,
                                              uint32_t *codepoint,
                                              const char *name)
{
    const char *error_msg = NULL;
    if (!scheme_utf8_decode_next(s, byte_len, offset, codepoint,
                                 &error_msg)) {
        show_error("%s: %s", name, error_msg);
        return false;
    }
    return true;
}

// Validate (NAME string [start [end]]) and copy its character range. When
// whole_out is supplied, report a full range without allocating a copy.
static char *string_range_copy(unsigned argc, unsigned *argv, const char *name,
                               size_t *start_out, size_t *end_out,
                               bool *whole_out)
{
    char *s = require_string_ptr(argv[0], name);
    if (!s)
        return NULL;
    size_t char_len;
    const char *utf8_error = NULL;
    if (!scheme_utf8_count_chars(s, &char_len, &utf8_error)) {
        show_error("%s: %s", name, utf8_error);
        return NULL;
    }
    int64_t start = 0;
    int64_t end = (int64_t)char_len;
    if (argc > 1 && !expect_index_fixnum(argv[1], &start, name))
        return NULL;
    if (argc > 2 && !expect_index_fixnum(argv[2], &end, name))
        return NULL;
    if (end < start || end > (int64_t)char_len) {
        error_bad_range_int(end > (int64_t)char_len ? end : start, 0, name);
        return NULL;
    }
    // A full slice is the original string, including when it is itself a
    // view. substring always requests a copy and passes no whole_out.
    if (whole_out && start == 0 && (size_t)end == char_len) {
        *whole_out = true;
        return NULL;
    }
    size_t start_byte;
    size_t end_byte;
    if (!scheme_utf8_byte_offset_for_index(s, (size_t)start, true, &start_byte,
                                           &utf8_error) ||
        !scheme_utf8_byte_offset_for_index(s, (size_t)end, true, &end_byte,
                                           &utf8_error)) {
        show_error("%s: %s", name, utf8_error);
        return NULL;
    }
    char *copy = checked_string_copy_len(s + start_byte, end_byte - start_byte);
    if (!copy) {
        show_error("%s: out of memory", name);
        return NULL;
    }
    *start_out = (size_t)start;
    *end_out = (size_t)end;
    return copy;
}

unsigned prim_substring(unsigned argc, unsigned *argv)
{
    size_t start, end;
    char *result = string_range_copy(argc, argv, "substring", &start, &end, NULL);
    if (!result)
        return TOK_ERROR;
    return make_string_immutable_owned(result);
}

unsigned prim_string_slice(unsigned argc, unsigned *argv)
{
    GC_GUARD;
    size_t start, end;
    bool whole = false;
    char *copy = string_range_copy(argc, argv, "string-slice", &start, &end,
                                   &whole);
    if (whole)
        return argv[0];
    if (!copy)
        return TOK_ERROR;
    string_view_data *view = checked_malloc_size(sizeof(*view));
    if (!view) {
        free(copy);
        show_error("string-slice: out of memory");
        return TOK_ERROR;
    }
    view->data = copy;
    view->parent = argv[0];
    view->start = start;
    view->end = end;
    view->immutable = string_cell_is_immutable(argv[0]);
    // Keep ranges relative to the original string. Retaining each
    // intermediate slice creates chains that eventually exceed the view
    // traversal limit, leaving reads stale and preventing writes.
    if (string_cell_is_view(view->parent)) {
        string_view_data *parent = (string_view_data *)CELL_PTR(view->parent);
        view->start += parent->start;
        view->end += parent->start;
        view->parent = parent->parent;
    }
    string_register(copy);

    // The result cell allocation may trigger GC.  The view is external data
    // until that cell is initialized, so protect its parent field explicitly.
    gc_protect(&view->parent);
    unsigned result = alloc();
    gc_unprotect(1);
    // Register only once alloc has finished moving the parent cell.
    string_view_register(view);
    CELL_TYPE(result) = BT_STRING;
    CELL_PTR(result) = view;
    gc_note_external(result);
    return result;
}

typedef struct {
    const char *pattern;
    size_t length;
    const char *scan;
    const char *limit;
    const char *candidate_end;
    size_t *prefix;
    size_t matched;
} string_search_cursor;

// KMP bounds the work for long repetitive patterns.  The short-pattern path
// keeps the fast memchr scan, which is useful for ordinary small searches.
static const char *string_search_next(string_search_cursor *cursor)
{
    if (!cursor->prefix) {
        while (cursor->scan < cursor->candidate_end) {
            const char *found = memchr(cursor->scan,
                                       (unsigned char)cursor->pattern[0],
                                       (size_t)(cursor->candidate_end -
                                                cursor->scan));
            if (!found)
                return NULL;
            cursor->scan = found + 1;
            if (memcmp(found, cursor->pattern, cursor->length) == 0)
                return found;
        }
        return NULL;
    }
    while (cursor->scan < cursor->limit) {
        unsigned char ch = (unsigned char)*cursor->scan++;
        while (cursor->matched &&
               (unsigned char)cursor->pattern[cursor->matched] != ch)
            cursor->matched = cursor->prefix[cursor->matched - 1];
        if ((unsigned char)cursor->pattern[cursor->matched] == ch)
            cursor->matched++;
        if (cursor->matched == cursor->length) {
            const char *found = cursor->scan - cursor->length;
            cursor->matched = cursor->prefix[cursor->matched - 1];
            return found;
        }
    }
    return NULL;
}

// Search disjoint windows of candidate *starts* from right to left.
// Each window includes enough trailing bytes to complete its last possible
// match. Doubling the window from at least one pattern length bounds the
// total bytes scanned (including overlap) by a constant times the range.
static const char *string_search_last(string_search_cursor cursor)
{
    const char *first = cursor.scan;
    size_t window = cursor.length < 64 ? 64 : cursor.length;
    while (cursor.candidate_end > first) {
        size_t remaining = (size_t)(cursor.candidate_end - first);
        cursor.scan = remaining > window ? cursor.candidate_end - window : first;
        const char *begin = cursor.scan;
        cursor.limit = cursor.candidate_end + (cursor.length - 1);
        cursor.matched = 0;
        const char *found, *last = NULL;
        while ((found = string_search_next(&cursor)) != NULL)
            last = found;
        if (last)
            return last;
        cursor.candidate_end = begin;
        window *= 2;
    }
    return NULL;
}

// UTF-8 is self-synchronizing: a valid string cannot begin inside a character,
// so bytewise affix comparisons agree with characterwise comparisons.
unsigned prim_string_affix(unsigned *argv)
{
    const char *affix = require_string_ptr(argv[0], "%string-affix?");
    const char *text = require_string_ptr(argv[1], "%string-affix?");
    if (!affix || !text)
        return TOK_ERROR;
    size_t affix_len = scheme_utf8_byte_length(affix);
    bool match;
    if (IS_FALSE(argv[2])) {
        match = strncmp(affix, text, affix_len) == 0;
    } else {
        size_t text_len = scheme_utf8_byte_length(text);
        match = affix_len <= text_len &&
                memcmp(affix, text + text_len - affix_len, affix_len) == 0;
    }
    return match ? ctx.atom_true : ctx.atom_false;
}

// Search a validated character range without allocating a substring at each
// candidate. Valid UTF-8 patterns cannot start inside a continuation byte,
// so a byte match also starts at a character boundary.
unsigned prim_string_search_range(unsigned *argv)
{
    GC_GUARD;
    unsigned pattern_cell = argv[0], text_cell = argv[1];
    gc_protect(&pattern_cell);
    gc_protect(&text_cell);
    const char *pattern = require_string_ptr(pattern_cell, "%string-search-range");
    const char *text = require_string_ptr(text_cell, "%string-search-range");
    if (!pattern || !text)
        return TOK_ERROR;
    int64_t start, end;
    bool all = IS_SYMBOL(argv[4]) && CELL_ID(argv[4]) == intern("all");
    bool stop_at_first = IS_FALSE(argv[4]);
    if (!expect_nonneg_int64(argv[2], &start, "%string-search-range") ||
        !expect_nonneg_int64(argv[3], &end, "%string-search-range") ||
        (!IS_BOOLEAN(argv[4]) && !all)) {
        show_error("%%string-search-range: invalid arguments");
        return TOK_ERROR;
    }
    size_t chars, pattern_chars, first, last;
    const char *error = NULL;
    if (!scheme_utf8_count_chars(pattern, &pattern_chars, &error) ||
        !scheme_utf8_count_chars(text, &chars, &error)) {
        show_error("%%string-search-range: %s", error);
        return TOK_ERROR;
    }
    if (!pattern_chars || start > end || (uint64_t)end > chars) {
        show_error("%%string-search-range: invalid range or empty pattern");
        return TOK_ERROR;
    }
    if (!scheme_utf8_byte_offset_for_index(text, (size_t)start, true, &first,
                                           &error) ||
        !scheme_utf8_byte_offset_for_index(text, (size_t)end, true, &last,
                                           &error)) {
        show_error("%%string-search-range: %s", error);
        return TOK_ERROR;
    }
    size_t pattern_bytes = scheme_utf8_byte_length(pattern);
    const char *scan = text + first;
    const char *limit = text + last;
    const char *match = NULL;
    const char *count_from = scan;
    size_t match_index = (size_t)start;
    unsigned results = 0, index_cell = 0;
    gc_protect(&results);
    gc_protect(&index_cell);
    if (pattern_bytes > (size_t)(limit - scan))
        return all ? 0 : ctx.atom_false;
    size_t prefix_stack[256];
    size_t *prefix = NULL, *prefix_heap = NULL;
    if (pattern_bytes >= 64) {
        prefix = pattern_bytes <= 256 ? prefix_stack :
                 (prefix_heap = checked_malloc_flex(0, pattern_bytes,
                                                    sizeof(size_t)));
        if (prefix) {
            prefix[0] = 0;
            for (size_t i = 1, matched = 0; i < pattern_bytes; i++) {
                while (matched && pattern[matched] != pattern[i])
                    matched = prefix[matched - 1];
                if (pattern[matched] == pattern[i])
                    matched++;
                prefix[i] = matched;
            }
        }
    }
    string_search_cursor cursor = {pattern, pattern_bytes, scan, limit,
                                   limit - pattern_bytes + 1, prefix, 0};
    bool ascii = last - first == (size_t)(end - start);
    if (!all) {
        match = stop_at_first ? string_search_next(&cursor)
                              : string_search_last(cursor);
    } else {
        const char *found;
        while ((found = string_search_next(&cursor)) != NULL) {
            size_t distance = (size_t)(found - count_from);
            if (!ascii && !scheme_utf8_count_range(count_from, distance,
                                                   &distance, NULL, &error)) {
                show_error("%%string-search-range: %s", error);
                free(prefix_heap);
                return TOK_ERROR;
            }
            match_index += distance;
            count_from = found;
            // String bytes are externally allocated and remain stable
            // while their cells are rooted; only the result list moves.
            index_cell = store((int64_t)match_index);
            results = alloc_cons(index_cell, results);
        }
    }
    free(prefix_heap);
    if (all) {
        unsigned reversed = 0;
        while (IS_PAIR(results)) {
            unsigned next = cdr(results);
            cell_set_cdr(results, reversed);
            reversed = results;
            results = next;
        }
        return reversed;
    }
    if (!match)
        return ctx.atom_false;
    // Count only the shorter side. The matched pattern's character count
    // is already known, so neither direction has to decode it again.
    size_t before = (size_t)(match - scan);
    if (ascii)
        return store(start + (int64_t)before);
    const char *suffix = match + pattern_bytes;
    size_t after = (size_t)(limit - suffix);
    size_t distance;
    if (!scheme_utf8_count_range(before <= after ? scan : suffix,
                                 before <= after ? before : after,
                                 &distance, NULL, &error)) {
        show_error("%%string-search-range: %s", error);
        return TOK_ERROR;
    }
    return store(before <= after ? start + (int64_t)distance
                                 : end - (int64_t)(pattern_chars + distance));
}

typedef struct {
    uint32_t *data;
    size_t length;
    size_t capacity;
    uint32_t stack[CP_BUFFER_STACK_CAP];
} codepoint_buffer;

static void cp_buffer_init(codepoint_buffer *buf)
{
    buf->data = buf->stack;
    buf->length = 0;
    buf->capacity = CP_BUFFER_STACK_CAP;
}

static void cp_buffer_free(codepoint_buffer *buf)
{
    if (buf->data != buf->stack)
        free(buf->data);
}

static bool cp_buffer_reserve(codepoint_buffer *buf, size_t needed)
{
    if (needed <= buf->capacity)
        return true;
    size_t new_cap = buf->capacity;
    while (new_cap < needed) {
        if (new_cap > SIZE_MAX / 2)
            return false;
        new_cap *= 2;
    }
    uint32_t *new_data;
    size_t alloc_size;
    if (!checked_flex_size(0, new_cap, sizeof(uint32_t), &alloc_size))
        return false;
    if (buf->data == buf->stack) {
        new_data = checked_malloc_size(alloc_size);
        if (new_data)
            memcpy(new_data, buf->stack, buf->length * sizeof(uint32_t));
    } else {
        new_data = checked_realloc_size(buf->data, alloc_size);
    }
    if (!new_data)
        return false;
    buf->data = new_data;
    buf->capacity = new_cap;
    return true;
}

static bool cp_buffer_append(codepoint_buffer *buf, uint32_t codepoint)
{
    if (!cp_buffer_reserve(buf, buf->length + 1))
        return false;
    buf->data[buf->length++] = codepoint;
    return true;
}

static const unicode_decomp_entry *find_decomp(uint32_t codepoint)
{
    size_t lo = 0;
    size_t hi = UNICODE_DECOMP_COUNT;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (unicode_decomp_table[mid].code < codepoint)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo < UNICODE_DECOMP_COUNT && unicode_decomp_table[lo].code == codepoint)
        return &unicode_decomp_table[lo];
    return NULL;
}

static uint8_t unicode_combining_class(uint32_t codepoint)
{
    size_t lo = 0;
    size_t hi = UNICODE_CCC_COUNT;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (unicode_ccc_table[mid].code < codepoint)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo < UNICODE_CCC_COUNT && unicode_ccc_table[lo].code == codepoint)
        return unicode_ccc_table[lo].combining_class;
    return 0;
}

static uint32_t unicode_compose_pair(uint32_t starter, uint32_t combiner)
{
    const uint32_t s_base = 0xAC00;
    const uint32_t l_base = 0x1100;
    const uint32_t v_base = 0x1161;
    const uint32_t t_base = 0x11A7;
    const uint32_t l_count = 19;
    const uint32_t v_count = 21;
    const uint32_t t_count = 28;
    const uint32_t n_count = v_count * t_count;
    const uint32_t s_count = l_count * n_count;

    if (starter >= l_base && starter < l_base + l_count &&
        combiner >= v_base && combiner < v_base + v_count) {
        return s_base + ((starter - l_base) * v_count + (combiner - v_base)) *
                            t_count;
    }
    if (starter >= s_base && starter < s_base + s_count &&
        ((starter - s_base) % t_count) == 0 &&
        combiner > t_base && combiner < t_base + t_count) {
        return starter + (combiner - t_base);
    }

    size_t lo = 0;
    size_t hi = UNICODE_COMPOSE_COUNT;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        const unicode_compose_entry *entry = &unicode_compose_table[mid];
        if (entry->starter < starter ||
            (entry->starter == starter && entry->combiner < combiner))
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo < UNICODE_COMPOSE_COUNT &&
        unicode_compose_table[lo].starter == starter &&
        unicode_compose_table[lo].combiner == combiner)
        return unicode_compose_table[lo].composite;
    return 0;
}

static bool decompose_codepoint(uint32_t codepoint, bool compatibility,
                                codepoint_buffer *out)
{
    const uint32_t s_base = 0xAC00;
    const uint32_t l_base = 0x1100;
    const uint32_t v_base = 0x1161;
    const uint32_t t_base = 0x11A7;
    const uint32_t l_count = 19;
    const uint32_t v_count = 21;
    const uint32_t t_count = 28;
    const uint32_t n_count = v_count * t_count;
    const uint32_t s_count = l_count * n_count;

    if (codepoint >= s_base && codepoint < s_base + s_count) {
        uint32_t s_index = codepoint - s_base;
        uint32_t l = l_base + s_index / n_count;
        uint32_t v = v_base + (s_index % n_count) / t_count;
        uint32_t t = t_base + s_index % t_count;
        if (!cp_buffer_append(out, l) || !cp_buffer_append(out, v))
            return false;
        if (t != t_base && !cp_buffer_append(out, t))
            return false;
        return true;
    }

    const unicode_decomp_entry *entry = find_decomp(codepoint);
    if (!entry || (entry->compatibility && !compatibility))
        return cp_buffer_append(out, codepoint);
    for (uint8_t i = 0; i < entry->length; i++) {
        if (!decompose_codepoint(unicode_decomp_data[entry->offset + i],
                                 compatibility, out))
            return false;
    }
    return true;
}

// Keep equal classes in input order. Insertion sort handles the usual short
// sequences, but a long run of marks can otherwise cost quadratic time.
static bool sort_marks(uint32_t *marks, size_t count)
{
    if (count <= 32) {
        for (size_t j = 1; j < count; j++) {
            uint32_t ch = marks[j];
            uint8_t ccc = unicode_combining_class(ch);
            size_t k = j;
            while (k && unicode_combining_class(marks[k - 1]) > ccc) {
                marks[k] = marks[k - 1];
                k--;
            }
            marks[k] = ch;
        }
        return true;
    }

    // The input is already part of a buffer of at least this size.
    uint32_t *sorted = checked_malloc_size(count * sizeof(*sorted));
    if (!sorted)
        return false;
    size_t offsets[UINT8_MAX + 1] = {0};
    for (size_t i = 0; i < count; i++)
        offsets[unicode_combining_class(marks[i])]++;
    size_t next = 0;
    for (size_t c = 0; c <= UINT8_MAX; c++) {
        size_t frequency = offsets[c];
        offsets[c] = next;
        next += frequency;
    }
    for (size_t i = 0; i < count; i++)
        sorted[offsets[unicode_combining_class(marks[i])]++] = marks[i];
    memcpy(marks, sorted, count * sizeof(*sorted));
    free(sorted);
    return true;
}

static bool reorder_combining_marks(codepoint_buffer *buf)
{
    size_t start = 0;
    uint8_t previous = 0;
    bool unordered = false;
    for (size_t i = 0; i <= buf->length; i++) {
        uint8_t ccc = i == buf->length ? 0 : unicode_combining_class(buf->data[i]);
        if (ccc == 0) {
            if (unordered && !sort_marks(buf->data + start, i - start))
                return false;
            start = i + 1;
            unordered = false;
        } else if (ccc < previous) {
            unordered = true;
        }
        previous = ccc;
    }
    return true;
}

static void compose_codepoints(codepoint_buffer *buf)
{
    if (buf->length == 0)
        return;

    size_t out_len = 1;
    size_t starter_pos = 0;
    uint32_t starter = buf->data[0];
    uint8_t last_ccc = 0;

    for (size_t i = 1; i < buf->length; i++) {
        uint32_t ch = buf->data[i];
        uint8_t ccc = unicode_combining_class(ch);
        uint32_t composite = 0;
        if (starter_pos < out_len && (last_ccc == 0 || last_ccc < ccc))
            composite = unicode_compose_pair(starter, ch);

        if (composite) {
            buf->data[starter_pos] = composite;
            starter = composite;
            continue;
        }

        buf->data[out_len++] = ch;
        if (ccc == 0) {
            starter_pos = out_len - 1;
            starter = ch;
        }
        last_ccc = ccc;
    }
    buf->length = out_len;
}

static unsigned make_string_from_codepoints(const codepoint_buffer *codepoints,
                                            const char *name)
{
    // Short results fit in a scratch buffer and need only one encoding pass.
    char scratch[CP_BUFFER_STACK_CAP * 4];
    char *result = scratch;
    if (codepoints->length > CP_BUFFER_STACK_CAP) {
        // No overflow: the input already holds four bytes per code point.
        size_t total = 1;
        for (size_t i = 0; i < codepoints->length; i++) {
            size_t width = scheme_utf8_scalar_width(codepoints->data[i]);
            if (!width) {
                show_error("%s: invalid Unicode scalar value", name);
                return TOK_ERROR;
            }
            total += width;
        }
        result = checked_malloc_size(total);
        if (!result) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    }

    char *out = result;
    for (size_t i = 0; i < codepoints->length; i++) {
        size_t width;
        if (!scheme_utf8_encode_scalar(codepoints->data[i], out, &width)) {
            if (result != scratch)
                free(result);
            show_error("%s: invalid Unicode scalar value", name);
            return TOK_ERROR;
        }
        out += width;
    }
    if (result == scratch) {
        result = checked_string_copy_len(scratch, (size_t)(out - scratch));
        if (!result) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    } else {
        *out = '\0';
    }
    return make_string_immutable_owned(result);
}

static unsigned normalized_string_value(unsigned arg, bool compatibility,
                                        bool compose, const char *name)
{
    char *s = require_string_ptr(arg, name);
    if (!s)
        return TOK_ERROR;

    size_t byte_len;
    if (scheme_utf8_ascii_length(s, &byte_len)) {
        char *copy = checked_string_copy_len(s, byte_len);
        if (!copy) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
        return make_string_immutable_owned(copy);
    }

    byte_len = strlen(s);
    codepoint_buffer decomposed;
    cp_buffer_init(&decomposed);
    size_t offset = 0;
    while (offset < byte_len) {
        uint32_t codepoint;
        if (!utf8_decode_next_codepoint_string(s, byte_len, &offset,
                                               &codepoint, name)) {
            cp_buffer_free(&decomposed);
            return TOK_ERROR;
        }
        if (!decompose_codepoint(codepoint, compatibility, &decomposed)) {
            cp_buffer_free(&decomposed);
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    }

    if (!reorder_combining_marks(&decomposed)) {
        cp_buffer_free(&decomposed);
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    if (compose)
        compose_codepoints(&decomposed);

    unsigned result = make_string_from_codepoints(&decomposed, name);
    cp_buffer_free(&decomposed);
    return result;
}

typedef enum {
    STRING_CASE_UP,
    STRING_CASE_DOWN,
    STRING_CASE_TITLE
} string_case_mode;

static unsigned ascii_cased_string(const char *s, size_t len,
                                   string_case_mode mode,
                                   const char *name)
{
    char *result = checked_malloc_size(len + 1);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    bool at_word_start = true;
    for (size_t i = 0; i < len; i++) {
        char ch = s[i];
        bool lower = ch >= 'a' && ch <= 'z';
        bool upper = ch >= 'A' && ch <= 'Z';
        bool want_upper = mode == STRING_CASE_UP ||
                          (mode == STRING_CASE_TITLE && at_word_start);
        if (want_upper && lower)
            ch += 'A' - 'a';
        else if (!want_upper && upper)
            ch += 'a' - 'A';
        result[i] = ch;
        if (mode == STRING_CASE_TITLE) {
            if (lower || upper)
                at_word_start = false;
            else if (!unicode_is_case_ignorable((unsigned char)ch))
                at_word_start = true;
        }
    }
    result[len] = '\0';
    return make_string_immutable_owned(result);
}

unsigned string_foldcase_non_ascii(const char *s)
{
    const char *name = "string-foldcase";
    size_t byte_len = strlen(s);
    codepoint_buffer folded;
    cp_buffer_init(&folded);
    size_t offset = 0;
    while (offset < byte_len) {
        uint32_t codepoint;
        if (!utf8_decode_next_codepoint_string(s, byte_len, &offset,
                                               &codepoint, name)) {
            cp_buffer_free(&folded);
            return TOK_ERROR;
        }
        const uint32_t *mapping;
        size_t length;
        if (unicode_full_foldcase(codepoint, &mapping, &length)) {
            for (size_t i = 0; i < length; i++) {
                if (!cp_buffer_append(&folded, mapping[i])) {
                    cp_buffer_free(&folded);
                    show_error("%s: out of memory", name);
                    return TOK_ERROR;
                }
            }
        } else if (!cp_buffer_append(&folded, codepoint)) {
            cp_buffer_free(&folded);
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    }

    unsigned result = make_string_from_codepoints(&folded, name);
    cp_buffer_free(&folded);
    return result;
}

static unsigned folded_string_value(unsigned arg)
{
    const char *name = "string-foldcase";
    const char *s = require_string_ptr(arg, name);
    if (!s)
        return TOK_ERROR;

    size_t byte_len;
    if (scheme_utf8_ascii_length(s, &byte_len))
        return ascii_cased_string(s, byte_len, STRING_CASE_DOWN, name);
    return string_foldcase_non_ascii(s);
}

static bool final_sigma_context(const codepoint_buffer *input, size_t index)
{
    bool before_cased = false;
    for (size_t i = index; i > 0; i--) {
        uint32_t prev = input->data[i - 1];
        if (unicode_is_case_ignorable(prev))
            continue;
        before_cased = unicode_is_cased(prev);
        break;
    }
    if (!before_cased)
        return false;

    for (size_t i = index + 1; i < input->length; i++) {
        uint32_t next = input->data[i];
        if (unicode_is_case_ignorable(next))
            continue;
        return !unicode_is_cased(next);
    }
    return true;
}

static bool append_case_mapping(codepoint_buffer *out, uint32_t codepoint,
                                string_case_mode mode,
                                const codepoint_buffer *input, size_t index)
{
    static const uint32_t final_sigma[] = {0x03C2};
    const uint32_t *mapping;
    size_t length;

    if (mode == STRING_CASE_DOWN && codepoint == 0x03A3 &&
        final_sigma_context(input, index)) {
        mapping = final_sigma;
        length = 1;
    } else {
        bool found;
        if (mode == STRING_CASE_UP)
            found = unicode_full_upcase(codepoint, &mapping, &length);
        else if (mode == STRING_CASE_DOWN)
            found = unicode_full_downcase(codepoint, &mapping, &length);
        else
            found = unicode_full_titlecase(codepoint, &mapping, &length);
        if (!found) {
            mapping = &codepoint;
            length = 1;
        }
    }

    for (size_t i = 0; i < length; i++) {
        if (!cp_buffer_append(out, mapping[i]))
            return false;
    }
    return true;
}

static bool decode_string_to_codepoints(const char *s, size_t byte_len,
                                       codepoint_buffer *out,
                                        const char *name)
{
    size_t offset = 0;
    while (offset < byte_len) {
        uint32_t codepoint;
        if (!utf8_decode_next_codepoint_string(s, byte_len, &offset,
                                               &codepoint, name))
            return false;
        if (!cp_buffer_append(out, codepoint)) {
            show_error("%s: out of memory", name);
            return false;
        }
    }
    return true;
}


static unsigned cased_string_value(unsigned arg, string_case_mode mode,
                                   const char *name)
{
    char *s = require_string_ptr(arg, name);
    if (!s)
        return TOK_ERROR;

    size_t byte_len;
    if (scheme_utf8_ascii_length(s, &byte_len))
        return ascii_cased_string(s, byte_len, mode, name);

    byte_len = strlen(s);
    codepoint_buffer input;
    cp_buffer_init(&input);
    if (!decode_string_to_codepoints(s, byte_len, &input, name)) {
        cp_buffer_free(&input);
        return TOK_ERROR;
    }

    codepoint_buffer mapped;
    cp_buffer_init(&mapped);
    bool at_word_start = true;
    for (size_t i = 0; i < input.length; i++) {
        uint32_t codepoint = input.data[i];
        string_case_mode char_mode = mode;
        if (mode == STRING_CASE_TITLE) {
            if (unicode_is_cased(codepoint)) {
                char_mode = at_word_start ? STRING_CASE_TITLE : STRING_CASE_DOWN;
                at_word_start = false;
            } else if (!unicode_is_case_ignorable(codepoint)) {
                at_word_start = true;
            }
        }
        if (!append_case_mapping(&mapped, codepoint, char_mode, &input, i)) {
            cp_buffer_free(&mapped);
            cp_buffer_free(&input);
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    }

    unsigned result = make_string_from_codepoints(&mapped, name);
    cp_buffer_free(&mapped);
    cp_buffer_free(&input);
    return result;
}

unsigned prim_string_normalize(unsigned prim_id, unsigned argc,
                               unsigned *argv)
{
    (void)argc; // apply_primitive_argv checked the count
    const char *name;
    bool compatibility = false;
    bool compose = false;
    switch (prim_id) {
    case PSTRNFD:
        name = "string-normalize-nfd";
        break;
    case PSTRNFC:
        name = "string-normalize-nfc";
        compose = true;
        break;
    case PSTRNFKD:
        name = "string-normalize-nfkd";
        compatibility = true;
        break;
    case PSTRNFKC:
        name = "string-normalize-nfkc";
        compatibility = true;
        compose = true;
        break;
    case PSTRFOLD:
        return folded_string_value(argv[0]);
    case PSTRUP:
        name = "string-upcase";
        return cased_string_value(argv[0], STRING_CASE_UP, name);
    case PSTRDOWN:
        name = "string-downcase";
        return cased_string_value(argv[0], STRING_CASE_DOWN, name);
    case PSTRTITLE:
        name = "string-titlecase";
        return cased_string_value(argv[0], STRING_CASE_TITLE, name);
    default:
        show_error("string normalization primitive: unsupported id %u",
                   prim_id);
        return TOK_ERROR;
    }
    return normalized_string_value(argv[0], compatibility, compose, name);
}
