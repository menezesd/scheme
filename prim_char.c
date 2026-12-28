/**
 * @file prim_char.c
 * @brief Character operations with table-driven predicates
 */

#include "prim_internal.h"
#include "utf8.h"
#include "unicode_char_tables.h"
#include "unicode_grapheme_tables.h"
#include "unicode_norm_tables.h"

static bool unicode_range_contains(const unicode_range *ranges, size_t count,
                                   uint32_t code)
{
    size_t lo = 0;
    size_t hi = count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (ranges[mid].end < code)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo < count && ranges[lo].start <= code && code <= ranges[lo].end;
}

static bool unicode_char_has_combining_class(uint32_t code)
{
    size_t lo = 0;
    size_t hi = UNICODE_CCC_COUNT;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (unicode_ccc_table[mid].code < code)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo < UNICODE_CCC_COUNT && unicode_ccc_table[lo].code == code &&
           unicode_ccc_table[lo].combining_class != 0;
}

static unsigned unicode_assigned_value(unsigned arg, const char *name)
{
    int code;
    if (!expect_char_value(arg, &code, name))
        return TOK_ERROR;
    return scheme_bool(unicode_range_contains(
        unicode_assigned_ranges, UNICODE_ASSIGNED_RANGES_COUNT,
        (uint32_t)code));
}

static uint32_t lookup_simple_mapping(const unicode_simple_fold_entry *entries,
                                      size_t count, uint32_t code)
{
    size_t lo = 0;
    size_t hi = count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (entries[mid].code < code)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo < count && entries[lo].code == code)
        return entries[lo].folded;
    return code;
}

static bool lookup_full_mapping(const unicode_full_case_entry *entries,
                                const uint32_t *data, size_t count,
                                uint32_t code, const uint32_t **mapping,
                                size_t *length)
{
    size_t lo = 0;
    size_t hi = count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (entries[mid].code < code)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo < count && entries[lo].code == code) {
        *mapping = &data[entries[lo].offset];
        *length = entries[lo].length;
        return true;
    }
    *mapping = NULL;
    *length = 0;
    return false;
}

uint32_t unicode_simple_foldcase(uint32_t code)
{
    if (code < 0x80)
        return code >= 'A' && code <= 'Z' ? code + ('a' - 'A') : code;
    return lookup_simple_mapping(unicode_simple_fold_table,
                                 UNICODE_SIMPLE_FOLD_COUNT, code);
}

uint32_t unicode_upcase(uint32_t code)
{
    return lookup_simple_mapping(unicode_upcase_table, UNICODE_UPCASE_COUNT,
                                 code);
}

uint32_t unicode_downcase(uint32_t code)
{
    return lookup_simple_mapping(unicode_downcase_table,
                                 UNICODE_DOWNCASE_COUNT, code);
}

// Characters `write` may print as themselves rather than as #\x...: letters
// and decimal digits that are not combining marks. Everything else (marks,
// symbols, spaces, unassigned code points) stays escaped, which is always
// safe to read back.
// A letter, mark, number, punctuation or symbol: MIT writes such a
// character literal as the character itself, and others in hex.
bool unicode_is_plain_graphic(uint32_t code)
{
    return unicode_range_contains(unicode_graphic_ranges,
                                  UNICODE_GRAPHIC_RANGES_COUNT, code);
}

// Written as itself inside a string literal, as MIT does: a graphic
// character or a space separator (Zs: White_Space from U+00A0, less the line
// and paragraph separators).
bool unicode_writes_literally(uint32_t code)
{
    if (unicode_is_plain_graphic(code))
        return true;
    return code >= 0xA0 && code != 0x2028 && code != 0x2029 &&
           unicode_range_contains(unicode_whitespace_ranges,
                                  UNICODE_WHITESPACE_RANGES_COUNT, code);
}

// Characters that keep a symbol from being written bare, as in MIT: Unicode
// whitespace (U+00A0, U+3000, ...) and unassigned code points.
bool unicode_breaks_bare_symbol(uint32_t code)
{
    return unicode_range_contains(unicode_whitespace_ranges,
                                  UNICODE_WHITESPACE_RANGES_COUNT, code) ||
           !unicode_range_contains(unicode_assigned_ranges,
                                   UNICODE_ASSIGNED_RANGES_COUNT, code);
}

bool unicode_is_cased(uint32_t code)
{
    return unicode_range_contains(unicode_cased_ranges,
                                  UNICODE_CASED_RANGES_COUNT, code);
}

bool unicode_is_case_ignorable(uint32_t code)
{
    return unicode_range_contains(unicode_case_ignorable_ranges,
                                  UNICODE_CASE_IGNORABLE_RANGES_COUNT, code);
}

bool unicode_full_foldcase(uint32_t code, const uint32_t **mapping,
                           size_t *length)
{
    return lookup_full_mapping(unicode_full_fold_table, unicode_full_fold_data,
                               UNICODE_FULL_FOLD_COUNT, code, mapping,
                               length);
}

bool unicode_full_upcase(uint32_t code, const uint32_t **mapping,
                         size_t *length)
{
    return lookup_full_mapping(unicode_full_upper_table, unicode_full_upper_data,
                               UNICODE_FULL_UPPER_COUNT, code, mapping,
                               length);
}

bool unicode_full_downcase(uint32_t code, const uint32_t **mapping,
                           size_t *length)
{
    return lookup_full_mapping(unicode_full_lower_table, unicode_full_lower_data,
                               UNICODE_FULL_LOWER_COUNT, code, mapping,
                               length);
}

bool unicode_full_titlecase(uint32_t code, const uint32_t **mapping,
                            size_t *length)
{
    return lookup_full_mapping(unicode_full_title_table, unicode_full_title_data,
                               UNICODE_FULL_TITLE_COUNT, code, mapping,
                               length);
}

bool unicode_is_whitespace(uint32_t code)
{
    return unicode_range_contains(unicode_whitespace_ranges,
                                  UNICODE_WHITESPACE_RANGES_COUNT, code);
}

static bool unicode_char_predicate(unsigned prim_id, uint32_t code)
{
    switch (prim_id) {
    case PCHARALPHA:
        return unicode_range_contains(unicode_alphabetic_ranges,
                                      UNICODE_ALPHABETIC_RANGES_COUNT, code);
    case PCHARNUMERIC:
        return unicode_range_contains(unicode_decimal_ranges,
                                      UNICODE_DECIMAL_RANGES_COUNT, code);
    case PCHARWHITE:
        return unicode_is_whitespace(code);
    case PCHARUPPER:
        return unicode_range_contains(unicode_uppercase_ranges,
                                      UNICODE_UPPERCASE_RANGES_COUNT, code);
    case PCHARLOWER:
        return unicode_range_contains(unicode_lowercase_ranges,
                                      UNICODE_LOWERCASE_RANGES_COUNT, code);
    default:
        return false;
    }
}

static const char *char_predicate_name(unsigned prim_id)
{
    switch (prim_id) {
    case PCHARALPHA:
        return "char-alphabetic?";
    case PCHARNUMERIC:
        return "char-numeric?";
    case PCHARWHITE:
        return "char-whitespace?";
    case PCHARUPPER:
        return "char-upper-case?";
    case PCHARLOWER:
        return "char-lower-case?";
    default:
        return NULL;
    }
}

static unsigned char_predicate_value(unsigned prim_id, unsigned arg,
                                     const char *name)
{
    int c;
    if (!expect_char_value(arg, &c, name))
        return TOK_ERROR;
    return scheme_bool(unicode_char_predicate(prim_id, (uint32_t)c));
}

static unsigned char_transform(unsigned prim_id, unsigned arg, const char *name)
{
    int c;
    if (!expect_char_value(arg, &c, name))
        return TOK_ERROR;
    uint32_t mapped;
    if (prim_id == PCHARUP)
        mapped = unicode_upcase((uint32_t)c);
    else if (prim_id == PCHARDOWN)
        mapped = unicode_downcase((uint32_t)c);
    else
        mapped = unicode_simple_foldcase((uint32_t)c);
    return make_char((int)mapped);
}

static unsigned char_code_value(unsigned arg, const char *name)
{
    if (!IS_CHAR(arg)) {
        error_wrong_type(arg, 1, name);
        return TOK_ERROR;
    }
    int c;
    if (!expect_char_value(arg, &c, name))
        return TOK_ERROR;
    return store(c);
}

static unsigned integer_to_char_value(unsigned arg, const char *name)
{
    int64_t code;
    if (!exact_int64_value(arg, &code)) {
        if (IS_BIGNUM(arg))
            error_bad_range(arg, 1, name);
        else
            error_wrong_type(arg, 1, name);
        return TOK_ERROR;
    }
    if (!is_valid_unicode_scalar(code)) {
        error_bad_range(arg, 1, name);
        return TOK_ERROR;
    }
    return make_char((int)code);
}

// Break class and independent flags encoded by gen_unicode_grapheme.py.
enum {
    GB_CLASS = 7, GB_CONTROL = 1, GB_EXTEND = 2, GB_SPACING = 3, GB_PREPEND = 4,
    GB_PICTOGRAPHIC = 8, GB_CONSONANT = 16, GB_LINKER = 32, GB_INDIC_EXTEND = 64
};

static unsigned grapheme_property(uint32_t code)
{
    size_t lo = 0, hi = UNICODE_GRAPHEME_RANGE_COUNT;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (unicode_grapheme_ranges[mid].end < code)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo < UNICODE_GRAPHEME_RANGE_COUNT &&
                   unicode_grapheme_ranges[lo].start <= code
               ? unicode_grapheme_ranges[lo].property : 0;
}

enum hangul_class { H_NONE, H_L, H_V, H_T, H_LV, H_LVT };

static enum hangul_class hangul_class(uint32_t c)
{
    if (c < 0x1100 || c > 0xD7FB)
        return H_NONE;
    if (c <= 0x115F || (c >= 0xA960 && c <= 0xA97C))
        return H_L;
    if (c <= 0x11A7 || (c >= 0xD7B0 && c <= 0xD7C6))
        return H_V;
    if (c <= 0x11FF || c >= 0xD7CB)
        return H_T;
    if (c >= 0xAC00 && c <= 0xD7A3)
        return (c - 0xAC00) % 28 == 0 ? H_LV : H_LVT;
    return H_NONE;
}

static bool hangul_join(enum hangul_class left, enum hangul_class right)
{
    return (left == H_L && right != H_NONE && right != H_T) ||
           ((left == H_LV || left == H_V) && (right == H_V || right == H_T)) ||
           ((left == H_LVT || left == H_T) && right == H_T);
}

// Unicode 15.1 extended grapheme boundaries, expressed as character indices.
// The input bytes stay in place across collections while the string is rooted.
static unsigned grapheme_boundaries(unsigned input)
{
    GC_GUARD;
    unsigned head = 0, tail = 0;
    gc_protect(&input);
    gc_protect(&head);
    gc_protect(&tail);
    const char *s = require_string_ptr(input, "%string-grapheme-boundaries");
    if (!s)
        return TOK_ERROR;

    enum { NO_CONSONANT, CONSONANT, LINKED } indic = NO_CONSONANT;
    bool emoji_prefix = false, emoji_zwj = false, odd_regional = false;
    enum hangul_class previous_hangul = H_NONE;
    unsigned previous_class = 0;
    uint32_t previous = 0;
    size_t bytes = strlen(s), offset = 0;
    int64_t index = 0;
    while (offset < bytes) {
        uint32_t c;
        const char *error = NULL;
        if (!scheme_utf8_decode_next(s, bytes, &offset, &c, &error)) {
            show_error("%%string-grapheme-boundaries: %s", error);
            return TOK_ERROR;
        }
        unsigned flags = grapheme_property(c);
        unsigned cls = flags & GB_CLASS;
        if (c == '\r' || c == '\n')
            cls = GB_CONTROL;
        enum hangul_class hangul = hangul_class(c);
        bool regional = c >= 0x1F1E6 && c <= 0x1F1FF;
        bool zwj = c == 0x200D;

        // CR/LF and controls take precedence over every other join rule.
        bool join;
        if (previous_class == GB_CONTROL || cls == GB_CONTROL)
            join = previous == '\r' && c == '\n';
        else
            join = hangul_join(previous_hangul, hangul) ||
                   cls == GB_EXTEND || cls == GB_SPACING || zwj ||
                   previous_class == GB_PREPEND ||
                   (indic == LINKED && (flags & GB_CONSONANT)) ||
                   (emoji_zwj && (flags & GB_PICTOGRAPHIC)) ||
                   (regional && odd_regional);
        if (!index || !join)
            list_append(&head, &tail, store(index));

        if (flags & GB_CONSONANT)
            indic = CONSONANT;
        else if (flags & GB_LINKER)
            indic = indic == NO_CONSONANT ? NO_CONSONANT : LINKED;
        else if (!(flags & GB_INDIC_EXTEND))
            indic = NO_CONSONANT;
        emoji_zwj = zwj && emoji_prefix;
        emoji_prefix = (flags & GB_PICTOGRAPHIC) || (cls == GB_EXTEND && emoji_prefix);
        odd_regional = regional && !odd_regional;
        previous = c;
        previous_class = cls;
        previous_hangul = hangul;
        index++;
    }
    list_append(&head, &tail, store(index));
    return head;
}

unsigned apply_char_primitive(unsigned prim_id, unsigned argc, unsigned *argv)
{
    const char *pred_name = char_predicate_name(prim_id);
    if (pred_name) {
        return char_predicate_value(prim_id, argv[0], pred_name);
    }

    if (prim_id == PCHARUP || prim_id == PCHARDOWN || prim_id == PCHARFOLD) {
        const char *name = prim_id == PCHARUP      ? "char-upcase"
                           : prim_id == PCHARDOWN ? "char-downcase"
                                                  : "char-foldcase";
        return char_transform(prim_id, argv[0], name);
    }

    switch (prim_id) {
    case PUNICODEASSIGNED:
        return unicode_assigned_value(argv[0], "%unicode-assigned?");
    case PUNICODEPUNCTUATION:
    case PUNICODESYMBOL: {
        const char *name = prim_id == PUNICODEPUNCTUATION
                               ? "%unicode-punctuation?"
                               : "%unicode-symbol?";
        int c;
        if (!expect_char_value(argv[0], &c, name))
            return TOK_ERROR;
        const unicode_range *ranges = prim_id == PUNICODEPUNCTUATION
                                           ? unicode_punctuation_ranges
                                           : unicode_symbol_ranges;
        size_t count = prim_id == PUNICODEPUNCTUATION
                           ? UNICODE_PUNCTUATION_RANGES_COUNT
                           : UNICODE_SYMBOL_RANGES_COUNT;
        return scheme_bool(unicode_range_contains(ranges, count, (uint32_t)c));
    }
    case PCHARGRAPHEME: {
        int c;
        if (!expect_char_value(argv[0], &c, "%char-grapheme-property"))
            return TOK_ERROR;
        return store(grapheme_property((uint32_t)c));
    }
    case PSTRGRAPHEMEBOUNDARIES:
        return grapheme_boundaries(argv[0]);
    case PCHARCOMBINING: {
        int c;
        if (!expect_char_value(argv[0], &c, "%char-combining?"))
            return TOK_ERROR;
        return scheme_bool(unicode_char_has_combining_class((uint32_t)c));
    }
    case PCHARCODE:
        return char_code_value(argv[0], "char->integer");
    case PCODECHAR:
        return integer_to_char_value(argv[0], "integer->char");
    // Character comparisons (PCHAREQ..PCHARGEI are sequential)
    case PCHAREQ:
    case PCHARLT:
    case PCHARGT:
    case PCHARLE:
    case PCHARGE:
    case PCHAREQI:
    case PCHARLTI:
    case PCHARGTI:
    case PCHARLEI:
    case PCHARGEI: {
        unsigned offset = prim_id - PCHAREQ;
        return char_compare(argc, argv, (cmp_op)(offset % 5), offset >= 5);
    }
    default:
        return TOK_ERROR;
    }
}
