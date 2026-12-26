#include "utf8.h"
#include "context.h"
#include <stdlib.h>
#include <string.h>

size_t scheme_utf8_sequence_length(unsigned char lead)
{
    if (lead < 0x80)
        return 1;
    if (lead >= 0xC2 && lead <= 0xDF)
        return 2;
    if (lead >= 0xE0 && lead <= 0xEF)
        return 3;
    if (lead >= 0xF0 && lead <= 0xF4)
        return 4;
    return 0;
}

bool scheme_utf8_decode_next(const char *s, size_t byte_len, size_t *offset,
                             uint32_t *codepoint, const char **error_msg)
{
    if (*offset >= byte_len) {
        if (error_msg)
            *error_msg = "invalid UTF-8 offset";
        return false;
    }

    const unsigned char *bytes = (const unsigned char *)s;
    unsigned char b0 = bytes[*offset];
    if (b0 == 0) {
        if (error_msg)
            *error_msg = "null character in string";
        return false;
    }
    if (b0 < 0x80) {
        *codepoint = b0;
        (*offset)++;
        return true;
    }

    size_t needed = scheme_utf8_sequence_length(b0);
    if (needed == 0) {
        if (error_msg)
            *error_msg = "invalid UTF-8 leading byte";
        return false;
    }
    if (byte_len - *offset < needed) {
        if (error_msg)
            *error_msg = "truncated UTF-8 sequence";
        return false;
    }
    // The lead byte keeps 7 - needed payload bits.
    uint32_t value = b0 & (0x7Fu >> needed);
    for (size_t i = 1; i < needed; i++) {
        unsigned char b = bytes[*offset + i];
        if ((b & 0xC0) != 0x80) {
            if (error_msg)
                *error_msg = "invalid UTF-8 continuation byte";
            return false;
        }
        value = (value << 6) | (uint32_t)(b & 0x3F);
    }

    // Valid two-byte leads and a continuation already imply U+0080–U+07FF.
    if (needed > 2 &&
        (((needed == 3) ? value < 0x800 : value < 0x10000) ||
         !is_valid_unicode_scalar((int64_t)value))) {
        if (error_msg)
            *error_msg = "invalid UTF-8 sequence";
        return false;
    }

    *codepoint = value;
    *offset += needed;
    return true;
}

bool scheme_utf8_count_range(const char *s, size_t byte_len, size_t *chars,
                             bool *ascii, const char **error_msg)
{
    size_t offset = 0;
    size_t count = 0;
    bool all_ascii = true;
    while (offset < byte_len) {
        unsigned char b = (unsigned char)s[offset];
        if (b != 0 && b < 0x80) {
            // A word containing only nonzero ASCII bytes contributes one
            // character per byte. memcpy also permits unaligned ranges.
            uint64_t word;
            if (byte_len - offset >= sizeof(word)) {
                memcpy(&word, s + offset, sizeof(word));
                const uint64_t ones = UINT64_C(0x0101010101010101);
                const uint64_t high = UINT64_C(0x8080808080808080);
                if (!((word | ((word - ones) & ~word)) & high)) {
                    offset += sizeof(word);
                    count += sizeof(word);
                    continue;
                }
            }
            offset++;
        } else {
            uint32_t codepoint;
            if (!scheme_utf8_decode_next(s, byte_len, &offset, &codepoint,
                                         error_msg))
                return false;
            all_ascii = false;
        }
        count++;
    }
    if (chars)
        *chars = count;
    if (ascii)
        *ascii = all_ascii;
    return true;
}

// Strings are UTF-8 without a length header, so counting characters or
// finding the byte offset of an index is a scan from the start. For
// registered string buffers the result of the first count is cached in the
// buffer's registry slot: the character count plus one, with the high bit set
// when every character is ASCII (character and byte offsets then coincide).
// In-place edits keep the bit exact (see string_cache_note_splice).
// Counts that do not fit the slot are simply not cached.
#define STRING_INFO_ASCII 0x80000000u
#define STRING_INFO_COUNT_MASK 0x7FFFFFFFu

size_t scheme_utf8_byte_length(const char *s)
{
    string_utf8_cache *cache = string_buffer_cache(s);
    if (cache && (cache->info & STRING_INFO_ASCII))
        return (cache->info & STRING_INFO_COUNT_MASK) - 1;
    return strlen(s);
}

bool scheme_utf8_ascii_length(const char *s, size_t *length)
{
    string_utf8_cache *cache = string_buffer_cache(s);
    if (cache && cache->info) {
        if (!(cache->info & STRING_INFO_ASCII))
            return false;
        if (length)
            *length = (cache->info & STRING_INFO_COUNT_MASK) - 1;
        return true;
    }

    const char *end = s;
    for (; *end; end++)
        if ((unsigned char)*end >= 0x80)
            return false;
    size_t count = (size_t)(end - s);
    if (cache && count < STRING_INFO_COUNT_MASK)
        cache->info = (unsigned)(count + 1) | STRING_INFO_ASCII;
    if (length)
        *length = count;
    return true;
}

bool scheme_utf8_is_ascii(const char *s)
{
    return scheme_utf8_ascii_length(s, NULL);
}

// Character count and ASCII-ness of a registered buffer, computed at most
// once. Returns NULL for unregistered pointers and invalid UTF-8, leaving
// the caller to take the uncached path (which reports the error).
static string_utf8_cache *cached_string_info(const char *s, size_t *chars,
                                             bool *ascii)
{
    string_utf8_cache *cache = string_buffer_cache(s);
    if (!cache)
        return NULL;
    if (cache->info == 0) {
        size_t count;
        bool all_ascii;
        const char *ignored = NULL;
        if (!scheme_utf8_count_range(s, strlen(s), &count, &all_ascii,
                                     &ignored))
            return NULL;
        if (count >= STRING_INFO_COUNT_MASK)
            return NULL;
        cache->info = (unsigned)(count + 1) | (all_ascii ? STRING_INFO_ASCII : 0);
    }
    *chars = (cache->info & STRING_INFO_COUNT_MASK) - 1;
    *ascii = (cache->info & STRING_INFO_ASCII) != 0;
    return cache;
}

bool scheme_utf8_count_chars(const char *s, size_t *chars,
                             const char **error_msg)
{
    bool ascii;
    if (cached_string_info(s, chars, &ascii))
        return true;
    return scheme_utf8_count_range(s, strlen(s), chars, NULL, error_msg);
}

static size_t utf8_sequence_length(unsigned char lead)
{
    if (lead < 0x80)
        return 1;
    if (lead < 0xE0)
        return 2;
    if (lead < 0xF0)
        return 3;
    return 4;
}

// One 32-bit byte position per 128 scalars. Buffers too large to
// guarantee representable positions keep the size_t cursor alone.
enum { CHECKPOINT_STRIDE = 128 };
struct utf8_checkpoints {
    size_t cursor;
    size_t filled; // highest initialized block
    uint32_t offsets[];
};

void string_cache_reset_offsets(string_utf8_cache *cache)
{
    if (cache->indexed)
        free(cache->points);
    *cache = (string_utf8_cache){.info = cache->info};
}

// Extend only as far as needed. A slice near the beginning of a large
// string should not require another pass over the rest of the buffer.
static size_t checkpoint_offset(const char *s, struct utf8_checkpoints *points,
                                size_t block)
{
    size_t offset = points->offsets[points->filled];
    while (points->filled < block) {
        for (unsigned j = 0; j < CHECKPOINT_STRIDE; j++)
            offset += utf8_sequence_length((unsigned char)s[offset]);
        points->offsets[++points->filled] = (uint32_t)offset;
    }
    return points->offsets[block];
}

// The cached count guarantees valid UTF-8. Keep local walks on the
// per-buffer cursor, including when scans of several strings interleave.
static size_t cached_offset(const char *s, string_utf8_cache *cache,
                            size_t chars, size_t target)
{
    size_t index = cache->index;
    struct utf8_checkpoints *points = cache->indexed ? cache->points : NULL;
    size_t offset = points ? points->cursor : cache->offset;
    size_t distance = index > target ? index - target : target - index;
    if (distance >= CHECKPOINT_STRIDE) {
        // A short prefix is cheap to read directly. Keep the cursor at
        // the distant edit so copying that prefix to successive positions
        // does not rebuild a checkpoint table after every width change.
        if (target <= 8) {
            size_t prefix = 0;
            for (size_t i = 0; i < target; i++)
                prefix += utf8_sequence_length((unsigned char)s[prefix]);
            return prefix;
        }
        if (target < distance) {
            index = offset = 0;
            distance = target;
        }
        // A reverse scan can start at the terminator without a table.
        if (!points && distance >= CHECKPOINT_STRIDE &&
            target + 1 < chars && chars >= 4 * CHECKPOINT_STRIDE &&
            chars <= UINT32_MAX / 4) {
            size_t count = chars / CHECKPOINT_STRIDE + 1;
            points = checked_malloc_size(sizeof(*points) +
                                         count * sizeof(uint32_t));
            if (points) {
                points->filled = 0;
                points->offsets[0] = 0;
                cache->points = points;
                cache->indexed = true;
            }
        }
        size_t block = target / CHECKPOINT_STRIDE;
        if (points && (target != chars || block <= points->filled)) {
            // Prefer a closer checkpoint on the right when already known.
            if (target % CHECKPOINT_STRIDE > CHECKPOINT_STRIDE / 2 &&
                block < points->filled)
                block++;
            index = block * CHECKPOINT_STRIDE;
            offset = checkpoint_offset(s, points, block);
        } else if (target + 1 >= chars) {
            index = chars;
            offset = strlen(s);
        }
    }
    for (; index < target; index++)
        offset += utf8_sequence_length((unsigned char)s[offset]);
    for (; index > target; index--) {
        do {
            offset--;
        } while (((unsigned char)s[offset] & 0xC0) == 0x80);
    }
    cache->index = (unsigned)target;
    if (points)
        points->cursor = offset;
    else
        cache->offset = offset;
    return offset;
}

bool scheme_utf8_char_at(const char *s, size_t char_index, uint32_t *code)
{
    size_t chars;
    bool ascii;
    string_utf8_cache *cache = cached_string_info(s, &chars, &ascii);
    if (!cache || char_index >= chars)
        return false;
    if (ascii) {
        *code = (unsigned char)s[char_index];
        return true;
    }
    size_t offset = cached_offset(s, cache, chars, char_index);
    size_t end = offset + utf8_sequence_length((unsigned char)s[offset]);
    return scheme_utf8_decode_next(s, end, &offset, code, NULL);
}

bool scheme_utf8_byte_offset_for_index(const char *s, size_t char_index,
                                       bool allow_end, size_t *byte_offset,
                                       const char **error_msg)
{
    size_t chars;
    bool ascii;
    string_utf8_cache *cache = cached_string_info(s, &chars, &ascii);
    if (cache) {
        if (char_index > chars || (char_index == chars && !allow_end)) {
            if (error_msg)
                *error_msg = "index out of bounds";
            return false;
        }
        if (ascii) {
            *byte_offset = char_index;
            return true;
        }
        *byte_offset = cached_offset(s, cache, chars, char_index);
        return true;
    }

    size_t byte_len = strlen(s);
    size_t offset = 0;
    size_t count = 0;
    while (offset < byte_len && count < char_index) {
        uint32_t codepoint;
        if (!scheme_utf8_decode_next(s, byte_len, &offset, &codepoint,
                                     error_msg))
            return false;
        count++;
    }
    if (count == char_index && (allow_end || offset < byte_len)) {
        *byte_offset = offset;
        return true;
    }
    if (error_msg)
        *error_msg = "index out of bounds";
    return false;
}

void string_cache_note_splice(string_utf8_cache *cache, size_t char_index,
                              size_t byte_offset, size_t byte_len)
{
    string_cache_reset_offsets(cache);
    if (!cache->info)
        return;
    // The character count is unchanged. Every character takes at least one
    // byte, so the buffer is all ASCII exactly when its byte length equals
    // that count; this restores the fast paths once the last non-ASCII
    // character is overwritten.
    size_t chars = (cache->info & STRING_INFO_COUNT_MASK) - 1;
    if (byte_len == chars)
        cache->info |= STRING_INFO_ASCII;
    else
        cache->info &= ~STRING_INFO_ASCII;
    // Resume at the edit so sequential replacements can step forward.
    cache->index = (unsigned)char_index;
    cache->offset = byte_offset;
}

size_t scheme_utf8_scalar_width(uint32_t codepoint)
{
    if (codepoint <= 0x7F)
        return codepoint != 0;
    if (!is_valid_unicode_scalar((int64_t)codepoint))
        return 0;
    if (codepoint <= 0x7FF)
        return 2;
    if (codepoint <= 0xFFFF)
        return 3;
    return 4;
}

bool scheme_utf8_encode_scalar(uint32_t codepoint, char out[4], size_t *len)
{
    size_t width = scheme_utf8_scalar_width(codepoint);
    if (!width)
        return false;
    if (width == 1) {
        out[0] = (char)codepoint;
    } else if (width == 2) {
        out[0] = (char)(0xC0 | (codepoint >> 6));
        out[1] = (char)(0x80 | (codepoint & 0x3F));
    } else if (width == 3) {
        out[0] = (char)(0xE0 | (codepoint >> 12));
        out[1] = (char)(0x80 | ((codepoint >> 6) & 0x3F));
        out[2] = (char)(0x80 | (codepoint & 0x3F));
    } else {
        out[0] = (char)(0xF0 | (codepoint >> 18));
        out[1] = (char)(0x80 | ((codepoint >> 12) & 0x3F));
        out[2] = (char)(0x80 | ((codepoint >> 6) & 0x3F));
        out[3] = (char)(0x80 | (codepoint & 0x3F));
    }
    *len = width;
    return true;
}
