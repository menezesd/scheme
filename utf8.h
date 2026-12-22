#ifndef UTF8_H
#define UTF8_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Length of the UTF-8 sequence a lead byte starts: 1 to 4, or 0 for a byte
// that cannot start one (a continuation byte, or 0xC0, 0xC1, 0xF5-0xFF).
size_t scheme_utf8_sequence_length(unsigned char lead);
// Diagnostics are optional. Pass NULL to test validity without a message.
bool scheme_utf8_decode_next(const char *s, size_t byte_len, size_t *offset,
                             uint32_t *codepoint, const char **error_msg);
// Validate s[0, byte_len) as UTF-8 without U+0000, storing its character
// count and whether it is all ASCII through whichever pointers are non-NULL.
bool scheme_utf8_count_range(const char *s, size_t byte_len, size_t *chars,
                             bool *ascii, const char **error_msg);
bool scheme_utf8_count_chars(const char *s, size_t *chars,
                             const char **error_msg);
// Check a NUL-terminated string, using its validated classification if cached.
bool scheme_utf8_is_ascii(const char *s);

// The character of s, a registered string buffer, at char_index. False if
// there is none, or s is no such buffer.
bool scheme_utf8_char_at(const char *s, size_t char_index, uint32_t *code);
// Return the byte length for ASCII strings, or false for multibyte input.
bool scheme_utf8_ascii_length(const char *s, size_t *length);
// Use the cached character count as the byte length for validated ASCII.
size_t scheme_utf8_byte_length(const char *s);
bool scheme_utf8_byte_offset_for_index(const char *s, size_t char_index,
                                       bool allow_end, size_t *byte_offset,
                                       const char **error_msg);
// Keep a registered buffer's cached information valid after one character,
// at char_index and now starting at byte_offset, was replaced in place by
// ascii_char or a non-ASCII character of a different width, leaving the
// buffer byte_len bytes long.
void scheme_utf8_note_char_replaced(const char *s, size_t char_index,
                                    size_t byte_offset, bool ascii_char,
                                    size_t byte_len);
// Width of an encodable Scheme string scalar, or zero if invalid or NUL.
size_t scheme_utf8_scalar_width(uint32_t codepoint);
bool scheme_utf8_encode_scalar(uint32_t codepoint, char out[4], size_t *len);

#endif
