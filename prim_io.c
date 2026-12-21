/**
 * @file prim_io.c
 * @brief I/O operations (read, write, display, ports, string ports)
 *
 * Implements Scheme I/O primitives:
 *
 * ## Output Operations
 * - display: Human-readable output (strings unquoted)
 * - write: Machine-readable output (strings quoted, escapes shown)
 * - newline: Output a newline character
 * - write-char: Output a single character
 *
 * ## Input Operations
 * - read: Parse an S-expression from input
 * - read-char: Read a single character
 * - read-char-no-hang: Read without waiting on an unready interactive port
 * - peek-char: Look at next character without consuming
 * - char-ready?: Check if a character is available
 * - eof-object?: Test for end-of-file
 *
 * ## Port Types
 * - File ports: Standard FILE* based I/O
 * - String ports: In-memory I/O using string buffers
 * - Current ports: Dynamically bound current-input/output-port
 *
 * All operations support optional port argument; defaults to current port.
 */

#include "prim_internal.h"
#include "utf8.h"
#include <errno.h>
#include <poll.h>
#include <sys/stat.h>

// Writers used by the output primitives. Each reports its own failure (for
// example data nested too deeply) and returns false, so the primitive can
// raise instead of silently producing partial output.
typedef bool (*object_writer)(unsigned, FILE *);

// ============================================================================
// Line position of file output, for fresh-line
// ============================================================================
//
// Whether the last character written to a FILE* was other than a newline,
// for the few files a program writes to. A string port answers the same
// question from its buffer. An untracked file - just opened, or evicted
// from the table - counts as at the start of a line.

#define TRACKED_FILES 16
static struct {
    FILE *file;
    bool mid_line;
} tracked_files[TRACKED_FILES];
static unsigned tracked_files_next;

void port_note_line_position(FILE *file, bool mid_line)
{
    for (unsigned i = 0; i < TRACKED_FILES; i++) {
        if (tracked_files[i].file == file) {
            tracked_files[i].mid_line = mid_line;
            return;
        }
    }
    if (!mid_line)
        return; // the default for an untracked file
    unsigned slot = tracked_files_next++ % TRACKED_FILES;
    tracked_files[slot].file = file;
    tracked_files[slot].mid_line = true;
}

bool port_mid_line(FILE *file)
{
    for (unsigned i = 0; i < TRACKED_FILES; i++)
        if (tracked_files[i].file == file)
            return tracked_files[i].mid_line;
    return false;
}

static bool text_ends_line(const char *s, size_t len)
{
    return len > 0 && s[len - 1] == '\n';
}

// Record where writing arg (with display or write) left fport. Only a
// displayed string, character or symbol can end in a newline; anything
// written with write ends in a delimiter or a digit. Empty text leaves the
// position as it was.
static void note_object_output(FILE *fport, unsigned arg, bool displayed)
{
    const char *text = NULL;
    if (displayed && IS_STRING(arg))
        text = GET_STRING_PTR(arg);
    else if (displayed && IS_SYMBOL(arg) && atom_is_valid(arg))
        text = ctx.atom_table[CELL_ID(arg)];
    if (text) {
        size_t len = strlen(text);
        if (len > 0)
            port_note_line_position(fport, !text_ends_line(text, len));
        return;
    }
    if (displayed && IS_CHAR(arg)) {
        port_note_line_position(fport, CELL_ID(arg) != '\n');
        return;
    }
    port_note_line_position(fport, true);
}

static bool display_checked(unsigned arg, FILE *fp)
{
    if (IS_STRING(arg)) {
        char *s = require_string_ptr(arg, "display");
        if (!s)
            return false;
        fputs(s, fp);
        return true;
    }
    return display_obj_port_checked(arg, fp);
}

static unsigned write_arg_to_string_port(unsigned arg, string_port *sport,
                                         const char *name,
                                         object_writer writer)
{
    char *buf = NULL;
    size_t buflen = 0;
    FILE *memfp = open_memstream(&buf, &buflen);
    if (!memfp) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }

    bool ok = writer(arg, memfp);

    if (fclose(memfp) != 0) {
        free(buf);
        show_error("%s: write failed", name);
        return TOK_ERROR;
    }
    if (!ok) {
        free(buf);
        return TOK_ERROR;
    }
    // Strings, and so string ports, cannot hold U+0000 (displaying the
    // character #\null writes one). Refuse it rather than silently
    // truncating the output at the NUL byte.
    if (memchr(buf, 0, buflen)) {
        free(buf);
        show_error("%s: null character cannot be stored in a string", name);
        return TOK_ERROR;
    }
    if (!strport_puts(sport, buf)) {
        free(buf);
        show_error("%s: string port write failed", name);
        return TOK_ERROR;
    }
    free(buf);
    return arg;
}

// Every textual write to a file port starts here: the port must be textual,
// and console output still buffered must reach the file ahead of anything
// written to standard error.
static bool begin_file_port_text_write(FILE *fport, const char *name)
{
    if (!require_textual_file_port(fport, name))
        return false;
    if (fport == stderr)
        flush_console_before_stderr();
    return true;
}

// Ports with a live reader (terminals, pipes) get each write at once; a
// regular file keeps its output buffered until a flush, close or exit, like
// MIT's file ports. The transcript follows the console. A buffered port's
// stdio still writes whenever its buffer fills (or, for a line-buffered
// console, at each newline), so a failure there is reported here, once.
static bool flush_output_and_transcript(FILE *fport, const char *name)
{
    if (!file_output_flushes_each_write(fport)) {
        if (ferror(fport)) {
            clearerr(fport);
            show_error("%s: write failed", name);
            return false;
        }
        return true;
    }
    if (!flush_file_port(fport, name))
        return false;
    if (ctx.transcript && fport == ctx.current_output &&
        !flush_file_port(ctx.transcript, name))
        return false;
    return true;
}

static bool write_arg_to_file_port(unsigned arg, FILE *fport, const char *name,
                                   object_writer writer)
{
    if (!begin_file_port_text_write(fport, name))
        return false;
    if (!writer(arg, fport))
        return false;
    if (ctx.transcript && fport == ctx.current_output &&
        !writer(arg, ctx.transcript))
        return false;
    return flush_output_and_transcript(fport, name);
}

static bool write_newline_to_file_port(FILE *fport)
{
    if (!begin_file_port_text_write(fport, "newline"))
        return false;
    fprintf(fport, "\n");
    if (ctx.transcript && fport == ctx.current_output)
        fprintf(ctx.transcript, "\n");
    port_note_line_position(fport, false);
    return flush_output_and_transcript(fport, "newline");
}

static bool encode_char_utf8(int c, char encoded[4], size_t *encoded_len,
                             const char *name)
{
    if ((unsigned)c < 0x80) {
        encoded[0] = (char)c;
        *encoded_len = 1;
        return true;
    }
    if (!scheme_utf8_encode_scalar((uint32_t)c, encoded, encoded_len)) {
        show_error("%s: invalid character", name);
        return false;
    }
    return true;
}

// Append LEN bytes (no NUL among them) to a string output port.
static bool string_port_append(string_port *sport, const char *data,
                               size_t len, const char *name)
{
    if (len == 0)
        return true;
    if (len > SIZE_MAX - sport->len - 1 ||
        !strport_ensure_capacity(sport, sport->len + len + 1)) {
        show_error("%s: string port write failed", name);
        return false;
    }
    memcpy(sport->data + sport->len, data, len);
    sport->len += len;
    sport->data[sport->len] = '\0';
    return true;
}

static bool write_char_to_string_port(string_port *sport, int c,
                                      const char *name)
{
    if (c == 0) {
        show_error("%s: null character cannot be stored in a string", name);
        return false;
    }
    char encoded[4];
    size_t encoded_len;
    if (!encode_char_utf8(c, encoded, &encoded_len, name))
        return false;
    return string_port_append(sport, encoded, encoded_len, name);
}

static bool write_char_to_file_port(FILE *fport, int c, const char *name)
{
    if (!begin_file_port_text_write(fport, name))
        return false;
    char encoded[4];
    size_t encoded_len;
    if (!encode_char_utf8(c, encoded, &encoded_len, name))
        return false;
    if (fwrite(encoded, 1, encoded_len, fport) != encoded_len ||
        (ctx.transcript && fport == ctx.current_output &&
         fwrite(encoded, 1, encoded_len, ctx.transcript) != encoded_len) ||
        !flush_output_and_transcript(fport, name)) {
        show_error("%s: write failed", name);
        return false;
    }
    port_note_line_position(fport, c != '\n');
    return true;
}

static void close_reader_stream(FILE *port)
{
    reader_forget_port(port);
    fclose(port);
}

// True if bytes already sit in the FILE*'s stdio read buffer. poll() only
// sees the underlying fd, so without this a port can report "not ready"
// while read-char would return instantly from the buffer. Reaching into
// FILE internals is not portable, hence the per-libc branches and the
// conservative fallback.
static bool file_has_buffered_input(FILE *fp)
{
#if defined(__GLIBC__)
    return fp->_IO_read_ptr < fp->_IO_read_end;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__NetBSD__) ||     \
    defined(__OpenBSD__)
    return fp->_r > 0;
#else
    (void)fp;
    return false; // Conservative: fall through to poll()
#endif
}

// char-ready? and u8-ready? for a file port: #t when a read would not block -
// pushed-back or buffered input, end of file or an error (the read returns
// at once), or a descriptor poll() reports readable - #f when it would, and
// TOK_ERROR (reported under NAME) when the port is unusable.
static unsigned file_input_ready(FILE *fport, const char *name)
{
    if (reader_port_pending_bytes(fport) > 0 || feof(fport) || ferror(fport) ||
        file_has_buffered_input(fport))
        return ctx.atom_true;
    int fd = fileno(fport);
    if (fd < 0)
        return ctx.atom_true; // Not a real file descriptor, assume ready

    struct pollfd pfd = {.fd = fd, .events = POLLIN, .revents = 0};
    int ret = poll(&pfd, 1, 0); // Non-blocking check
    if (ret < 0) {
        if (errno == EINTR)
            return ctx.atom_false;
        show_error("%s: poll failed", name);
        return TOK_ERROR;
    }
    // POLLERR also means the operation will not block.  Some Unix special
    // files, notably /dev/null on macOS, report EOF this way. Let the read
    // operation surface a real I/O error; only POLLNVAL means that the
    // descriptor itself is invalid - and poll(2) reports even that for some
    // valid special files on macOS (including /dev/null), so confirm the
    // descriptor before treating it as an actual invalid-port error.
    if (pfd.revents & POLLNVAL) {
        struct stat st;
        if (fstat(fd, &st) != 0) {
            show_error("%s: port error", name);
            return TOK_ERROR;
        }
        return ctx.atom_true;
    }
    return scheme_bool(ret > 0 &&
                       (pfd.revents & (POLLIN | POLLHUP | POLLERR)));
}

// Validate each continuation as it arrives. The first continuation also
// determines whether a three- or four-byte sequence is overlong, encodes a
// surrogate, or exceeds Unicode's upper bound.
static const char *utf8_prefix_error(unsigned char lead, unsigned char byte,
                                     size_t index)
{
    if ((byte & 0xC0) != 0x80)
        return "invalid UTF-8 continuation byte";
    if (index == 1 &&
        ((lead == 0xE0 && byte < 0xA0) ||
         (lead == 0xED && byte >= 0xA0) ||
         (lead == 0xF0 && byte < 0x90) ||
         (lead == 0xF4 && byte >= 0x90)))
        return "invalid UTF-8 sequence";
    return NULL;
}

// Readiness of the first byte is not enough for a UTF-8 character. Inspect
// up to four bytes without blocking, then restore them so the actual read (or
// a different operation) sees the original stream unchanged.
static unsigned file_character_ready(FILE *fport, const char *name)
{
    unsigned ready = file_input_ready(fport, name);
    if (ready != ctx.atom_true)
        return ready;

    bool had_eof = feof(fport) != 0;
    int first = reader_port_getc(fport);
    if (first == EOF) {
        if (!had_eof && !ferror(fport))
            clearerr(fport);
        return ctx.atom_true; // EOF or an error is immediately observable.
    }
    char bytes[4];
    bytes[0] = (char)first;
    size_t count = 1;
    size_t width = scheme_utf8_sequence_length((unsigned char)first);
    if (width == 0)
        width = 1; // The read will report an invalid leading byte.
    while (count < width) {
        ready = file_input_ready(fport, name);
        if (ready != ctx.atom_true)
            break;
        int next = reader_port_getc(fport);
        if (next == EOF) {
            if (!had_eof && !ferror(fport))
                clearerr(fport);
            break; // A truncated sequence or read error is ready to report.
        }
        bytes[count++] = (char)next;
        if (utf8_prefix_error((unsigned char)first, (unsigned char)next,
                              count - 1))
            break; // The reader can report this error without another byte.
    }
    if (!reader_port_unget_bytes(fport, bytes, count)) {
        show_error("%s: could not restore input", name);
        return TOK_ERROR;
    }
    return ready;
}

static int extract_optional_port(unsigned argc, unsigned *argv,
                                 unsigned argc_with_port, port_dir dir,
                                 FILE **fport, string_port **sport,
                                 const char *name)
{
    int port_index = (argc == argc_with_port) ? (int)argc_with_port - 1 : -1;
    return extract_port_argv(argv, port_index, dir, fport, sport, name);
}

static unsigned write_object_with_optional_port(unsigned argc, unsigned *argv,
                                                const char *name,
                                                object_writer writer)
{
    unsigned arg = argv[0];
    FILE *fport;
    string_port *sport;
    int ptype = extract_optional_port(argc, argv, 2, PORT_OUTPUT, &fport,
                                      &sport, name);
    if (ptype == -1)
        return TOK_ERROR;
    if (ptype == 1 && writer == display_checked && IS_STRING(arg)) {
        // Nothing to format: skip the memory stream.
        char *s = require_string_ptr(arg, name);
        if (!s || !string_port_append(sport, s,
                                      *s ? scheme_utf8_byte_length(s) : 0,
                                      name))
            return TOK_ERROR;
        return arg;
    }
    if (ptype == 1) {
        // Numbers, characters, symbols and the like print the same under
        // every writer (atoms are never shared): format them in place
        // rather than through a memory stream.
        char buf[NUMBER_BUF_SIZE];
        size_t len;
        if (write_atom_to_buffer(arg, writer != display_checked, buf,
                                 sizeof(buf), &len)) {
            if (memchr(buf, 0, len)) {
                show_error("%s: null character cannot be stored in a string",
                           name);
                return TOK_ERROR;
            }
            if (!string_port_append(sport, buf, len, name))
                return TOK_ERROR;
            return arg;
        }
        return write_arg_to_string_port(arg, sport, name, writer);
    }
    if (!write_arg_to_file_port(arg, fport, name, writer))
        return TOK_ERROR;
    note_object_output(fport, arg, writer == display_checked);
    return arg;
}

static bool reject_reader_token(unsigned result, const char *name)
{
    if (result == TOK_CLOSE || result == TOK_DOT) {
        show_error("%s: unexpected reader token", name);
        note_error_kind("read");
        return false;
    }
    // Malformed input surfaces as a read-error? condition.
    if (result == TOK_ERROR)
        note_error_kind("read");
    return true;
}

/* Returns 1 for a character, 0 for EOF, and -1 for an invalid sequence. */
static int read_or_peek_utf8_file_char(FILE *fport, bool peek,
                                       uint32_t *codepoint, char bytes[4],
                                       size_t *byte_len, const char **error_msg)
{
    int c = reader_port_getc(fport);
    if (c == EOF)
        return 0;
    bytes[0] = (char)c;
    *byte_len = c < 0x80 ? 1 : scheme_utf8_sequence_length((unsigned char)c);
    if (*byte_len == 0) {
        *error_msg = "invalid UTF-8 leading byte";
        *byte_len = 1;
        goto restore_input_pos;
    }
    for (size_t i = 1; i < *byte_len; i++) {
        c = reader_port_getc(fport);
        if (c == EOF) {
            *error_msg = "truncated UTF-8 sequence";
            *byte_len = i;
            goto restore_input_pos;
        }
        bytes[i] = (char)c;
        const char *prefix_error = utf8_prefix_error(
            (unsigned char)bytes[0], (unsigned char)c, i);
        if (prefix_error) {
            *error_msg = prefix_error;
            *byte_len = i + 1;
            goto restore_input_pos;
        }
    }
    size_t offset = 0;
    if (*byte_len == 1) {
        // U+0000 is a valid character on a file port even though strings
        // (and so string ports) cannot hold it.
        *codepoint = (unsigned char)bytes[0];
    } else if (!scheme_utf8_decode_next(bytes, *byte_len, &offset, codepoint,
                                        error_msg)) {
        goto restore_input_pos;
    }

    if (!peek)
        return 1;

restore_input_pos:
    // Restore on every path so a failed read leaves the port position
    // untouched; otherwise one bad byte is silently skipped
    if (!reader_port_unget_bytes(fport, bytes, *byte_len)) {
        *error_msg = "could not restore input";
        return -1;
    }
    return *error_msg ? -1 : 1;
}

static int read_or_peek_utf8_string_char(string_port *port, bool peek,
                                         uint32_t *codepoint, size_t *byte_len,
                                         const char **error_msg)
{
    size_t end = port->pos;
    if (end >= port->len)
        return 0;
    unsigned char lead = (unsigned char)port->data[end];
    if (lead && lead < 0x80) {
        *codepoint = lead;
        end++;
    } else if (!scheme_utf8_decode_next(port->data, port->len, &end, codepoint,
                                        error_msg)) {
        return -1;
    }
    *byte_len = end - port->pos;
    if (!peek)
        port->pos = end;
    return 1;
}

static unsigned read_or_peek_char(FILE *fport, string_port *sport, int ptype,
                                  bool peek, const char *name)
{
    if (ptype == 0 && !require_textual_file_port(fport, name))
        return TOK_ERROR;
    uint32_t codepoint;
    char bytes[4];
    size_t byte_len = 0;
    const char *utf8_error = NULL;
    int status = ptype == 1
        ? read_or_peek_utf8_string_char(sport, peek, &codepoint, &byte_len,
                                       &utf8_error)
        : read_or_peek_utf8_file_char(fport, peek, &codepoint, bytes,
                                     &byte_len, &utf8_error);
    if (status == 0) {
        if (ptype == 0 && ferror(fport)) {
            show_error("%s: read failed", name);
            return TOK_ERROR;
        }
        return CELL_EOF_OBJECT;
    }
    if (status < 0) {
        show_error("%s: %s", name,
                   utf8_error ? utf8_error : "invalid UTF-8 sequence");
        return TOK_ERROR;
    }
    if (ptype == 1 && !peek) {
        sport->last_read_pos = sport->pos - byte_len;
        sport->last_read_len = byte_len;
        sport->last_read_char = (int)codepoint;
        sport->last_read_valid = true;
        if (sport->source_string != ctx.atom_false)
            sport->source_pos_chars++;
        sport->last_read_source_pos = sport->source_pos_chars;
    }
    return make_char((int)codepoint);
}

static unsigned read_or_peek_u8(FILE *fport, string_port *sport, int ptype,
                                bool peek, const char *name)
{
    int c;
    if (ptype == 1) {
        c = peek ? strport_peekc(sport) : strport_getc(sport);
    } else {
        c = peek ? reader_port_peekc(fport) : reader_port_getc(fport);
    }
    if (c == EOF) {
        if (ptype == 0 && ferror(fport)) {
            show_error("%s: read failed", name);
            return TOK_ERROR;
        }
        return CELL_EOF_OBJECT;
    }
    return store(c & 0xff);
}

static bool grow_read_buffer(char **heap, const char *small, size_t used,
                             size_t *cap, const char *name, const char *too_long)
{
    size_t new_cap;
    if (!checked_grow_capacity_size(*cap, 1, &new_cap)) {
        show_error("%s: %s", name, too_long);
        return false;
    }
    bool on_stack = *heap == NULL;
    char *newbuf = checked_realloc_size(*heap, new_cap);
    if (!newbuf) {
        show_error("%s: out of memory", name);
        return false;
    }
    if (on_stack)
        memcpy(newbuf, small, used);
    *heap = newbuf;
    *cap = new_cap;
    return true;
}

static unsigned read_string_from_string_port(string_port *port, int64_t count,
                                             const char *name)
{
    size_t start = port->pos, end = start;
    size_t consumed = 0;
    const char *error = NULL;
    if (port->source_ascii) {
        size_t remaining = port->len - start;
        consumed = (uint64_t)count < remaining ? (size_t)count : remaining;
        end += consumed;
    } else {
        while (end < port->len && consumed < (uint64_t)count) {
            unsigned char lead = (unsigned char)port->data[end];
            if (lead && lead < 0x80) {
                end++;
            } else {
                uint32_t scalar;
                if (!scheme_utf8_decode_next(port->data, port->len, &end,
                                             &scalar, &error))
                    break;
            }
            consumed++;
        }
    }
    port->pos = end;
    if (port->source_string != ctx.atom_false)
        port->source_pos_chars += consumed;
    if (error) {
        show_error("%s: %s", name, error);
        return TOK_ERROR;
    }
    if (!consumed)
        return CELL_EOF_OBJECT;
    char *result = checked_string_copy_len(port->data + start, end - start);
    if (!result) {
        show_error("%s: out of memory", name);
        return TOK_ERROR;
    }
    return make_string_owned(result);
}

static unsigned read_line_from_string_port(string_port *port)
{
    if (port->pos >= port->len)
        return CELL_EOF_OBJECT;
    const char *line = port->data + port->pos;
    size_t remaining = port->len - port->pos;
    const char *newline = memchr(line, '\n', remaining);
    size_t len = newline ? (size_t)(newline - line) : remaining;
    const char *nul = port->source_ascii ? NULL : memchr(line, '\0', len);
    if (nul) {
        port->pos += (size_t)(nul - line) + 1;
        show_error("read-line: null character in string");
        return TOK_ERROR;
    }
    size_t consumed = len + (newline != NULL);
    port->pos += consumed;

    bool source_backed = port->source_string != ctx.atom_false;
    size_t chars = consumed;
    const char *error = NULL;
    if (!port->source_ascii &&
        !scheme_utf8_count_range(line, source_backed ? consumed : len, &chars,
                                 NULL, &error)) {
        show_error("read-line: %s", error ? error : "invalid UTF-8 sequence");
        return TOK_ERROR;
    }
    if (source_backed)
        port->source_pos_chars += chars;
    char *copy = checked_string_copy_len(line, len);
    if (!copy) {
        show_error("read-line: out of memory");
        return TOK_ERROR;
    }
    return make_string_immutable_owned(copy);
}

static unsigned read_string_value(unsigned count_arg, unsigned argc,
                                  unsigned *argv, const char *name)
{
    int64_t count;
    if (!expect_nonneg_int64(count_arg, &count, name))
        return TOK_ERROR;
    FILE *fport;
    string_port *sport;
    int ptype = extract_optional_port(argc, argv, 2, PORT_INPUT, &fport,
                                      &sport, name);
    if (ptype == -1)
        return TOK_ERROR;
    if (ptype == 0 && !require_textual_file_port(fport, name))
        return TOK_ERROR;
    if (count == 0)
        return make_string_copy("");
    if (ptype == 1)
        return read_string_from_string_port(sport, count, name);
    char small[128];
    char *heap = NULL;
    char *buf = small;
    size_t cap = sizeof(small);
    size_t n = 0;
    for (int64_t chars = 0; chars < count; chars++) {
        uint32_t codepoint;
        char bytes[4];
        size_t byte_len = 0;
        const char *utf8_error = NULL;
        int status = read_or_peek_utf8_file_char(fport, false, &codepoint,
                                                bytes, &byte_len, &utf8_error);
        if (status == 0)
            break;
        if (status < 0) {
            free(heap);
            show_error("%s: %s", name,
                       utf8_error ? utf8_error : "invalid UTF-8 sequence");
            return TOK_ERROR;
        }
        if (codepoint == 0) {
            free(heap);
            show_error("%s: null character cannot be stored in a string",
                       name);
            return TOK_ERROR;
        }
        if (n > SIZE_MAX - byte_len - 1) {
            free(heap);
            show_error("%s: string too long", name);
            return TOK_ERROR;
        }
        // A scalar needs at most four bytes, so doubling the buffer once
        // leaves space for both the scalar and the terminator.
        if (n + byte_len >= cap) {
            if (!grow_read_buffer(&heap, small, n, &cap, name,
                                  "string too long")) {
                free(heap);
                return TOK_ERROR;
            }
            buf = heap;
        }
        memcpy(buf + n, bytes, byte_len);
        n += byte_len;
    }
    if (ferror(fport)) {
        free(heap);
        show_error("%s: read failed", name);
        return TOK_ERROR;
    }
    if (n == 0) {
        free(heap);
        return CELL_EOF_OBJECT;
    }
    if (heap) {
        heap[n] = '\0';
    } else {
        heap = checked_string_copy_len(small, n);
        if (!heap) {
            show_error("%s: out of memory", name);
            return TOK_ERROR;
        }
    }
    return make_string_owned(heap);
}

static unsigned write_string_value(unsigned argc, unsigned *argv,
                                   const char *name)
{
    char *str = require_string_ptr(argv[0], name);
    if (!str)
        return TOK_ERROR;
    size_t char_len;
    const char *utf8_error = NULL;
    if (!scheme_utf8_count_chars(str, &char_len, &utf8_error)) {
        show_error("%s: %s", name,
                   utf8_error ? utf8_error : "invalid UTF-8 string");
        return TOK_ERROR;
    }
    if (char_len >= UINT_MAX || char_len > INT64_MAX) {
        show_error("%s: string too long", name);
        return TOK_ERROR;
    }
    int64_t start = 0;
    int64_t end = (int64_t)char_len;
    if (argc >= 3) {
        if (!expect_index(argv[2], (unsigned)char_len + 1, &start, name))
            return TOK_ERROR;
        if (argc >= 4) {
            if (!expect_index(argv[3], (unsigned)char_len + 1, &end, name))
                return TOK_ERROR;
        }
    }
    if (start > end) {
        show_error("%s: invalid range", name);
        return TOK_ERROR;
    }
    size_t start_byte = 0, end_byte = 0;
    if (start != end &&
        ((start && !scheme_utf8_byte_offset_for_index(
                       str, (size_t)start, true, &start_byte, &utf8_error)) ||
         !scheme_utf8_byte_offset_for_index(str, (size_t)end, true,
                                             &end_byte, &utf8_error))) {
        show_error("%s: %s", name,
                   utf8_error ? utf8_error : "invalid UTF-8 string");
        return TOK_ERROR;
    }
    FILE *fport;
    string_port *sport;
    int ptype = argc >= 2 ? extract_port_argv(argv, 1,
                                             PORT_OUTPUT, &fport, &sport, name)
                          : extract_port_argv(argv, -1, PORT_OUTPUT, &fport,
                                             &sport, name);
    if (ptype == -1)
        return TOK_ERROR;
    if (ptype == 0 && !begin_file_port_text_write(fport, name))
        return TOK_ERROR;
    if (ptype == 1) {
        if (!string_port_append(sport, str + start_byte, end_byte - start_byte,
                                name))
            return TOK_ERROR;
    } else {
        size_t slice_len = end_byte - start_byte;
        if ((slice_len > 0 &&
             fwrite(str + start_byte, 1, slice_len, fport) != slice_len) ||
            (ctx.transcript && fport == ctx.current_output &&
             slice_len > 0 &&
             fwrite(str + start_byte, 1, slice_len, ctx.transcript) !=
                 slice_len) ||
            !flush_output_and_transcript(fport, name)) {
            show_error("%s: write failed", name);
            return TOK_ERROR;
        }
        if (slice_len > 0)
            port_note_line_position(
                fport, !text_ends_line(str + start_byte, slice_len));
    }
    return 0;
}

unsigned apply_io_primitive(unsigned prim_id, unsigned argc, unsigned *argv)
{
    switch (prim_id) {
    case PDISPLAY: {
        return write_object_with_optional_port(argc, argv, "display",
                                               display_checked);
    }
    case PWRITE: {
        return write_object_with_optional_port(argc, argv, "write",
                                               write_obj_port_checked);
    }
    case PWRITESHARED: {
        return write_object_with_optional_port(argc, argv, "write-shared",
                                               write_shared_obj_port_checked);
    }
    case PWRITESIMPLE: {
        return write_object_with_optional_port(argc, argv, "write-simple",
                                               write_simple_obj_port_checked);
    }
    case PFRESHLINE: {
        // A newline unless the port is at the start of a line (MIT).
        FILE *port;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_OUTPUT, &port,
                                          &sport, "fresh-line");
        if (ptype == -1)
            return TOK_ERROR;
        if (ptype == 1) {
            if (sport->len > 0 && sport->data[sport->len - 1] != '\n' &&
                !write_char_to_string_port(sport, '\n', "fresh-line"))
                return TOK_ERROR;
        } else if (port_mid_line(port) && !write_newline_to_file_port(port)) {
            return TOK_ERROR;
        }
        return 0;
    }
    case PNEWLINE: {
        FILE *port;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_OUTPUT, &port,
                                          &sport, "newline");
        if (ptype == -1) return TOK_ERROR;

        if (ptype == 1) {
            if (!write_char_to_string_port(sport, '\n', "newline"))
                return TOK_ERROR;
        } else {
            if (!write_newline_to_file_port(port))
                return TOK_ERROR;
        }
        return 0;
    }
    case PREAD: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "read");
        if (ptype == -1) return TOK_ERROR;
        if (ptype == 1) {
            // String port: use fmemopen on remaining content
            size_t source_start_pos = sport->pos;
            size_t remaining = sport->len - sport->pos;
            if (remaining == 0) {
                return CELL_EOF_OBJECT;
            }
            FILE *mem = fmemopen(sport->data + sport->pos, remaining, "r");
            if (!mem) {
                show_error("read: failed to create memory stream");
                return TOK_ERROR;
            }
            unsigned result =
                read_obj_string_port(mem, &sport->reader_no_fold_case);
            // Update string port position based on how much was consumed
            long consumed = ftell(mem);
            if (consumed < 0) {
                close_reader_stream(mem);
                show_error("read: failed to update string port position");
                return TOK_ERROR;
            }
            size_t pending = reader_port_pending_bytes(mem);
            if ((size_t)consumed < pending) {
                close_reader_stream(mem);
                show_error("read: invalid reader pushback state");
                return TOK_ERROR;
            }
            size_t advanced = (size_t)consumed - pending;
            sport->pos += advanced;
            if (sport->source_string != ctx.atom_false) {
                size_t consumed_chars = advanced;
                const char *utf8_error = NULL;
                if (!sport->source_ascii &&
                    !scheme_utf8_count_range(sport->data + source_start_pos,
                                             advanced, &consumed_chars, NULL,
                                             &utf8_error)) {
                    close_reader_stream(mem);
                    show_error("read: invalid UTF-8 sequence");
                    return TOK_ERROR;
                }
                sport->source_pos_chars += consumed_chars;
            }
            reader_forget_port(mem);
            if (fclose(mem) != 0) {
                show_error("read: close failed");
                return TOK_ERROR;
            }
            if (!reject_reader_token(result, "read"))
                return TOK_ERROR;
            return result;
        }
        unsigned result = read_obj_port(fport);
        if (!reject_reader_token(result, "read"))
            return TOK_ERROR;
        return result;
    }
    case PREADCHAR: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "read-char");
        if (ptype == -1) return TOK_ERROR;
        return read_or_peek_char(fport, sport, ptype, false, "read-char");
    }
    case PREADCHARNOHANG: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "read-char-no-hang");
        if (ptype == -1)
            return TOK_ERROR;
        if (ptype == 0) {
            if (!require_textual_file_port(fport, "read-char-no-hang"))
                return TOK_ERROR;
            unsigned ready = file_character_ready(fport, "read-char-no-hang");
            if (ready != ctx.atom_true)
                return ready; // #f, or TOK_ERROR
        }
        return read_or_peek_char(fport, sport, ptype, false,
                                 "read-char-no-hang");
    }
    case PUNREADCHAR: {
        CHECK_CHAR(argv[0], "unread-char");
        int c = GET_CHAR_CODE(argv[0]);
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 2, PORT_INPUT, &fport,
                                          &sport, "unread-char");
        if (ptype == -1)
            return TOK_ERROR;
        if (ptype == 0 && !require_textual_file_port(fport, "unread-char"))
            return TOK_ERROR;
        if (ptype == 1 && sport->source_string != ctx.atom_false &&
            sport->last_read_valid) {
            // Source mutations can change byte widths before the last read.
            // Match the saved character position first, then locate that
            // character in the current encoding. Reads since read-char must
            // still invalidate pushback even if they consumed the same text.
            size_t previous = 0;
            const char *utf8_error = NULL;
            bool valid = sport->source_pos_chars > 0 &&
                sport->source_pos_chars == sport->last_read_source_pos &&
                scheme_utf8_byte_offset_for_index(
                    sport->data, sport->source_pos_chars - 1, false,
                    &previous, &utf8_error);
            uint32_t current = 0;
            size_t after = previous;
            if (valid)
                valid = scheme_utf8_decode_next(sport->data, sport->len,
                                               &after, &current, &utf8_error) &&
                        after == sport->pos && current == (uint32_t)sport->last_read_char;
            if (valid) {
                sport->last_read_pos = previous;
                sport->last_read_len = after - previous;
            } else {
                sport->last_read_valid = false;
            }
        }
        if (ptype == 1) {
            if (!sport->last_read_valid ||
                sport->last_read_char != c ||
                sport->pos != sport->last_read_pos + sport->last_read_len) {
                show_error("unread-char: character was not most recently read");
                return TOK_ERROR;
            }
            sport->pos = sport->last_read_pos;
            if (sport->source_string != ctx.atom_false &&
                sport->source_pos_chars > 0)
                sport->source_pos_chars--;
            sport->last_read_valid = false;
            return argv[0];
        }
        char encoded[4];
        size_t encoded_len = 0;
        if (!encode_char_utf8(c, encoded, &encoded_len, "unread-char"))
            return TOK_ERROR;
        if (!reader_port_unget_bytes(fport, encoded, encoded_len)) {
            show_error("unread-char: character was not most recently read");
            return TOK_ERROR;
        }
        return argv[0];
    }
    case PPEEKCHAR: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "peek-char");
        if (ptype == -1) return TOK_ERROR;
        return read_or_peek_char(fport, sport, ptype, true, "peek-char");
    }
    case PWRITECHAR: {
        CHECK_CHAR(argv[0], "write-char");
        int c = GET_CHAR_CODE(argv[0]);
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 2, PORT_OUTPUT, &fport,
                                          &sport, "write-char");
        if (ptype == -1) return TOK_ERROR;
        if (ptype == 1) {
            if (!write_char_to_string_port(sport, c, "write-char"))
                return TOK_ERROR;
        } else {
            if (!write_char_to_file_port(fport, c, "write-char"))
                return TOK_ERROR;
        }
        return 0;
    }
    case PEOF: {
        return scheme_bool(is_eof_object(argv[0]));
    }
    case PEOFOBJECT:
        return CELL_EOF_OBJECT;
    case PCHARREADY: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "char-ready?");
        if (ptype == -1) return TOK_ERROR;
        if (ptype == 0 && !require_textual_file_port(fport, "char-ready?"))
            return TOK_ERROR;

        if (ptype == 1) {
            // String port: never blocks (a char or the eof object is ready)
            return ctx.atom_true;
        }
        return file_character_ready(fport, "char-ready?");
    }
    case PU8READY: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "u8-ready?");
        if (ptype == -1) return TOK_ERROR;
        if (ptype == 1)
            return ctx.atom_true; // Never blocks: a byte or eof is ready
        return file_input_ready(fport, "u8-ready?");
    }
    case PPEEKU8: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "peek-u8");
        if (ptype == -1) return TOK_ERROR;
        return read_or_peek_u8(fport, sport, ptype, true, "peek-u8");
    }
    case PREADSTRING: {
        return read_string_value(argv[0], argc, argv, "read-string");
    }
    case PWRITESTRING: {
        return write_string_value(argc, argv, "write-string");
    }
    case PREADLINE: {
        FILE *fport;
        string_port *sport;
        int ptype = extract_optional_port(argc, argv, 1, PORT_INPUT, &fport,
                                          &sport, "read-line");
        if (ptype == -1) return TOK_ERROR;
        if (ptype == 0 && !require_textual_file_port(fport, "read-line"))
            return TOK_ERROR;
        if (ptype == 1)
            return read_line_from_string_port(sport);

        // Keep short lines on the stack until they have been validated.
        char small[128];
        char *heap = NULL;
        char *buf = small;
        size_t cap = sizeof(small);
        size_t len = 0;

        int c;
        for (;;) {
            c = reader_port_getc(fport);
            if (c == EOF || c == '\n')
                break;
            if (c == 0) {
                free(heap);
                show_error("read-line: null character in string");
                return TOK_ERROR;
            }
            if (len + 1 >= cap) {
                if (!grow_read_buffer(&heap, small, len, &cap, "read-line",
                                      "line too long")) {
                    free(heap);
                    return TOK_ERROR;
                }
                buf = heap;
            }
            buf[len++] = (char)c;
        }

        if (c == EOF && ferror(fport)) {
            free(heap);
            show_error("read-line: read failed");
            return TOK_ERROR;
        }

        // EOF with no characters read -> return eof-object
        if (c == EOF && len == 0) {
            free(heap);
            return CELL_EOF_OBJECT;
        }

        const char *utf8_error = NULL;
        if (!scheme_utf8_count_range(buf, len, NULL, NULL, &utf8_error)) {
            free(heap);
            show_error("read-line: %s",
                       utf8_error ? utf8_error : "invalid UTF-8 sequence");
            return TOK_ERROR;
        }
        if (heap) {
            heap[len] = '\0';
        } else {
            heap = checked_string_copy_len(small, len);
            if (!heap) {
                show_error("read-line: out of memory");
                return TOK_ERROR;
            }
        }
        return make_string_immutable_owned(heap);
    }
    case PEXIT: {
        // (exit) or (exit code)
        int code = 0;
        if (argc == 1 &&
            !expect_exit_code(argv[0], &code, "exit")) {
                return TOK_ERROR;
        }
        exit(code);
    }
    default:
        return TOK_ERROR;
    }
}
