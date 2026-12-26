#ifndef READER_H
#define READER_H

#include "types.h"

// Lower MIT optional/rest formals without mutating the source datum.
bool formals_have_optional(unsigned formals);
bool lower_optional_formals(unsigned *params, unsigned *body);
// Return the original maximum arity for lowered bounded optional formals.
bool lowered_optional_max_arity(unsigned params, unsigned *max);

// Read and return the next token from input
unsigned read_token(void);

// The reader and symbol writer must agree on signed decimal spellings.
static inline bool decimal_exponent_marker(char c)
{
    return c == 'e' || c == 'E' || c == 's' || c == 'S' || c == 'f' ||
           c == 'F' || c == 'd' || c == 'D' || c == 'l' || c == 'L';
}

// Parse a decimal literal as an exact number (e.g. "1.5" => 3/2).
// Sets *handled to false if the string is not a plain decimal literal.
unsigned read_exact_decimal_number(const char *s, bool *handled);

// Parse one complete numeric spelling, including optional radix/exactness
// prefixes. Returns #f for invalid syntax, TOK_ERROR for allocation/size errors.
unsigned parse_number_string(const char *s, int default_radix);

// Read and parse the next object from input (from stdin)
unsigned read_obj(void);

// Read and parse the next object from specified port
unsigned read_obj_port(FILE *port);

// Read one datum from the first len bytes of data (a string port's unread
// text). Sets *consumed to the bytes the datum used, not counting any the
// reader only peeked at. *no_fold_case carries #!fold-case/#!no-fold-case
// state in and out, so it persists across reads from one string port.
unsigned read_obj_from_memory(const char *data, size_t len, size_t *consumed,
                              bool *no_fold_case);

// Read a REPL form using stdin's shared port state and retain its location.
unsigned read_obj_stdin(void);

// The same for a REPL reading from another stream (the line editor's): its
// own port state, location retained across forms.
unsigned read_obj_repl(FILE *port);

// Get the number of internally pushed-back bytes saved for a port
size_t reader_port_pending_bytes(FILE *port);

// Read or peek a byte, honoring the reader's internal port pushback
int reader_port_getc(FILE *port);
int reader_port_peekc(FILE *port);

// Read up to capacity bytes through the first newline or NUL, inclusive.
// A short result without either terminator means EOF or a stream error.
size_t reader_port_line_chunk(FILE *port, char *buf, size_t capacity);

// Put back the most recently read byte, preserving reader pushback state.
// Returns false if the byte cannot be restored.
bool reader_port_ungetc(FILE *port, int c);

// Restore a byte sequence atomically, only if all bytes match recent input
// and the entire sequence fits in the pushback buffer.
bool reader_port_unget_bytes(FILE *port, const char *bytes, size_t length);

// Record that count bytes were read from port without going through the
// reader (e.g. a bulk fread), so its saved stream offset stays in step.
void reader_port_note_bytes_read(FILE *port, size_t count);

// Discard saved reader state for a port before closing it
void reader_forget_port(FILE *port);

// Read every form of the file named by the string filename_cell, for load.
// A name that does not exist is retried with ".scm" appended, as in MIT.
// The reader's filename and position are restored afterwards. On success
// *forms_out is the list of forms (the caller must root it before
// allocating); on failure returns false with ctx.last_error set.
bool reader_read_file_forms(unsigned filename_cell, unsigned *forms_out);

// Read and parse a list from input
unsigned read_list(void);

// Read a vector literal #(...)
unsigned read_vector(void);

// Reset line/column tracking (call when switching input sources)
void reader_reset_position(void);

// Reset datum labels (call before each top-level read)
void reader_reset_labels(void);

// Restore a consistent reader after a lisp_panic longjmp interrupted a read
// (resets nesting depth, current port, and datum labels; saves the
// interrupted port's pushback). Call from the panic-recovery path.
void reader_recover_after_panic(void);

// Update datum-label cells during GC while a read is in progress
void reader_update_datum_labels(unsigned (*collector)(unsigned));

// Get current reader position for error messages
int reader_get_line(void);
int reader_get_col(void);
const char *reader_get_filename(void);

// Set current filename (for error messages)
void reader_set_filename(const char *name);

// Where the reader saw a procedure or a top-level form (see "Source
// positions" in reader.c). Keys are the body list of a lambda, named-lambda,
// procedure define or named let, and each top-level list datum.
typedef struct {
    const char *file; // interned for the life of the process; "?" if unknown
    unsigned line;    // 1-based line of the form's opening parenthesis
    int64_t name;     // atom id of the procedure's name, or -1
} source_info;
bool reader_source_info(unsigned key, source_info *out);
// Give `to` (a macro-expanded copy of the list `from`) from's position.
void reader_source_alias(unsigned from, unsigned to);
// Name the procedure whose body is `body`, if nothing named it yet; a body
// without a recorded position gets an entry with the name alone.
void reader_source_name(unsigned body, unsigned name);

#endif // READER_H
