#define _POSIX_C_SOURCE 200809L
#include "bytecode.h"
#include "compiled_pattern.h"
#include "context.h"
#include "env.h"
#include "eval.h"
#include "lineedit.h"
#include "macros.h"
#include "primitive_table.h"
#include "reader.h"
#include "types.h"
#include "writer.h"
#include <inttypes.h>
#include <locale.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

// Embedded standard library
#include "stdlib_data.h"

// Global flag for bytecode mode (default: true for performance)
static bool use_bytecode = true;
static const char *stdlib_path = NULL;

// ============================================================================
// File Loading Utilities
// ============================================================================

// Put the console ports back. A form abandoned inside with-output-to-string,
// parameterize or with-output-to-file never ran the after thunk that
// restores the port it rebound, and the session would otherwise go on
// writing into that string or file.
static void reset_console_ports(void)
{
    ctx.current_input = stdin;
    ctx.current_output = stdout;
    ctx.current_error = stderr;
    ctx.current_input_cell = 0;
    ctx.current_output_cell = 0;
    ctx.current_error_cell = 0;
}

// Restore the baseline exception, dynamic-wind and console-port state after
// a top-level form ended abnormally. The exception state lives in the system
// global environment, where the stdlib reads it (exception_state_env), not
// in the user environment the form ran in: a user define of *wind-stack*
// there would otherwise take the reset.
static void reset_toplevel_dynamic_state(void)
{
    // Read afresh for each call: setvar may collect, which moves it.
    if (!exception_state_env(0))
        return;
    unsigned dflt = lookup_silent(intern("*default-exception-handler*"),
                                  exception_state_env(0));
    if (dflt != TOK_ERROR)
        setvar(intern("*current-exception-handler*"), dflt,
               exception_state_env(0));
    setvar(intern("*wind-stack*"), 0, exception_state_env(0));
    reset_console_ports();
}

// Evaluate a top-level form (interpreter or bytecode depending on mode).
// Never re-entered: eval and load run inside the engine that calls them, so
// every call here is between top-level forms, where sweeping unreachable code
// objects and resetting the dynamic state after an error are both safe.
static unsigned eval_expr(unsigned expr, unsigned env)
{
    // Both parameters are by-value copies, so a caller's gc_protect (or the
    // alloc root in main) does not cover them. compile_toplevel and vm_run
    // both allocate, and env is still used afterwards for the error-boundary
    // setvar calls, so root them for the whole function.
    GC_GUARD;
    gc_protect(&expr);
    gc_protect(&env);

    unsigned result;
    if (use_bytecode) {
        code_object *code = compile_toplevel(expr, env);
        if (!code) // compile_toplevel has reported why
            return TOK_ERROR;
        vm_state vm;
        vm_init(&vm);
        result = vm_run(&vm, code, env);
        vm_free(&vm);
        gc_sweep_code_objects_if_due();
        gc_sweep_patterns_if_due();
    } else {
        result = eval_obj(expr, env);
    }
    // Error boundary: a non-local exit that escaped every Scheme handler
    // (e.g. the OP_ERROR_RETURN marker terminal) may have torn exception
    // state - a stale with-exception-handler wrapper left as the current
    // handler, leftover *wind-stack* frames. Restore the baseline so the next
    // REPL expression starts clean.
    if (result == TOK_ERROR)
        reset_toplevel_dynamic_state();
    return result;
}

// Check if expression is a define-syntax form
static bool is_define_syntax(unsigned expr)
{
    return IS_PAIR(expr) && IS_ATOM(car(expr)) &&
           CELL_ID(car(expr)) == ctx.kw_define_syntax;
}

static void restore_reader_context(const char *filename)
{
    reader_set_filename(filename);
    reader_reset_position();
}

// Evaluate a batch of expressions as a begin form
static unsigned eval_batch(unsigned exprs, unsigned env)
{
    // env must be rooted before the allocations below, not just exprs.
    GC_GUARD;
    gc_protect(&env);

    if (!exprs)
        return 0;
    if (!cdr(exprs))
        return eval_expr(car(exprs), env);

    gc_protect(&exprs);
    unsigned begin_atom = alloc();
    CELL_TYPE(begin_atom) = BT_ATOM;
    CELL_ID(begin_atom) = ctx.kw_begin;
    gc_protect(&begin_atom);
    unsigned begin_form = alloc_cons(begin_atom, exprs);

    return eval_expr(begin_form, env);
}

static bool eval_pending_batch(unsigned *batch, unsigned *batch_tail,
                               unsigned env, bool warn_on_error)
{
    GC_GUARD;
    gc_protect(&env);
    if (!*batch)
        return true;
    unsigned result = eval_batch(*batch, env);
    flush_error_diagnostic();
    if (result == TOK_ERROR) {
        if (warn_on_error) {
            flush_console_before_stderr();
            fprintf(stderr, "Warning: error during load\n");
        }
        return false;
    }
    *batch = 0;
    *batch_tail = 0;
    return true;
}

// Load and evaluate expressions from a port
// Returns true on success, false on error
static bool load_from_port(FILE *f, unsigned *env, bool warn_on_error,
                           const char *filename)
{
    GC_GUARD;
    const char *old_filename = reader_get_filename();
    reader_set_filename(filename);
    reader_reset_position();

    // Consecutive non-macro expressions are batched into one begin form so a
    // continuation captured in an earlier form can still be resumed from a
    // later one. A define-syntax forces the batch out first, since the macro
    // has to exist before anything after it is compiled.
    //
    // A batch that is still pending when reading stops - at a syntax error as
    // much as at EOF - has to be evaluated anyway. Dropping it would mean a
    // typo near the end of a file silently skipped every form since the last
    // define-syntax, while the forms before that define-syntax still ran.
    unsigned batch = 0, batch_tail = 0, expr = 0;
    gc_protect(&batch);
    gc_protect(&batch_tail);
    gc_protect(&expr); // the form just read, while earlier ones run

    bool ok = true;
    for (;;) {
        expr = read_obj_port(f);
        if (is_eof_object(expr))
            break;
        if (expr == TOK_ERROR || expr == TOK_CLOSE || expr == TOK_DOT) {
            if (expr != TOK_ERROR)
                show_error("unexpected reader token at top level");
            flush_error_diagnostic();
            eval_pending_batch(&batch, &batch_tail, *env, warn_on_error);
            ok = false;
            break;
        }

        if (is_define_syntax(expr)) {
            // Run the pending batch, then the define-syntax on its own.
            if (!eval_pending_batch(&batch, &batch_tail, *env,
                                    warn_on_error)) {
                ok = false;
                break;
            }
            list_append(&batch, &batch_tail, expr);
            if (!eval_pending_batch(&batch, &batch_tail, *env,
                                    warn_on_error)) {
                ok = false;
                break;
            }
        } else {
            // A procedural macro's transformer runs when the batch holding
            // its use is compiled, and may call what the forms before the
            // use define: those must have run by then.
            if (batch && macros_form_uses_procedural_macro(expr, *env) &&
                !eval_pending_batch(&batch, &batch_tail, *env,
                                    warn_on_error)) {
                ok = false;
                break;
            }
            list_append(&batch, &batch_tail, expr);
        }

        *env = maybe_gc(*env, 75);
    }

    // Evaluate the final batch
    if (ok)
        ok = eval_pending_batch(&batch, &batch_tail, *env, warn_on_error);
    restore_reader_context(old_filename);
    return ok;
}

// ============================================================================
// Standard Library Loading
// ============================================================================

// Read a whole stdlib file into memory, NUL-terminated; NULL on failure.
static char *read_stdlib_file(const char *path, size_t *length)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return NULL;
    size_t cap = 1 << 16, len = 0;
    char *text = malloc(cap + 1);
    while (text) {
        len += fread(text + len, 1, cap - len, f);
        if (len < cap)
            break;
        char *grown = realloc(text, 2 * cap + 1);
        if (!grown) {
            free(text);
            text = NULL;
            break;
        }
        text = grown;
        cap *= 2;
    }
    bool failed = ferror(f);
    fclose(f);
    if (!text || failed) {
        free(text);
        return NULL;
    }
    text[len] = '\0';
    *length = len;
    return text;
}

// Load the stdlib from its text. The primitives it neither defines nor
// assigns are integrated first (env.h), as MIT's runtime is compiled with
// its primitives integrated: a user define or set! of car then leaves map
// and the rest alone.
static bool load_stdlib_text(const char *text, size_t length, unsigned *env,
                             bool warn_on_error, const char *name)
{
    env_integrate_primitives(*env, text, length);
    FILE *f = fmemopen((void *)text, length, "r");
    if (!f)
        return false;
    // An unbuffered memory stream makes every character read a libc refill,
    // each of which walks all open streams; give it a real buffer.
    setvbuf(f, NULL, _IOFBF, 1 << 16);
    compile_postponing = text == stdlib_scm;
    bool loaded = load_from_port(f, env, warn_on_error, name);
    compile_postponing = false;
    reader_forget_port(f);
    if (fclose(f) != 0 || !loaded)
        return false;
    const char *changed = env_integrations_changed();
    if (changed) {
        fprintf(stderr,
                "Error: the stdlib rebinds %s, a primitive its code has "
                "integrated\n", changed);
        return false;
    }
    return true;
}

static bool load_stdlib(unsigned *env)
{
    if (stdlib_path) {
        size_t length = 0;
        char *text = read_stdlib_file(stdlib_path, &length);
        if (!text) {
            fprintf(stderr, "Error: cannot open stdlib: %s\n", stdlib_path);
            return false;
        }
        bool loaded = load_stdlib_text(text, length, env, false, stdlib_path);
        free(text);
        if (!loaded) {
            fprintf(stderr, "Error: could not load stdlib: %s\n", stdlib_path);
            return false;
        }
        return true;
    }

    if (!load_stdlib_text(stdlib_scm, stdlib_scm_len, env, true,
                          "<stdlib>")) {
        fprintf(stderr, "Error: could not load embedded stdlib\n");
        return false;
    }
    return true;
}

// ============================================================================
// Main Entry Point
// ============================================================================

// Store command line for (command-line) primitive
int saved_argc = 0;
char **saved_argv = NULL;

static void print_usage(const char *prog)
{
    fprintf(stderr, "Usage: %s [options] [file.scm]\n", prog);
    fprintf(stderr, "Options:\n");
    fprintf(stderr,
            "  --interpreter  Use CPS interpreter instead of bytecode VM\n");
    fprintf(stderr,
            "  --stdlib PATH   Load stdlib from PATH instead of embedded copy\n");
    fprintf(stderr, "  --help         Show this help message\n");
}

// Report a REPL result the way MIT does: ";Value: ..." for each value,
// ";Unspecified return value" for the unspecific object and ";No values"
// for (values). At a terminal the report starts on a fresh line and is
// followed by a blank line, as in MIT's REPL; piped output keeps a blank
// line before each report instead.
static void repl_report_line(unsigned value)
{
    if (value == CELL_UNSPECIFIC) {
        puts(";Unspecified return value");
    } else {
        printf(";Value: ");
        write_obj(value);
        puts("");
    }
}

static void repl_report_value(unsigned x, bool terminal_layout)
{
    if (terminal_layout) {
        if (port_mid_line(stdout))
            putchar('\n');
    } else {
        putchar('\n');
    }
    if (IS_MULTIVAL(x) && proper_list_silent(CELL_CAR(x))) {
        unsigned vals = CELL_CAR(x);
        if (!vals)
            puts(";No values");
        for (; vals; vals = cdr(vals))
            repl_report_line(car(vals));
    } else {
        repl_report_line(x);
    }
    if (terminal_layout)
        putchar('\n');
    port_note_line_position(stdout, false);
}

int main(int argc, char **argv)
{
    c_stack_guard_init();
    setlocale(LC_CTYPE, "");
    // A diagnostic still held when the program exits - (exit) mid-form, a
    // fatal error - is printed then.
    atexit(flush_error_diagnostic);

    // Parse command line options
    int file_arg = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--interpreter") == 0) {
            use_bytecode = false;
        } else if (strcmp(argv[i], "--stdlib") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "--stdlib requires a path\n");
                print_usage(argv[0]);
                return 1;
            }
            stdlib_path = argv[++i];
        } else if (strcmp(argv[i], "--help") == 0 ||
                   strcmp(argv[i], "-h") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if (strcmp(argv[i], "--") == 0) {
            // Stop processing options; remaining args are for the script.
            if (i + 1 < argc)
                file_arg = i + 1;
            break;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            print_usage(argv[0]);
            return 1;
        } else {
            file_arg = i;
            break;
        }
    }

    // (command-line) is the program's view of its own invocation: a script
    // sees its name followed by its own arguments, without vesper's options
    // or the "--" that ended them. The REPL sees just the command name.
    if (file_arg > 0) {
        saved_argc = argc - file_arg;
        saved_argv = argv + file_arg;
    } else {
        saved_argc = argc > 0 ? 1 : 0;
        saved_argv = argv;
    }

    // Initialize the heap first
    init_heap();

    // Initialize keywords and special atoms
    init_keywords();

    // Create default environment with primitives. Static rather than
    // automatic: the REPL assigns it after setjmp and reads it again after a
    // longjmp, which leaves a non-volatile automatic variable indeterminate.
    static unsigned env;
    env = default_environment();

    // This implementation detail is needed while bootstrapping the standard
    // library, but does not belong in every freshly-created user environment.
    // Keeping it out of default_environment also avoids making internal
    // bootstrap bindings part of the public primitive set.
    GC_GUARD;
    gc_protect(&env);
    for (unsigned id = 0; id < PRIM_COUNT; id++)
        if (primitive_table[id].flags & PRIM_BOOTSTRAP)
            define_primitive(primitive_table[id].name, id, env);

    // Set up automatic GC during allocation
    set_alloc_gc_root(&env);
    // The exception machinery reads its state from here (see
    // exception_state_env). Set before the stdlib loads so that an error
    // raised during loading is dispatched the same way as one raised later.
    ctx.global_environment = env;

    // Load standard library. Its macros keep the core keywords they were
    // written with (see macros_freeze_core_keywords).
    macros_freezing_core_keywords = true;
    bool stdlib_loaded = load_stdlib(&env);
    macros_freezing_core_keywords = false;
    if (!stdlib_loaded)
        return 1;

    // Keep a pristine standard-library environment as the source for
    // isolated R7RS import environments.  User definitions added to the
    // interaction environment after this point must not leak into eval.
    ctx.r7rs_environment = clone_environment(env);
    if (ctx.r7rs_environment == TOK_ERROR) {
        fprintf(stderr, "Error: could not clone standard environment\n");
        return 1;
    }

    // User code runs in a child of the stdlib's environment, as in MIT:
    // user-initial-environment under system-global-environment (env.h). A
    // user define then shadows a stdlib name for user code only. The r7rs
    // template above was cloned from the system frame, so (environment ...)
    // and scheme-report-environment see none of this.
    //
    // User code reaches the system frame through a link of its own, which
    // is also what system-global-environment names from now on: only code
    // whose environment ends in the link the stdlib was loaded through
    // (ctx.global_environment) sees the integrated primitives (env.h). So a
    // user set! of car reaches user code and (eval '(car x)
    // system-global-environment), as in MIT, but not the stdlib.
    {
        unsigned sys = env;
        gc_protect(&sys);
        unsigned frame = car(sys);
        gc_protect(&frame);
        unsigned visible = alloc_cons(frame, 0);
        gc_protect(&visible);
        env = extend_env_empty(visible);
        ctx.user_environment = env;
        setvar(intern("system-global-environment"), visible, sys);
        setvar(intern("user-initial-environment"), env, sys);
        gc_unprotect(3);
    }

    if (!use_bytecode) {
        fprintf(
            stderr,
            "; CPS interpreter mode (use default for faster bytecode VM)\n");
    }

    // Execute file if provided
    if (file_arg > 0) {
        FILE *f = fopen(argv[file_arg], "r");
        if (!f) {
            fprintf(stderr, "Cannot open file: %s\n", argv[file_arg]);
            return 1;
        }
        bool loaded = load_from_port(f, &env, false, argv[file_arg]);
        reader_forget_port(f);
        if (fclose(f) != 0) {
            fprintf(stderr, "Error closing file: %s\n", argv[file_arg]);
            return 1;
        }
        if (loaded && getenv("VESPER_BENCH_STATS")) {
            uint64_t cells = ctx.collected_nursery_cells +
                             (ctx.nursery_ptr - ctx.nursery_start);
            uint64_t external = ctx.collected_external_entries +
                                gc_tracked_external_count(true);
            fprintf(stderr, "vesper-stats %" PRIu64 " %" PRIu64 " %" PRIu64
                            " %u %u\n", cells, ctx.promoted_cells, external,
                    ctx.minor_gc_count, ctx.major_gc_count);
        }
        return loaded ? 0 : 1;
    }

    // REPL with error recovery
    reader_set_filename("<stdin>");
    bool interactive = isatty(fileno(stdin));
    // Both ends on a terminal: the entry's newline is echoed where the
    // output goes, and reports take MIT's terminal layout.
    static bool terminal_layout;
    terminal_layout = interactive && isatty(fileno(stdout));

    // On a terminal (both ends) the REPL reads through the line editor:
    // a stream that delivers whole edited entries, so the reader sees the
    // same bytes it would read from a cooked terminal. Otherwise - piped
    // input, or output redirected - stdin is read directly, as always.
    // Static, like env, because it is read again after a panic longjmp.
    static FILE *edited_input = NULL;
    if (interactive && lineedit_available())
        edited_input = lineedit_open("]=> ", "... ",
                                     lineedit_default_history_path());

    // Piped/non-interactive input behaves like running a script: report
    // failure via the exit code if any top-level form errored, matching
    // the file-argument path below. An interactive session keeps exiting
    // 0 on EOF regardless (matching common REPL convention - the user has
    // already seen and moved past any earlier error). Static for the same
    // setjmp reason as env: a panic must count as an error.
    static bool had_error = false;
    // Set while recovering, so a panic during recovery exits rather than
    // looping back here.
    static bool recovering = false;

    panic_jmp_set = true;
    if (setjmp(panic_jmp) != 0) {
        if (recovering) {
            flush_console_before_stderr();
            fprintf(stderr, "Fatal error: could not recover; exiting\n");
            return 1;
        }
        recovering = true;
        had_error = true;
        // A panic never comes from inside the line editor, but the terminal
        // must not be left raw whatever happened.
        lineedit_restore_terminal();
        // Recovered from a fatal error - reset and continue. The longjmp
        // skipped every GC_GUARD cleanup and every vm_run exit, so drop the
        // dangling shadow-stack roots and VM chain before running a
        // collection, then root env again: its own protection went with the
        // rest. It also skipped any restore of suppress_error_output, so clear
        // it here or a panic raised inside compile-time constant folding would
        // silence diagnostics for the rest of the session.
        ctx.suppress_error_output = false;
        flush_console_before_stderr();
        fprintf(stderr, "Returning to REPL...\n");
        gc_recover_after_panic();
        gc_protect(&env);
        set_alloc_gc_root(&env);
        reader_recover_after_panic();
        macros_reset_expansion_depth();
        env = gc(env);
        // Also puts the console ports back: the abandoned form's
        // dynamic-wind and parameterize frames never ran their after thunks.
        reset_toplevel_dynamic_state();
        recovering = false;
    }

    for (;;) {
        unsigned expr;
        if (edited_input) {
            // The editor draws the prompt when it needs another entry.
            lineedit_new_datum();
            expr = read_obj_repl(edited_input);
        } else {
            if (interactive) {
                printf("]=> ");
                fflush(stdout);
            }
            expr = read_obj_stdin();
        }
        if (is_eof_object(expr))
            break;
        // The terminal echoed the entry's newline.
        if (terminal_layout)
            port_note_line_position(stdout, false);
        if (expr == TOK_ERROR) {
            flush_error_diagnostic();
            had_error = true;
            if (ferror(edited_input ? edited_input : stdin))
                break;
            continue;
        }
        if (expr == TOK_CLOSE || expr == TOK_DOT) {
            show_error("unexpected reader token at top level");
            flush_error_diagnostic();
            had_error = true;
            continue;
        }
        unsigned x = eval_expr(expr, env);
        flush_error_diagnostic();
        if (x == TOK_ERROR) {
            // Already reported, as "Unhandled exception: ..." or by the
            // diagnostic just printed. At a terminal a blank line follows,
            // as after a value.
            had_error = true;
            if (terminal_layout) {
                putchar('\n');
                port_note_line_position(stdout, false);
            }
        } else {
            repl_report_value(x, terminal_layout);
        }
        env = gc(env);
    }

    return (!interactive && had_error) ? 1 : 0;
}
