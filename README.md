# Vesper

A compact R5RS-inspired Scheme interpreter written in C, featuring a bytecode
compiler, generational copying garbage collector, hygienic macros, and full
numeric tower. Where the standards leave room, behavior follows MIT/GNU Scheme,
which `make test-diff` checks it against.

## Features

- **Bytecode Compiler**: Compiles to bytecode for a stack-based VM with peephole optimization
- **Garbage Collection**: Generational copying collector: a nursery promoted into Cheney semispaces
- **Tail Call Optimization**: Proper tail calls in both interpreter and VM
- **R5RS Compliance**: Passes standard compliance tests including tricky edge cases
- **Numeric Tower**: Integers, bignums, rationals, floats, and complex numbers
- **Hygienic Macros**: Full `syntax-rules` with referential transparency, and
  MIT's procedural `er-macro-transformer`, `rsc-macro-transformer` and
  `sc-macro-transformer` (with `close-syntax`, `make-syntactic-closure`,
  `identifier?` and `identifier=?`)
- **First-Class Continuations**: Full `call/cc` with multi-shot continuation support
- **SRFI Support**: SRFI-1 (lists), SRFI-2 (`and-let*`), SRFI-8 (`receive`),
  SRFI-9 (records), SRFI-26 (cut/cute), SRFI-27 (random bits), SRFI-28 (`format`)
- **Ports**: File I/O, string ports, and bytevector ports with standard Scheme port operations
- **Unicode Strings**: UTF-8 strings with table-driven normalization, case folding,
  and character predicates from Unicode 15.1

## Building

```bash
make          # Build the interpreter
make debug    # Build with debug symbols
make sanitize # Build with AddressSanitizer/UBSan
make ubsan    # Build with UBSan only
make test     # Run the Scheme test suite (test.scm) on the bytecode VM
make test-interpreter # Run the same suite on the CPS interpreter
make test-file # Run test.scm as a file in both engines
make test-c   # Run the C unit tests
make test-prop # Run property_tests.scm in both execution engines
make test-unicode-grapheme # Check Unicode 15.1 grapheme boundaries in both engines
make test-numeric-oracle # Check exact arithmetic, float rounding, and complex radices in both engines
python3 tools/test_numeric_oracle.py --seed 17  # Repeat with an alternate set of cases
make test-port-readiness # Check nonblocking UTF-8 reads on a blocking pipe in both engines
make test-r5rs # Run the R5RS conformance tests in both engines
make test-stress # Run the stress tests (stress_tests.scm)
make test-repl-exit # Check REPL exit codes and input handling in both engines
make test-backtrace # Check the backtraces of unhandled errors in both engines
make test-lineedit # Drive the REPL's line editor through a pseudo-terminal
make test-fuzz # Differential fuzzing: random programs must print the same in both engines
make lint     # GC-safety lint of the C sources (tools/lint_gc.py)
make test-gcstress # Run a workload under forced collections in both engines
make test-stdlib # Compile the library and test wrappers with a rebound apply
make test-translate # Run test.scm with all bytecode translated for the fast loop, and with none
make test-diff # Compare semantic probes, in both engines, against MIT Scheme (skipped without mit-scheme)
make test-sanitize # Run bounded AddressSanitizer/UBSan smoke tests
make test-ubsan # Run bounded UBSan-only smoke tests
make bench    # Time the programs in bench/
make test-all # Run every test target above except test-sanitize
make clean    # Remove build artifacts
make unicode-tables # Download the Unicode 15.1 data files and regenerate the tables
```

### Debugging aids

`VESPER_GC_STRESS=N` forces a minor collection every N allocations instead of
waiting for the 256K-cell nursery to fill. A reference that was never rooted
otherwise survives almost every run and fails only when a collection happens
to land on the wrong allocation, which makes rooting bugs look like flaky,
layout-dependent failures. Small values are slow but deterministic:

```bash
VESPER_GC_STRESS=1000 ./vesper myprogram.scm
```

`VESPER_GC_STRESS_MAJOR=N` does the same for full collections. Minor GC only
touches the nursery, so on its own it barely exercises the semispace flip,
promotion, or the card-table scan for old-to-young pointers.

`make test-gcstress` runs two workloads in both engines at several collection
intervals. `macro_gc_tests.scm` uses a minimal library so a collection can
land during the first macro expansion. `gc_stress_tests.scm` exercises the
full library. Both run as part of `make test-all`.

The collectors free the malloc'd payloads of dead strings, vectors, bignums,
ports and the like from lists of the cells that own one, rather than by
visiting every dead cell, so each constructor of such a cell must call
`gc_note_external`. `VESPER_GC_VERIFY=1` checks those lists against a walk of
the heap at every collection and aborts on a cell that was never noted; it
combines with the stress settings above.

`VESPER_TRANSLATE_AT=N` translates bytecode for the fast loop on its Nth run
instead of its second. With 1 everything goes through the fast loop, and with
0 nothing does, which tells a bug there from one in the compiler.

These GC and translation settings take unsigned decimal digits. Empty,
malformed, and out-of-range values use the defaults of 0 for GC stress
and verification and 2 for translation.

Building with `-DVESPER_GC_TRAP_FREE_CELLS` additionally aborts the moment a
reclaimed cell is dereferenced, which points at the stale read rather than the
corruption it causes later. It is compile-time because `car`/`cdr` are the
hottest functions in the interpreter.

On some Apple Clang/macOS combinations, ASan can hang before `main` while the
sanitizer runtime initializes shadow memory. `make test-sanitize` reports that
case as a bounded skip; `make test-ubsan` still provides runtime undefined
behavior checks on those systems.

### Requirements

- GCC or Clang with C11 support
- GNU Make
- Standard C library with math support (`-lm`)

## Usage

### Interactive REPL

```bash
./vesper
]=> (+ 1 2 3)

;Value: 6
]=> (define (factorial n)
      (if (= n 0) 1 (* n (factorial (- n 1)))))

;Value: factorial
]=> (factorial 50)

;Value: 30414093201713378043612608166064768844377641568960512000000000000
]=> (display "hi")
hi
;Unspecified return value
]=> (values)

;No values
```

At a terminal each report starts on a fresh line and is followed by a blank
line, as in MIT's REPL; `fresh-line` gives programs the same tool, writing a
newline only when the port is not already at the start of a line.

As in MIT Scheme, expressions whose value is unspecified - a one-armed `if`
whose test fails, `vector-set!`, `display`, `for-each` and the like - return
the unspecific object, which prints as `#!unspecific` and can be read back
with that syntax. `set!` returns the variable's previous value, and a `do`
loop with no result expressions returns the value of its test.

On a terminal the REPL has line editing: arrow keys, Home/End, Delete, the
emacs keys (Ctrl-A/E/B/F/K/U/W/Y/T/D/L, Alt-B/F), and history on Up/Down,
kept in `~/.vesper_history` (set `VESPER_HISTORY` to another file, or to
nothing to keep no history). Enter on an entry whose parentheses, string or
`#| |#` comment is still open starts a continuation line (`... `), so a
multi-line definition is edited and recalled as one entry. Ctrl-C abandons
the entry, Ctrl-D on an empty one ends the session. The editor only runs when
both stdin and stdout are terminals; otherwise input is read exactly as typed.

With input piped rather than typed, the exit status is 1 if any top-level form
signalled an error, as when running a script.

### Running Scripts

```bash
./vesper script.scm
```

Vesper normally loads its embedded standard library. For development, an
external standard library can be selected explicitly:

```bash
./vesper --stdlib ./stdlib.scm script.scm
```

### Interpreter Mode

By default, Vesper uses its bytecode compiler. For the tree-walking CPS
interpreter (useful for debugging), use:

```bash
./vesper --interpreter script.scm
```

### Errors and Debugging

An error that no handler takes is reported as `Unhandled exception: ...`,
followed by a backtrace, innermost call first, with each procedure named by
its definition and source line; repeated frames of one procedure are folded
into one line:

```
Unhandled exception: The object (), passed as the first argument to car, is not the correct type.
  in (fact n) at fact.scm:1
  ... 3 more frames in (fact n)
  in <top-level> at fact.scm:2
```

Proper tail calls leave no frame behind, and the interpreter reconstructs
its frames from the continuation, so its backtraces can be shorter. An error
that a `guard` or `with-exception-handler` catches prints nothing. Reading a
`letrec`, `letrec*`, named-`let` or internal-definition variable before its
initializer has run is the error `Unassigned variable: NAME`, as in MIT
Scheme.

Procedures print as MIT's do: `#[compound-procedure 12 fact]`,
`#[compound-procedure 13]` for an anonymous one, `#[compiled-procedure 17
("car") car]` for a built-in, `#[continuation 14]`. MIT's debugging aids are
available: `pp` pretty-prints data, `(trace fact)` and
`untrace` (also `trace-entry`, `trace-exit`) report each call and return,
`procedure-arity` returns `(min . max)` with `#f` for no maximum, and
`runtime`, `real-time` and `with-timings` time a computation.

## Language Features

### Special Forms

```scheme
define    lambda    if        cond      case
let       let*      letrec    begin     and
or        quote     quasiquote set!     do
delay     define-syntax        syntax-rules
```

### Numeric Types

```scheme
; Integers (arbitrary precision)
(factorial 100)

; Rationals (exact)
(/ 1 3)           ; => 1/3
(+ 1/2 1/3)       ; => 5/6

; Floating point (inexact)
(sqrt 2)          ; => 1.4142135623730951
(sin 3.14159)     ; => 2.65358979335273e-06

; Complex numbers
(sqrt -1)         ; => +i
(+ 1+2i 3+4i)     ; => 4+6i
```

### Data Structures

```scheme
; Lists
(list 1 2 3)      ; => (1 2 3)
(cons 'a '(b c))  ; => (a b c)

; Vectors
#(1 2 3)          ; => #(1 2 3)
(vector-ref #(a b c) 1)  ; => b

; Strings
"hello world"
(string-append "foo" "bar")  ; => "foobar"
(string-length "😉test")     ; => 5
(string-normalize-nfc "é")  ; => "é"
(string-foldcase "Straße")   ; => "strasse"

; Characters
#\a #\space #\newline
```

String length, indexing, slicing, and mapping operate on Unicode scalar values
encoded as UTF-8. Normalization (`string-normalize-nfc`, `string-normalize-nfd`,
`string-normalize-nfkc`, `string-normalize-nfkd`) and case folding are
table-driven from Unicode 15.1. Ordering predicates such as `string<?` compare
encoded/codepoint order; they are not locale-sensitive collation. `string-slice`
shares storage with its source, while `substring` makes a copy. When padding
clips a string, the result is also a slice. The `string-padder` width is measured
in Unicode 15.1 extended grapheme clusters, which may contain multiple scalar
values.

Both `string-match-forward` and `string-match-backward` count matching scalar
values. For example, `(string-match-forward "雪λ😀" "雪λ😁")` returns `2`.
Search procedures return character indices. `(string-search-all "λλ" "雪λλλ")`
returns `(1 2)` because overlapping matches count.

### Weak hash tables

Each constructor accepts an optional initial size. The collector removes an
entry when its weak side becomes unreachable.

| Key comparison | Weak key | Ephemeral key | Weak datum |
| --- | --- | --- | --- |
| `eq?` | `make-key-weak-eq-hash-table` | `make-key-ephemeral-eq-hash-table` | `make-datum-weak-eq-hash-table` |
| `eqv?` | `make-key-weak-eqv-hash-table` | `make-key-ephemeral-eqv-hash-table` | `make-datum-weak-eqv-hash-table` |

A weak-key table holds its values strongly, so a value can keep its own key
alive. An ephemeral-key table traces a value only after its key becomes
reachable. Use it when cached values may refer back to their keys. A weak-datum
table holds keys strongly and lets unreferenced values disappear.

Liveness follows the stored object. An equal but separately allocated object
doesn't keep it alive. Immediate fixnums and permanent constants survive every
collection. Minor collections consider only nursery objects for removal.
`(gc-flip)` requests a full collection. Both `hash-table-copy` and
`hash-table-empty-copy` preserve the table's weakness.

### Higher-Order Functions

```scheme
(map (lambda (x) (* x x)) '(1 2 3 4 5))
; => (1 4 9 16 25)

(filter odd? '(1 2 3 4 5))
; => (1 3 5)

(fold + 0 '(1 2 3 4 5))
; => 15
```

### Macros

Full hygienic macro support with `syntax-rules`:

```scheme
(define-syntax when
  (syntax-rules ()
    ((when test body ...)
     (if test (begin body ...)))))

(define-syntax unless
  (syntax-rules ()
    ((unless test body ...)
     (if (not test) (begin body ...)))))
```

The macro system implements mark-based hygiene to handle complex cases like
nested macros with shadowing:

```scheme
;; Nested macro hygiene - x in bar's template refers to outer x, not inner
(let ((x 1))
  (let-syntax
      ((foo (syntax-rules ()
              ((_ y) (let-syntax
                           ((bar (syntax-rules ()
                                 ((_) (let ((x 2)) y)))))
                       (bar))))))
    (foo x)))  ; => 1 (correctly returns outer x)

;; Referential transparency - + refers to definition-time binding
(let-syntax ((foo (syntax-rules ()
                    ((_ expr) (+ expr 1)))))
  (let ((+ *))
    (foo 3)))  ; => 4 (uses + from definition, not shadowed *)
```

### Records (SRFI-9)

```scheme
(define-record-type point
  (make-point x y)
  point?
  (x point-x point-set-x!)
  (y point-y))

(define p (make-point 3 4))
(point-x p)        ; => 3
(point-set-x! p 5)
(point-x p)        ; => 5
p                  ; => #[point 12]
(vector? p)        ; => #f
point              ; => #[record-type 13 point]
```

Records are a type of their own, as R7RS requires: no vector operation
accepts one, and `equal?` compares them by identity. As in MIT Scheme, the
type name is bound to the record type, instances print as `#[point 12]` (the
number is the object's hash, assigned when it is first printed), and MIT's
procedural interface is available: `record?`, `record-type-descriptor`,
`record-type-name`, `record-type-field-names`, `make-record-type`,
`record-constructor`, `record-predicate`, `record-accessor` and
`record-modifier`. The runtime's other opaque objects - error objects
(conditions), promises, character sets and bytevector ports - are records
too, printed like MIT's: `#[condition 7 simple-error]`,
`#[promise 8 (evaluated) 5]`, `#[char-set 9]`, `#[binary-input-port 10]`.
The printer follows MIT for a few other objects too. A pair whose cdr is a
promise prints as a stream: `{0 1 2 ...}` up to the first unforced promise,
`{1 2}` once forced to the end, `{1 . 5}` when the last forced value is not
another stream pair (a cyclic stream, which MIT never finishes printing,
gets datum labels: `#0={1 2 . #0#}`). Uninterned symbols print as
`#[uninterned-symbol 14 g7]`, and multiple values held as an object as
`#[multi-values 15]`.

### MIT lambda lists and restarts

`lambda`, `named-lambda` and procedure `define` accept MIT's `#!optional` and
`#!rest` markers. An optional parameter that was not supplied is bound to the
default object, which `default-object?` recognizes. As in MIT, the default
object is not a symbol: it reads, writes and evaluates as `#!default`, so a
caller can pass `#!default` to request an argument's default. `#!optional` and
`#!rest` are likewise distinct objects that write without bars:

```scheme
(define (greet name #!optional greeting)
  (string-append (if (default-object? greeting) "Hello" greeting) ", " name))
(greet "Ada")        ; => "Hello, Ada"
(greet "Ada" "Hi")   ; => "Hi, Ada"
```

Both engines lower these forms to ordinary rest-argument lambdas when creating
or compiling a procedure; passing too many arguments is an error. Reading the
form as data leaves it unchanged. Procedure backtraces show the lowered
parameter list.

MIT's restart protocol is available: `with-simple-restart`, `with-restart`,
`find-restart`, `invoke-restart`, `bound-restarts`, `use-value`, `continue`,
`retry` and `store-value`, plus `access-condition` for `message` and
`irritants`.

A handler that returns from a non-continuable `raise` or `error` passes the
original object on to the next outer handler, as MIT does. As in MIT, only a
parameter from `make-settable-parameter` (or a port parameter such as
`current-output-port`) accepts a new value when called with one argument;
`parameter?` and the procedural `parameterize*` are available. Compiler
declarations such as `(declare (usual-integrations))` are accepted and
ignored. MIT's 1D and 2D association tables (`make-1d-table`, `2d-put!`, ...),
`association-procedure`, `promise-forced?`, `promise-value`,
`make-unforced-promise` and `within-continuation` are provided too.

The VM passes a continuation directly to the receiver of `call/cc`. It saves
the dynamic-wind stack and calls a shared Scheme procedure when a transfer
crosses wind frames or runs a `within-continuation` thunk. The interpreter
wraps continuations in Scheme procedures. Use `continuation?` to recognize
both representations. In the VM, `compound-procedure?` returns false for
both `call/cc` and its continuations.

### Top-level environments

As in MIT Scheme, there are two top-level environments. The standard library
is loaded into `system-global-environment`. User code - the REPL, a script
file, files loaded from their top level, and `eval` in
`(interaction-environment)` - runs in `user-initial-environment`, a child of
it that starts empty:

```scheme
(eq? user-initial-environment (interaction-environment)) ; => #t
(eq? user-initial-environment system-global-environment) ; => #f
```

A user definition binds in the user environment, so redefining a name the
library uses shadows it for user code only. The library's procedures keep
their own helpers:

```scheme
(define (filter seq pred) 'mine)       ; argument order of another Scheme
(delete 3 '(1 3 4))                    ; => (1 4), still the stdlib's filter
(define *current-exception-handler* 0) ; errors are still reported
```

A user definition is not visible from `system-global-environment`, while one
made there with `(eval '(define x 1) system-global-environment)` is visible
to user code until the user defines `x` too. `set!` of a library name the
user has not defined assigns the library's binding, which user code and
`(eval ... system-global-environment)` then see. Library procedures see it
too, except for the built-in primitives the library neither defines nor
assigns (`car`, `cdr`, `cons`, `null?`, `not`, `+`, `vector-ref`, `length`,
`assq` and some 330 more): as MIT compiles its runtime with its primitives
integrated, vesper's library refers to them as they were when it loaded, so
`map`, `for-each`, `filter` and the rest keep working:

```scheme
(set! car (lambda (x) 'z))
(for-each display '(1 2))              ; prints 12
(car '(1))                             ; => z
```

The library procedures that call a name the library itself defines, such as
`display` or `call-with-current-continuation`, follow a `set!` of it. The
same holds where the library expands one of its own macros: `dynamic-wind`'s
`unless` keeps the primitive `not`, `record-constructor`'s `case` the
primitive `memv`. A library macro used in user code is user code, though,
and its expansion calls what the user's names hold: after a user `set!` of
`memv`, `not` or `cons`, `case`, `assert` and `cons-stream` call the user's
procedure. MIT's expansions differ in which procedures they call (its
`case` tests with `eq?` and `eqv?`, which a user `set!` of those reaches,
rather than `memv`), so a `set!` of one of them is seen by different forms.
In both systems a `guard` escape bypasses a user replacement of `apply`.
Explicit calls to `apply` in the body or clauses still see it. After a
top-level `define` of `else` or
`=>`, `cond`, `case` and `guard` still take them as keywords, as in MIT,
while a local binding still shadows them; likewise a library macro's literal
that the library does not bind, such as `cut`'s `<>` or `define-library`'s
`export`. A macro the user defines refers to the user environment's
variables: one that expands into `filter` follows a later user definition of
`filter`, as in MIT. A renamed or prefixed import from a built-in library
names the library's binding, whatever the user has defined under that name.
One deliberate difference: the expansion of a library macro such as `delay`
or `parameterize` refers to the library's bindings, where MIT's would use a
user redefinition of the names it expands into.
`scheme-report-environment`, `null-environment` and `environment` start from
a copy of the library environment made before any user code ran.

### MIT-style structures and libraries

`define-structure` builds on the record implementation. It supports positional
constructors, `#!optional` and `#!rest` constructor parameters, keyword
constructors, read-only fields, and the `predicate`, `copier`, `conc-name`, and
`type-descriptor` options. For example:

```scheme
(define-structure (point (keyword-constructor make-point))
  (x 0) (y 0 read-only #t))
(point-x (make-point 'y 2 'x 1)) ; => 1
```

Slot defaults are evaluated when needed in the structure definition's lexical
environment. Unsupported structure options, including alternative list or
vector representations and custom printers, raise an error.

`define-library` evaluates each library in a fresh copy of the standard
environment. User definitions are invisible there. The full standard
bindings remain available even with no imports or a restricted built-in
import. Only an explicit `import` makes the library's exports visible to
the caller. Private definitions and imports stay local to the library.
Use separate top-level forms for `define-library` and its first `import`.
The VM expands imports before running any definitions in the same `begin`.

```scheme
(define-library (example counter)
  (export next)
  (begin
    (define count 0)
    (define (next) (set! count (+ count 1)) count)))
(import (prefix (example counter) counter:))
(counter:next) ; => 1
```

User library imports support `only`, `except`, `prefix`, and `rename`.
Imports and re-exports share the original binding. Exported macros
retain access to private helpers.

Vesper permits `set!` on imported bindings as an extension to R7RS
programs. Replacing a syntax transformer affects future expansions.
The VM can expand later forms in a file before the assignment runs.
Use `eval` with `(interaction-environment)` to expand a macro after
the assignment has run.

For `eval`, the `environment` procedure applies import modifiers to core
syntax as well as procedures. For example, the following environment
provides a conditional named `choose` and excludes the original name `if`.

```scheme
(eval '(choose #t 42 (missing))
      (environment '(rename (only (scheme base) if) (if choose)))) ; => 42
```

The evaluator supports a single default ellipsis name for `syntax-rules`.
Renaming `_` is unsupported. Direct `import` also supports prefixed and renamed
built-in procedures, derived macros, and several operator-position core forms.
Direct imports cannot rename `syntax-rules`, `...`, or `_`. Aliased derived
macros and supported core forms preserve binding identity in `syntax-rules`
literals.

### Partial Application (SRFI-26)

```scheme
;; cut - slots filled at call time
(define add1 (cut + <> 1))
(add1 5)  ; => 6

(define list-1-x-3 (cut list 1 <> 3))
(list-1-x-3 2)  ; => (1 2 3)

;; Each <> contributes a required argument. A final <...> accepts the rest.
(define prepend (cut list 'head <> <...>))
(procedure-arity prepend)  ; => (1 . #f)
(prepend 1 2 3)           ; => (head 1 2 3)

;; cute - non-slot expressions evaluated at definition time
(define counter 0)
(define cute-fn (cute cons (begin (set! counter (+ counter 1)) counter) <>))
counter     ; => 1 (evaluated once at definition)
(cute-fn 'a)  ; => (1 . a)
(cute-fn 'b)  ; => (1 . b) (still 1, not re-evaluated)
```

### Ports and I/O

```scheme
; File I/O
(call-with-input-file "data.txt"
  (lambda (port)
    (read port)))

; String ports
(call-with-output-string
  (lambda (port)
    (display "hello" port)
    (newline port)))
; => "hello\n"
```

### Continuations

```scheme
(call-with-current-continuation
  (lambda (k)
    (+ 1 (k 42))))
; => 42
```

## Architecture

### File Structure

| File | Description |
|------|-------------|
| `main.c` | Entry point, REPL, file loading |
| `lineedit.c/h` | Line editor for the interactive REPL (raw-mode termios, history) |
| `compile.c`, `compile_internal.h` | Bytecode compiler with constant folding |
| `optimize.c` | Peephole optimizer and bytecode disassembler |
| `code_object.c` | Code objects and their garbage collection |
| `vm.c`, `vm_internal.h` | Stack-based virtual machine |
| `vm_translate.c` | Translation of hot bytecode for the fast loop |
| `vm_fast.c` | The virtual machine's fast loop, which runs translated code |
| `bytecode.h` | Opcode definitions and VM structures |
| `types.h` | Core type definitions, cell structure |
| `context.c/h` | Memory management, GC, cell allocation |
| `reader.c/h` | S-expression parser, tokenizer |
| `writer.c/h` | S-expression printer with cycle detection |
| `eval.c/h`, `eval_forms.c`, `eval_cont.c` | CPS interpreter (`--interpreter`) |
| `env.c/h` | Environment frames, variable binding |
| `primitives.c/h`, `prim_*.c` | Built-in procedures (over 250 primitives) |
| `primitive_table.c/h` | One entry per primitive: bound name, arity (checked before dispatch), flags |
| `macros.c/h`, `compiled_pattern.c/h` | Hygienic macro expander, compiled `syntax-rules` patterns |
| `utf8.c/h` | UTF-8 decoding, encoding and string indexing |
| `bignum.c/h` | Arbitrary precision integer arithmetic |
| `feature_table.c/h` | `cond-expand` / `(features)` identifiers |
| `stdlib.scm` | Standard library (Scheme code), embedded via the generated `stdlib_data.h` |
| `unicode_*.h` | Unicode tables and test fixtures generated by `tools/gen_unicode_*.py` |
| `tools/` | MIT differential runner, differential fuzzer, GC-safety lint, line-editor pty test, sanitizer smoke tests, Unicode table generators |

### Memory Model

The interpreter uses a generational copying garbage collector:

- **Nursery**: New cells are allocated in a 256K-cell nursery; a minor collection
  copies its survivors into the old generation, with a card table recording
  old-to-young pointers
- **Old Generation**: Two semispaces, collected by Cheney copying on a major
  collection
- **Cells**: 12-byte packed structs: a type tag plus a car/cdr pair, a 64-bit
  value, or a pointer to external data (strings, vectors, bignums, ports)
- **Reserved Space**: Cells 0-272 (reader tokens, nil, booleans, permanent atoms,
  the integer cache 0-255, the end-of-file object)

### Bytecode VM

The default execution mode compiles Scheme to bytecode:

```
┌──────────┐    ┌──────────┐    ┌──────────┐
│  Parse   │───>│ Compile  │───>│ Execute  │
│ (reader) │    │(bytecode)│    │   (VM)   │
└──────────┘    └──────────┘    └──────────┘
```

Key optimizations:
- Peephole optimization (fused compare-and-jump, etc.)
- Specialized opcodes for common operations (car, cdr, +, -, etc.), guarded
  so that redefining the primitive's name still takes effect
- Constant folding for pure operations
- Procedures of the standard library compiled when first called, which makes
  starting up more than twice as fast
- Inline caches for variable lookup, and side indexes for large frames
- Parameters kept on the VM stack when no closure can capture them
- A translated procedure that creates no environment frames can reuse a
  closure at the same lambda expression in the same environment. The cache
  expires on collection and keeps no objects alive. Consequently `eq?` may
  return true for repeated evaluations of such a lambda, and the procedures
  then print with the same number. Code needing a fresh identity should use
  a fresh object such as a pair.
- A single local lambda binding used only in a direct call can become
  an immediate lambda application. The operands must be atomic expressions
  independent of the binding. This keeps free variables in their original scope.
- A fixed-arity helper such as `(lambda (f x y) (f x y))` can disappear
  when it is immediately applied to a literal lambda and its operands.
  The compiler checks that the helper forwards each argument once, in order.
  Immediately called curried lambdas can bind both arguments at once,
  preserving the VM's evaluation order.
- Named `let`, `do` and `letrec` loops compiled in place, as jumps within the
  procedure around them, when the loop's name is only called in tail position
- Code that runs more than once is translated for a threaded inner loop: the
  translation proves stack depths, takes operands from where they are, and
  leaves out the guards of primitives nobody has redefined. The loop handles
  the common case of the common instructions; everything else falls back to
  one general switch over the bytecode
- The threaded loop uses computed jumps on GCC and Clang. Local slots act as
  registers for common operations. For example, a loop update can read two
  slots and write their sum directly to a third. Calls through a local slot
  read the procedure after evaluating the arguments. A discarded
  `vector-set!` can read a vector, index and value from slots without
  pushing them or the result. A `car` or `cdr` of a fresh `cons` can
  select the corresponding operand directly after evaluating both.
- A single-parameter `call/cc` receiver can use its own frame as an escape
  mark when its only local is the continuation and every read calls it
  directly. A nested continuation saves that mark along with the stack.
  A wind change materializes the target before running wind thunks.
  Escaping continuations and active `letrec` initializers use full snapshots.
  When only a return remains after `call/cc`, the VM can discard that
  frame before saving the continuation or entering the receiver.
- During collection, suspended callers can release slots with no remaining
  reads. The collector checks up to 96 words of remaining bytecode, including
  both sides of branches. It keeps the slots if a jump can return to earlier
  code, and skips active frames and procedures with implicit accumulators.
- Tail call optimization via dedicated TAILCALL opcode, and loops for
  recursion in tail position modulo `cons`/`append`

### Type System

Each cell carries an `enum lisp_type` tag (`types.h`). The main ones:

| Type | Description |
|------|-------------|
| `BT_ATOM` | Interned symbol |
| `BT_NUM` | Exact integer (64-bit) |
| `BT_BIGNUM` | Arbitrary precision integer |
| `BT_RATIONAL` | Exact rational (num/denom) |
| `BT_INEXACT` | IEEE 754 double |
| `BT_COMPLEX` | Complex number (real/imag) |
| `BT_CHAR` | Unicode character |
| `BT_STRING` | String (UTF-8) |
| `BT_CONS` | Pair (car/cdr) |
| `BT_VECTOR` | Fixed-size array |
| `BT_BYTEVEC` | Bytevector |
| `BT_HASHTABLE` | Hash table |
| `BT_INPORT`, `BT_OUTPORT`, `BT_STRINPORT`, `BT_STROUTPORT` | Ports |
| `BT_FUNCTION` | Interpreter closure |
| `BT_BUILTIN` | Built-in procedure |
| `BT_SYNTAX` | syntax-rules transformer |
| `BT_CONT` | Interpreter continuation |
| `BT_VMCLOSURE` | VM closure: a `BT_CLOSURE` code cell and an environment |
| `BT_VMCONT` | VM continuation |

A VM value occupies 32 bits. The high bit marks an immediate signed 31-bit
fixnum. Operations that require a cell box the integer, reusing permanent
cells for 0 through 255. Larger exact integers use integer or bignum cells.

A flonum lives in a cell. The threaded loop can keep a single-use product
or difference in a C double through the following addition, allocating only
the final result. In a sum of two products both can stay unboxed. Each
product rounds before the addition. These instructions
require a straight-line sequence with stable primitive bindings. If an operand
needs general numeric handling, the VM can resume at the original bytecode.

A local addition that stores its result in a slot specializes when both
operands are flonums. A type mismatch switches the site to generic addition
until it sees two flonums again. A counted loop that only increments a fixnum
index and adds a fixed flonum step can keep its total unboxed across
iterations. It runs each addition in order and boxes the result on exit.
After a generic iteration the loop checks its guards again, so an exact
starting value can become an unboxed total after the first addition.

## Testing

### Scheme Test Suite

```bash
make test
```

Runs `test.scm` which exercises all language features including arithmetic,
list operations, macros, continuations, and the standard library;
`make test-interpreter` runs it on the CPS interpreter. `make test-file` checks
top-level batching by passing the file directly to both engines.
`r5rs_tests.scm`,
`property_tests.scm`, `stress_tests.scm` and `gc_stress_tests.scm` have
targets of their own (see Building), and `make test-all` runs them all.

### C Unit Tests

```bash
make test-c
```

Runs eight test suites:
- `test_bignum` - Arbitrary precision arithmetic
- `test_reader` - S-expression parsing and printing
- `test_context` - Memory management, GC, environments and VM edge cases
- `test_macros` - Macro expansion
- `test_eval` - Both evaluators, the compiler and the VM
- `test_pattern` - Compiled `syntax-rules` patterns
- `test_unicode_norm` - Normalization against Unicode's NormalizationTest.txt
- `test_unicode_case` - Case mapping and character properties

### Benchmarks

```bash
make bench
bench/run.py -n 5 --median --spread --timeout 60 fib sort
python3 -m unittest bench.test_run              # test the runner without building Vesper
bench/run.py --against ../old/vesper fib sort  # compare two builds
bench/run.py --stats --median vectors products forward liveness
bench/run.py --mit                             # and with MIT's interpreter
bench/run.py --against ../old/vesper hash-pop unicode-scan vector-sort
bench/run.py --against ../old/vesper duplicates list-sets unicode-index
bench/run.py --against ../old/vesper char-set record-layout string-edits string-views
bench/run.py --against ../old/vesper --mit --median string-match string-ranges
```

`bench/run.py --stats sort gc` also reports nursery cells allocated,
cells promoted by minor collections, young external resource registrations
(counts, not bytes), and minor and major collection counts. Each column
uses the lower median across trials and includes process startup.
With `--against`, counters are shown as current/before and older builds
without counters show `n/a`.

`bench/` holds small programs that each stress one part of the system.
By default the runner reports the minimum CPU time in milliseconds over
three trials. Use `-n` with a positive integer to change the count.
`--median` uses the median instead for each build, including totals and
speedups. `--spread` adds the minimum and maximum in brackets. Startup is
shown separately and excluded from totals and the geometric mean.

Every Vesper trial must print exactly the same stdout as the first trial
of that benchmark. `--against` alternates the two binaries and checks both
against that same output. `--mit` runs MIT Scheme once per benchmark and
compares whitespace-separated words. Without a reference, these checks
can detect inconsistent results but cannot establish correctness.

Each invocation has a wall-clock limit of 120 seconds. Set `--timeout`
to a positive number of seconds for longer or shorter runs. A timeout,
process error or output mismatch stops the run with a nonzero exit status
and identifies the benchmark, build and trial.

## Configuration

Key constants in `types.h`:

```c
#define SEMISPACE_SIZE (16384 * 1024) // 16M cells per semispace
#define NURSERY_SIZE (256 * 1024)     // Cells in the nursery
#define HEAP_RESERVED 273             // Reserved cells (0-272)
#define INITIAL_STRING_CAP 32         // Initial string buffer size
```

## License

MIT

## References

- R5RS: [Revised^5 Report on Scheme](https://schemers.org/Documents/Standards/R5RS/)
- SICP: [Structure and Interpretation of Computer Programs](https://mitpress.mit.edu/sites/default/files/sicp/index.html)
- Cheney GC: ["A Nonrecursive List Compacting Algorithm"](https://dl.acm.org/doi/10.1145/362790.362798)
