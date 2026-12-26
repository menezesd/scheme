CC = gcc
CFLAGS ?= -Wall -Wextra -Wshadow -Wstrict-prototypes -Wmissing-prototypes \
          -Wold-style-definition -Wformat=2 -Wundef -Wdouble-promotion \
          -std=c11 -O2
LDFLAGS = -lm
UNICODE_VERSION = 15.1.0

# Source files
SRCS = main.c lineedit.c context.c reader.c writer.c env.c primitive_table.c feature_table.c utf8.c primitives.c macros.c eval.c bignum.c \
       prim_numeric.c prim_compare.c prim_list.c prim_string.c prim_type.c \
       prim_char.c prim_vector.c prim_record.c prim_math.c prim_io.c prim_port.c prim_numtower.c \
       eval_forms.c eval_cont.c compile.c code_object.c optimize.c vm.c vm_translate.c vm_fast.c compiled_pattern.c
OBJS = $(SRCS:.c=.o)
DEBUG_OBJS = $(SRCS:.c=.debug.o)
SAN_OBJS = $(SRCS:.c=.san.o)
HEADERS = types.h context.h reader.h writer.h env.h primitive_table.h feature_table.h utf8.h primitives.h macros.h eval.h bignum.h \
          prim_internal.h eval_internal.h bytecode.h vm_internal.h compile_internal.h compiled_pattern.h \
          lineedit.h
GENERATED = stdlib_data.h

# Target executable
TARGET = vesper
DEBUG_TARGET = vesper-debug
DEBUG_CFLAGS = -Wall -Wextra -Wshadow -Wstrict-prototypes -std=c11 -g -O0 \
               -DDEBUG -DDEBUG_GC -fno-omit-frame-pointer
DEBUG_LDFLAGS = $(LDFLAGS)
SAN_TARGET = vesper-asan
SAN_CFLAGS = $(DEBUG_CFLAGS) -fsanitize=address,undefined
SAN_LDFLAGS = $(LDFLAGS) -fsanitize=address,undefined
UBSAN_TARGET = vesper-ubsan
UBSAN_OBJS = $(SRCS:.c=.ubsan.o)
UBSAN_CFLAGS = $(DEBUG_CFLAGS) -fsanitize=undefined
UBSAN_LDFLAGS = $(LDFLAGS) -fsanitize=undefined

.PHONY: all clean distclean debug sanitize ubsan test test-interpreter test-c test-prop test-numeric-oracle test-port-readiness test-r5rs test-stress test-sanitize test-ubsan test-unicode-grapheme test-repl-exit test-backtrace test-diff test-gcstress test-atom-growth test-all unicode-tables \
        lint test-fuzz test-lineedit test-translate test-stdlib test-bench bench

all: $(TARGET)

# Generate stdlib_data.h from stdlib.scm. Starting up reads it, so lines that
# are only a comment are left empty: a line of a string must not begin with ;.
stdlib_data.h: stdlib.scm
	@echo "Generating stdlib_data.h from stdlib.scm"
	@{ \
		echo "// Auto-generated from stdlib.scm - do not edit"; \
		echo "static const char stdlib_scm[] ="; \
		sed 's/^ *;.*//; s/\\/\\\\/g; s/"/\\"/g; s/^/    "/; s/$$/\\n"/' stdlib.scm; \
		echo ";"; \
		echo "static const size_t stdlib_scm_len = sizeof(stdlib_scm) - 1;"; \
	} > $@

unicode-tables:
	@mkdir -p .unicode
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/UnicodeData.txt -o .unicode/UnicodeData.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/auxiliary/GraphemeBreakProperty.txt -o .unicode/GraphemeBreakProperty.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/auxiliary/GraphemeBreakTest.txt -o .unicode/GraphemeBreakTest.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/emoji/emoji-data.txt -o .unicode/emoji-data.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/CompositionExclusions.txt -o .unicode/CompositionExclusions.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/DerivedNormalizationProps.txt -o .unicode/DerivedNormalizationProps.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/DerivedCoreProperties.txt -o .unicode/DerivedCoreProperties.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/PropList.txt -o .unicode/PropList.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/CaseFolding.txt -o .unicode/CaseFolding.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/SpecialCasing.txt -o .unicode/SpecialCasing.txt
	curl -L https://www.unicode.org/Public/$(UNICODE_VERSION)/ucd/NormalizationTest.txt -o .unicode/NormalizationTest.txt
	python3 tools/gen_unicode_norm.py .unicode/UnicodeData.txt .unicode/CompositionExclusions.txt .unicode/DerivedNormalizationProps.txt unicode_norm_tables.h
	python3 tools/gen_unicode_char.py .unicode/UnicodeData.txt .unicode/DerivedCoreProperties.txt .unicode/PropList.txt .unicode/CaseFolding.txt .unicode/SpecialCasing.txt unicode_char_tables.h
	python3 tools/gen_unicode_grapheme.py .unicode/GraphemeBreakProperty.txt .unicode/emoji-data.txt .unicode/DerivedCoreProperties.txt unicode_grapheme_tables.h
	python3 tools/gen_unicode_grapheme_fixture.py .unicode/GraphemeBreakTest.txt unicode_grapheme_test_data.scm
	python3 tools/gen_unicode_norm_fixture.py .unicode/NormalizationTest.txt 1000 unicode_norm_test_data.h
	python3 tools/gen_unicode_case_fixture.py .unicode/UnicodeData.txt .unicode/DerivedCoreProperties.txt .unicode/PropList.txt .unicode/CaseFolding.txt .unicode/SpecialCasing.txt unicode_case_test_data.h

$(TARGET): $(OBJS)
	$(CC) $(CFLAGS) -o $@ $(OBJS) $(LDFLAGS)

# Object file dependencies
$(OBJS): $(HEADERS)
main.o: main.c $(HEADERS) stdlib_data.h
lineedit.o: lineedit.c lineedit.h
context.o: context.c context.h feature_table.h types.h
reader.o: reader.c reader.h context.h types.h
writer.o: writer.c writer.h context.h types.h
env.o: env.c env.h primitive_table.h context.h types.h
primitive_table.o: primitive_table.c primitive_table.h types.h
feature_table.o: feature_table.c feature_table.h
utf8.o: utf8.c utf8.h context.h types.h
primitives.o: primitives.c primitives.h feature_table.h utf8.h prim_internal.h context.h reader.h writer.h types.h
prim_numeric.o: prim_numeric.c prim_internal.h context.h types.h
prim_compare.o: prim_compare.c prim_internal.h context.h types.h unicode_char_tables.h
prim_list.o: prim_list.c prim_internal.h context.h types.h
prim_string.o: prim_string.c prim_internal.h utf8.h context.h types.h unicode_norm_tables.h unicode_char_tables.h
prim_type.o: prim_type.c prim_internal.h context.h types.h
prim_char.o: prim_char.c prim_internal.h context.h types.h unicode_char_tables.h unicode_norm_tables.h unicode_grapheme_tables.h
prim_vector.o: prim_vector.c prim_internal.h context.h types.h
prim_record.o: prim_record.c prim_internal.h context.h types.h
prim_math.o: prim_math.c prim_internal.h context.h types.h
prim_io.o: prim_io.c prim_internal.h context.h reader.h writer.h types.h
prim_port.o: prim_port.c prim_internal.h context.h types.h
prim_numtower.o: prim_numtower.c prim_internal.h context.h types.h
macros.o: macros.c macros.h context.h types.h
eval.o: eval.c eval.h eval_internal.h context.h env.h primitives.h macros.h reader.h types.h
eval_forms.o: eval_forms.c eval_internal.h context.h env.h macros.h types.h
eval_cont.o: eval_cont.c eval_internal.h context.h env.h types.h
bignum.o: bignum.c bignum.h
compile.o: compile.c bytecode.h compile_internal.h context.h env.h macros.h types.h
code_object.o: code_object.c bytecode.h compile_internal.h context.h types.h
optimize.o: optimize.c bytecode.h compile_internal.h context.h writer.h types.h
vm.o: vm.c bytecode.h compiled_pattern.h context.h env.h primitives.h macros.h \
      prim_internal.h utf8.h vm_internal.h writer.h types.h
vm_translate.o: vm_translate.c bytecode.h compile_internal.h context.h env.h \
      eval_internal.h macros.h prim_internal.h primitives.h vm_internal.h types.h
vm_fast.o: vm_fast.c bytecode.h context.h env.h eval_internal.h \
      prim_internal.h primitives.h utf8.h vm_internal.h types.h
compiled_pattern.o: compiled_pattern.c compiled_pattern.h context.h types.h

# The instrumented builds use separate objects and must also rebuild when
# generated Unicode tables change.
prim_compare.debug.o prim_compare.san.o prim_compare.ubsan.o: unicode_char_tables.h
prim_char.debug.o prim_char.san.o prim_char.ubsan.o: unicode_char_tables.h unicode_norm_tables.h unicode_grapheme_tables.h
prim_string.debug.o prim_string.san.o prim_string.ubsan.o: unicode_norm_tables.h unicode_char_tables.h

%.o: %.c
	$(CC) $(CFLAGS) -c $< -o $@

%.debug.o: %.c $(HEADERS) stdlib_data.h
	$(CC) $(DEBUG_CFLAGS) -c $< -o $@

$(DEBUG_TARGET): $(DEBUG_OBJS)
	$(CC) $(DEBUG_CFLAGS) -o $@ $(DEBUG_OBJS) $(DEBUG_LDFLAGS)

debug: $(DEBUG_TARGET)

%.san.o: %.c $(HEADERS) stdlib_data.h
	$(CC) $(SAN_CFLAGS) -c $< -o $@

$(SAN_TARGET): $(SAN_OBJS)
	$(CC) $(SAN_CFLAGS) -o $@ $(SAN_OBJS) $(SAN_LDFLAGS)

sanitize: $(SAN_TARGET)

%.ubsan.o: %.c $(HEADERS) stdlib_data.h
	$(CC) $(UBSAN_CFLAGS) -c $< -o $@

$(UBSAN_TARGET): $(UBSAN_OBJS)
	$(CC) $(UBSAN_CFLAGS) -o $@ $(UBSAN_OBJS) $(UBSAN_LDFLAGS)

ubsan: $(UBSAN_TARGET)

distclean: clean
	rm -f $(GENERATED)

# Run the interpreter
run: $(TARGET)
	./$(TARGET)

# Run Scheme tests
# Require a successful process exit and the suite's success marker.
test: $(TARGET)
	@tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-test.XXXXXX") || exit 1; \
	./$(TARGET) < test.scm >"$$tmp" 2>&1; rc=$$?; \
	grep -E '(^===|PASS|FAIL|^Tests:|passed|FAILED)' "$$tmp"; \
	grep -q '^All tests passed!' "$$tmp" || rc=1; \
	rm -f "$$tmp"; exit $$rc

# The same tests with all bytecode translated for the fast loop from its first
# run (vm_translate.c), and with none.
test-translate: $(TARGET)
	@for at in 1 0; do \
		out=$$(VESPER_TRANSLATE_AT=$$at ./$(TARGET) < test.scm 2>&1); \
		case "$$out" in \
		*"All tests passed!"*) echo "VESPER_TRANSLATE_AT=$$at ok" ;; \
		*) echo "$$out" | grep -E '(FAIL|^Tests:)'; exit 1 ;; \
		esac; \
	done

# The procedures of the standard library are compiled when first called, or
# all of them before a definition in its environment. None may have an error.
test-stdlib: $(TARGET)
	@out=$$(echo "(eval '(define x 'compiled) system-global-environment)" \
	             "(display (eval 'x system-global-environment))" | \
	        ./$(TARGET) /dev/stdin 2>&1); \
	if [ "$$out" = compiled ]; then echo "stdlib compiles ok"; \
	else echo "$$out"; exit 1; fi
	@# Assigning apply in the library excludes it from primitive integration.
	@set -e; tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-stdlib.XXXXXX"); \
	trap 'rm -f "$$tmp"' EXIT; \
	cat stdlib.scm > "$$tmp"; echo '(set! apply apply)' >> "$$tmp"; \
	for mode in '' --interpreter; do \
		out=$$(echo "(write (fluid-let ((apply (lambda args 'user)))" \
		            "(list (guard (e (#t e)) 'normal)" \
		            "(guard (e (#t e)) (raise 'caught)) (apply + '()))))" | \
		        ./$(TARGET) $$mode --stdlib "$$tmp" /dev/stdin) || { echo "$$out"; exit 1; }; \
		if [ "$$out" != '(normal caught user)' ]; then \
			echo "guard with unintegrated apply $$mode failed: $$out"; exit 1; \
		fi; \
	done

test-interpreter: $(TARGET)
	@tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-test.XXXXXX") || exit 1; \
	./$(TARGET) --interpreter < test.scm >"$$tmp" 2>&1; rc=$$?; \
	grep -E '(^===|PASS|FAIL|^Tests:|passed|FAILED)' "$$tmp"; \
	grep -q '^All tests passed!' "$$tmp" || rc=1; \
	rm -f "$$tmp"; exit $$rc

# C unit tests
TEST_SRCS = test_bignum.c test_reader.c test_context.c test_macros.c test_eval.c test_pattern.c test_unicode_norm.c test_unicode_case.c
TEST_BINS = $(TEST_SRCS:.c=)

# Object files needed for interpreter tests: all but the command line's
INTERP_OBJS = $(filter-out main.o lineedit.o,$(OBJS))

test-c: $(TEST_BINS)
	@for t in $(TEST_BINS); do ./$$t || exit 1; done

# test_framework.h defines the assertion macros every test binary uses, so a
# change to it has to relink them all.
test_bignum: test_bignum.c bignum.o test_framework.h
	$(CC) $(CFLAGS) -o $@ test_bignum.c bignum.o $(LDFLAGS)

test_bignum_ubsan: test_bignum.c bignum.ubsan.o test_framework.h
	$(CC) $(UBSAN_CFLAGS) -o $@ test_bignum.c bignum.ubsan.o $(UBSAN_LDFLAGS)

test_reader: test_reader.c $(INTERP_OBJS) test_framework.h
	$(CC) $(CFLAGS) -o $@ test_reader.c $(INTERP_OBJS) $(LDFLAGS)

test_context: test_context.c $(INTERP_OBJS) test_framework.h
	$(CC) $(CFLAGS) -o $@ test_context.c $(INTERP_OBJS) $(LDFLAGS)

test_macros: test_macros.c $(INTERP_OBJS) test_framework.h
	$(CC) $(CFLAGS) -o $@ test_macros.c $(INTERP_OBJS) $(LDFLAGS)

test_eval: test_eval.c $(INTERP_OBJS) test_framework.h
	$(CC) $(CFLAGS) -o $@ test_eval.c $(INTERP_OBJS) $(LDFLAGS)

test_pattern: test_pattern.c $(INTERP_OBJS) test_framework.h
	$(CC) $(CFLAGS) -o $@ test_pattern.c $(INTERP_OBJS) $(LDFLAGS)

test_unicode_norm: test_unicode_norm.c $(INTERP_OBJS) unicode_norm_test_data.h test_framework.h
	$(CC) $(CFLAGS) -o $@ test_unicode_norm.c $(INTERP_OBJS) $(LDFLAGS)

test_unicode_case: test_unicode_case.c $(INTERP_OBJS) unicode_case_test_data.h test_framework.h
	$(CC) $(CFLAGS) -o $@ test_unicode_case.c $(INTERP_OBJS) $(LDFLAGS)

# Run property tests in both execution engines.
test-prop: $(TARGET)
	@./$(TARGET) property_tests.scm
	@./$(TARGET) --interpreter property_tests.scm

# Unicode extended grapheme boundary conformance in both execution engines.
test-unicode-grapheme: $(TARGET)
	@./$(TARGET) unicode_grapheme_tests.scm
	@./$(TARGET) --interpreter unicode_grapheme_tests.scm

# Independent arbitrary-precision and IEEE-754 checks in both engines.
test-numeric-oracle: $(TARGET)
	@python3 tools/test_numeric_oracle.py

# Partial UTF-8 on a blocking pipe must not make no-hang reads block.
test-port-readiness: $(TARGET)
	@python3 tools/test_nonblocking_ports.py

# Run R5RS conformance tests (in both VM and interpreter modes)
test-r5rs: $(TARGET)
	@for mode in "" "--interpreter"; do \
		tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-test.XXXXXX") || exit 1; \
		./$(TARGET) $$mode r5rs_tests.scm >"$$tmp" 2>&1; rc=$$?; \
		grep -E '(^===|FAIL|error|^R5RS Tests:|passed)' "$$tmp"; \
		grep -q '^All R5RS tests passed!' "$$tmp" || rc=1; \
		rm -f "$$tmp"; \
		[ $$rc -eq 0 ] || exit 1; \
	done

# Run stress tests
test-stress: $(TARGET)
	@tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-test.XXXXXX") || exit 1; \
	./$(TARGET) stress_tests.scm >"$$tmp" 2>&1; rc=$$?; \
	grep -E '(^===|FAIL|error|^Stress Tests:|passed)' "$$tmp"; \
	grep -q '^All stress tests passed!' "$$tmp" || rc=1; \
	rm -f "$$tmp"; exit $$rc

# Run bounded sanitizer smoke tests
test-sanitize: sanitize
	@python3 tools/run_sanitize_smoke.py ./$(SAN_TARGET)

# Run bounded UBSan-only smoke tests. Useful on macOS toolchains where ASan
# can hang before main during sanitizer runtime initialization.
test-ubsan: ubsan test_bignum_ubsan
	@python3 tools/run_sanitize_smoke.py ./$(UBSAN_TARGET)
	@./test_bignum_ubsan

# Piped/non-interactive REPL input should report failure via the exit code
# when a top-level form errors, just like the file-argument path does.
test-repl-exit: $(TARGET)
	@for mode in "" "--interpreter"; do \
		echo '(car (quote ()))' | ./$(TARGET) $$mode >/dev/null 2>&1; \
		[ $$? -eq 1 ] || { echo "FAIL: piped error should exit 1 (mode=$$mode)"; exit 1; }; \
		echo '(+ 1 2)' | ./$(TARGET) $$mode >/dev/null 2>&1; \
		[ $$? -eq 0 ] || { echo "FAIL: piped success should exit 0 (mode=$$mode)"; exit 1; }; \
		expected=$$(printf '\n;Value: 1\n\n;Value: 5\n'); \
		for input in '1(+ 2 3)' '1; a comment\n(+ 2 3)' '(read)\n1(+ 2 3)' \
			'(let ((x (read))) (close-input-port (current-input-port)) x)\n1(+ 2 3)'; do \
			actual=$$(printf '%b\n' "$$input" | ./$(TARGET) $$mode) && \
			[ "$$actual" = "$$expected" ] || { echo "FAIL: REPL lost input (mode=$$mode, input=$$input)"; exit 1; }; \
		done; \
		report=$$(printf '%s\n' '(error "boom" 1 "two")' '(car 5)' "(raise '(oops \"a\"))" \
			"(error 'foo \"bar\")" | \
			./$(TARGET) $$mode 2>/dev/null | grep '^Unhandled exception:'); \
		expected_report=$$(printf '%s\n' 'Unhandled exception: boom 1 "two"' \
			'Unhandled exception: The object 5, passed as the first argument to car, is not the correct type.' \
			'Unhandled exception: The object (oops "a") was raised.' \
			'Unhandled exception:  foo "bar"'); \
		[ "$$report" = "$$expected_report" ] || { echo "FAIL: unhandled error report (mode=$$mode): $$report"; exit 1; }; \
		caught=$$(printf '%s\n' '(guard (e (#t 0)) (car 1))' \
			'(guard (e (#t 0)) (string-ref "a" 5))' '(guard (e (#t 0)) (undefined-var))' \
			'(guard (e (#t 0)) ((lambda (x) x)))' '(guard (e (#t 0)) (error "boom" 1))' \
			"(guard (e (#t 0)) (eval '(if) (interaction-environment)))" \
			'(guard (e (#t 0)) (load "/nonexistent/file.scm"))' | \
			./$(TARGET) $$mode 2>&1 >/dev/null | grep -v '^; CPS interpreter mode'); \
		[ -z "$$caught" ] || { echo "FAIL: caught errors wrote to stderr (mode=$$mode): $$caught"; exit 1; }; \
		uncaught=$$(printf '%s\n' '(car 1)' | ./$(TARGET) $$mode 2>&1 | grep -c 'is not the correct type'); \
		[ "$$uncaught" = 1 ] || { echo "FAIL: an unhandled error should be reported once (mode=$$mode)"; exit 1; }; \
		value=$$(printf '%s\n' '(car 1)' | ./$(TARGET) $$mode 2>&1 | grep -c ';Value'); \
		[ "$$value" = 0 ] || { echo "FAIL: REPL printed a value for an error (mode=$$mode)"; exit 1; }; \
		scm=$$(mktemp "$${TMPDIR:-/tmp}/vesper-order.XXXXXX") || exit 1; \
		printf '%s\n' '(display "a")' '(display "b" (current-error-port))' \
			'(write-string "c")' '(write-char #\d (current-error-port))' '(newline)' \
			"(define p (open-output-file \"$$scm.data\"))" "(write 'kept p)" '(exit 0)' > "$$scm"; \
		./$(TARGET) $$mode "$$scm" > "$$scm.out" 2>&1; \
		order=$$(grep -v '^; CPS interpreter mode' "$$scm.out"); kept=$$(cat "$$scm.data"); \
		rm -f "$$scm" "$$scm.out" "$$scm.data"; \
		[ "$$order" = "abcd" ] || { echo "FAIL: stdout and stderr out of order in one file (mode=$$mode): $$order"; exit 1; }; \
		[ "$$kept" = "kept" ] || { echo "FAIL: exit lost buffered file-port output (mode=$$mode): $$kept"; exit 1; }; \
		sh tools/test_output_flushing.sh ./$(TARGET) $$mode || exit 1; \
		wof=$$(mktemp); \
		redirected=$$(printf '%s\n' '(with-output-to-string (lambda () (car 1)))' '(display "after1")' \
			'(define sp (open-output-string))' \
			'(parameterize ((current-output-port sp)) (display "x") (car 2))' '(display "after2")' \
			"(with-output-to-file \"$$wof\" (lambda () (display \"in-file\") (car 3)))" \
			'(display "after3")' | \
			./$(TARGET) $$mode 2>/dev/null | grep -E '^(Unhandled exception|after)'); \
		expected_redirected=$$(printf '%s\n' 'Unhandled exception: The object 1, passed as the first argument to car, is not the correct type.' 'after1' \
			'Unhandled exception: The object 2, passed as the first argument to car, is not the correct type.' 'after2' \
			'Unhandled exception: The object 3, passed as the first argument to car, is not the correct type.' 'after3'); \
		in_file=$$(cat "$$wof"); rm -f "$$wof"; \
		[ "$$redirected" = "$$expected_redirected" ] && [ "$$in_file" = "in-file" ] || \
			{ echo "FAIL: error under a rebound output port (mode=$$mode): $$redirected / file: $$in_file"; exit 1; }; \
		for name in 'list?' car cdr 'error-object?' for-each display write write-char \
			newline fresh-line length 'pair?' 'null?' '>' '=' not 'eq?' 'string?' \
			'bytevector-output-port?' current-output-port string-append write-to-string; do \
			out=$$(printf '%s\n' "(set! $$name 5)" '(vector-ref (vector) 0)' '(+ 1 2)' | \
				./$(TARGET) $$mode 2>/dev/null | head -c 4000); \
			reports=$$(printf '%s\n' "$$out" | grep '^Unhandled exception:'); \
			[ "$$reports" = 'Unhandled exception: The object 0, passed as the second argument to vector-ref, is not in the correct range.' ] && \
				printf '%s\n' "$$out" | grep -q '^;Value: 3$$' || \
				{ echo "FAIL: error report after rebinding $$name (mode=$$mode): $$out"; exit 1; }; \
		done; \
		redefined=$$(printf '%s\n' '(define (= a b) (string=? a b))' '(car 1)' '(error "orig" 1)' '(+ 1 2)' | \
			./$(TARGET) $$mode 2>/dev/null | grep -E '^(Unhandled exception|;Value: 3)'); \
		expected_redefined=$$(printf '%s\n' \
			'Unhandled exception: The object 1, passed as the first argument to car, is not the correct type.' \
			'Unhandled exception: orig 1' ';Value: 3'); \
		[ "$$redefined" = "$$expected_redefined" ] || \
			{ echo "FAIL: error report after redefining = (mode=$$mode): $$redefined"; exit 1; }; \
		silent=$$(printf '%s\n' '(define console %console-port)' \
			'(define p (open-output-string))' '(close-port p)' '(set! %console-port p)' \
			'(define (f x) (+ 1 (car x)))' '(f 1)' '(set! %console-port console)' '(f 2)' | \
			./$(TARGET) $$mode 2>/dev/null | grep -E '^(Unhandled exception|  in )' | head -n 2); \
		expected_silent=$$(printf '%s\n' \
			'Unhandled exception: The object 2, passed as the first argument to car, is not the correct type.' \
			'  in (f x) at <stdin>:5'); \
		[ "$$silent" = "$$expected_silent" ] || \
			{ echo "FAIL: a report that failed printed something (mode=$$mode): $$silent"; exit 1; }; \
		original=$$(printf '%s\n' \
			"(define deep (let loop ((i 0) (x '())) (if (= i 1000000) x (loop (+ i 1) (list x)))))" \
			'(define (f x) (error "deep thing:" x) 1)' '(f deep)' | \
			./$(TARGET) $$mode 2>/dev/null | grep -E '^(Unhandled exception|  in )' | head -n 2); \
		expected_original=$$(printf '%s\n' 'Unhandled exception: deep thing:' '  in (f x) at <stdin>:2'); \
		[ "$$original" = "$$expected_original" ] || \
			{ echo "FAIL: the plain report should name the original error (mode=$$mode): $$original"; exit 1; }; \
		recovered=$$(printf '%s\n' '(define console %console-port)' \
			'(define p (open-output-string))' '(close-port p)' \
			'(set! %console-port p)' '(car 1)' '(set! %console-port console)' \
			'(car 5)' '(error "third")' | \
			./$(TARGET) $$mode 2>/dev/null | grep -c '^Unhandled exception:'); \
		[ "$$recovered" = 2 ] || \
			{ echo "FAIL: errors after a failed report went unreported (mode=$$mode)"; exit 1; }; \
		numbered=$$(printf '%s\n' '(define (f) (car 1 2))' '(define (g) (-))' \
			'(display (lambda () 1))' | ./$(TARGET) $$mode 2>/dev/null | \
			grep -c '^#\[compound-procedure 1\]'); \
		[ "$$numbered" = 1 ] || \
			{ echo "FAIL: compiling a wrong-count call used up a hash number (mode=$$mode)"; exit 1; }; \
	done
	@echo "PASS: REPL exit codes, input boundaries, error reports and output order"

# An unhandled error prints a backtrace after its report, in both engines:
# innermost first, a recursion collapsed into one run, top-level code by its
# form's line (the VM; the interpreter has no frame for it), errors caught by
# guard or with-exception-handler silent, and a deep stack cut off at
# BACKTRACE_MAX_LINES lines with a count of what was left out.
test-backtrace: $(TARGET)
	@for mode in "" "--interpreter"; do \
		out=$$(./$(TARGET) $$mode tools/backtrace_fixture.scm 2>/dev/null); \
		[ $$? -eq 1 ] || { echo "FAIL: unhandled error should exit 1 (mode=$$mode)"; exit 1; }; \
		expected=$$(printf '%s\n' 'caught' '11' \
			'Unhandled exception: The object 5, passed as the first argument to car, is not the correct type.' \
			'  in (bt-leaf x) at tools/backtrace_fixture.scm:4' \
			'  in (bt-middle x) at tools/backtrace_fixture.scm:5' \
			'  in (bt-recur n) at tools/backtrace_fixture.scm:7' \
			'  ... 49 more frames in (bt-recur n)'); \
		[ -n "$$mode" ] || expected=$$(printf '%s\n%s\n' "$$expected" \
			'  in <top-level> at tools/backtrace_fixture.scm:15'); \
		[ "$$out" = "$$expected" ] || { echo "FAIL: backtrace (mode=$$mode):"; echo "$$out"; exit 1; }; \
		for form in '(named-lambda (explicit-name x) (begin (error "boom") x))' \
		            '(named-lambda (explicit-name x #!optional y) (begin (error "boom") x))'; do \
			out=$$(printf '%s\n' "(define named-test $$form)" '(named-test 1)' | ./$(TARGET) $$mode 2>/dev/null); \
			printf '%s\n' "$$out" | grep -q '^  in (explicit-name x' || \
				{ echo "FAIL: named-lambda backtrace (mode=$$mode): $$out"; exit 1; }; \
		done; \
		out=$$(./$(TARGET) $$mode tools/backtrace_mutual.scm 2>/dev/null | \
			sed -n '/^Unhandled exception:/,$$p'); \
		lines=$$(printf '%s\n' "$$out" | grep -c '^  '); \
		last=$$(printf '%s\n' "$$out" | tail -n 1); \
		[ "$$lines" -eq 21 ] && printf '%s\n' "$$last" | grep -Eq '^  \.\.\. [0-9]+ more frames$$' || \
			{ echo "FAIL: backtrace line budget (mode=$$mode):"; echo "$$out"; exit 1; }; \
	done
	@out=$$(printf '%s\n' \
		'(define named-test (named-lambda (explicit-name x #!optional y) (begin (error "boom") x)))' \
		'(named-test 1)' | env VESPER_GC_STRESS=1 ./$(TARGET) --interpreter 2>&1); \
	printf '%s\n' "$$out" | grep -q '^  in (explicit-name x' && \
	! printf '%s\n' "$$out" | grep -q 'invalid continuation' || \
		{ echo "FAIL: interpreter error backtrace under collection: $$out"; exit 1; }
	@echo "PASS: backtraces of unhandled errors"

# Compare a stable semantic probe set against MIT/GNU Scheme.
test-diff: $(TARGET)
	@python3 tools/test_mit_differential.py
	@python3 tools/run_mit_differential.py

# Force a collection every N allocations while loading the stdlib and running
# a small workload, in both engines. Major intervals start at 200, not lower:
# a full semispace copy is expensive, and the CPS interpreter allocates far
# more per step than the VM, so MAJOR=17 there ran for the better part of an
# hour. MAJOR=200 still lands hundreds of full collections across the workload.
# Success is the workload's own verdict line plus a zero exit - not the absence
# of "error:" in the output, which some cases print deliberately (an unbound
# name evaluated inside a guard) before catching it. This is the only way rooting bugs show up
# reliably: at the default cadence a collection lands during the stdlib load
# roughly never, so a cell held across one survives by luck. Several intervals,
# because each one lands collections at different points.
test-gcstress: $(TARGET)
	@tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-gcstress.XXXXXX") || exit 1; \
	trap 'rm -f "$$tmp"' EXIT; \
	for spec in "VESPER_GC_STRESS=1" "VESPER_GC_STRESS=17" \
	             "VESPER_GC_STRESS=200" "VESPER_GC_STRESS=2000" \
	             "VESPER_GC_STRESS_MAJOR=200" "VESPER_GC_STRESS_MAJOR=2000"; do \
		for mode in "" "--interpreter"; do \
			printf "gcstress %-26s %-14s " "$$spec" "$${mode:-vm}"; \
			if env $$spec ./$(TARGET) $$mode gc_stress_tests.scm \
			     > "$$tmp" 2>&1 && \
			   grep -q "^GC stress tests: all passed" "$$tmp"; then \
				echo "ok"; \
			else \
				echo "FAILED"; cat "$$tmp"; exit 1; \
			fi; \
		done; \
	done

# A million macro expansions under keyword shadowing in each engine: none may
# mint a symbol, since symbols are never freed.
test-atom-growth: $(TARGET)
	@tmp=$$(mktemp "$${TMPDIR:-/tmp}/vesper-atom-growth.XXXXXX") || exit 1; \
	trap 'rm -f "$$tmp"' EXIT; \
	for mode in "" "--interpreter"; do \
		printf "atom growth %-14s " "$${mode:-vm}"; \
		if ./$(TARGET) $$mode atom_growth_tests.scm > "$$tmp" 2>&1 && \
		   grep -q "^atom growth: all passed" "$$tmp"; then \
			echo "ok"; \
		else \
			echo "FAILED"; cat "$$tmp"; exit 1; \
		fi; \
	done

# Static GC-safety checks over the C sources (see tools/lint_gc.py): roots
# that outlive their variable's scope, stores that bypass the write barrier,
# and overlapping writes into ctx.last_error. The self-test first proves the
# checks still fire on each bug class. Known findings awaiting fixes in files
# being changed elsewhere are listed in tools/lint_gc_allowlist.txt.
lint:
	@python3 tools/lint_gc.py --self-test
	@python3 tools/lint_gc.py

# Random terminating programs, run by the VM and the CPS interpreter, must
# print the same. A fixed seed keeps it reproducible; run the script with
# other seeds and a larger --count to search further (tools/fuzz_differential.py
# --help), or with --mit to compare against MIT Scheme as well.
test-fuzz: $(TARGET)
	@python3 tools/fuzz_differential.py --seed 1 --count 300 --stderr
	@python3 tools/fuzz_differential.py --seed 724 --count 300 --depth 4 --stderr
	@python3 tools/fuzz_differential.py --seed 42 --count 300 --depth 5 --stderr

# The interactive REPL's line editor, driven through a pseudo-terminal.
test-lineedit: $(TARGET)
	@python3 tools/test_repl_lineedit.py

# Run all tests, including the UBSan-only smoke path that works on macOS
# systems where ASan can hang before main.
test-all: lint test-bench test test-translate test-stdlib test-interpreter test-c test-prop test-unicode-grapheme test-numeric-oracle test-port-readiness test-r5rs test-stress test-ubsan test-repl-exit test-backtrace test-lineedit test-fuzz test-diff test-gcstress test-atom-growth

test-bench:
	@python3 -m unittest bench.test_run

# Time the programs in bench/; see bench/run.py for comparing two builds.
bench: $(TARGET)
	@python3 bench/run.py

clean:
	rm -f $(OBJS) $(DEBUG_OBJS) $(SAN_OBJS) $(UBSAN_OBJS) $(TARGET) \
	      $(DEBUG_TARGET) $(SAN_TARGET) $(UBSAN_TARGET) $(TEST_BINS) \
	      test_bignum_ubsan
	rm -f *.plist
	rm -rf tools/__pycache__

# Format code (requires clang-format)
format:
	clang-format -i $(SRCS) $(HEADERS) $(TEST_SRCS)
