#!/usr/bin/env python3
"""Compare vesper's semantics against MIT/GNU Scheme.

Each probe is evaluated three ways - vesper's bytecode VM, vesper's CPS
interpreter, and mit-scheme - and the three results must agree. Vesper models
MIT deliberately (see README), so a disagreement is either a vesper bug or a
place where the deviation should be recorded in EXPECTED_DEVIATIONS below.

Skips cleanly (exit 0) when mit-scheme is not installed, so `make test-diff`
stays usable on machines without it.
"""

import contextlib
import itertools
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
VESPER = os.path.join(ROOT, "vesper")

PRELUDE = """\
(define (%probe thunk)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler (lambda (e) (k 'error)) thunk))))
(define (%emit thunk) (write (%probe thunk)) (newline))
"""

# Probes are single expressions. Each is wrapped in %probe so that an error is
# reported as the symbol error in every implementation rather than dropping
# one of them into a REPL.
PROBES = [
    "(call-with-output-string (lambda (p) (fresh-line p) (display 1 p) (fresh-line p) (fresh-line p) (display \"x\\n\" p) (fresh-line p) (write-char #\\a p) (fresh-line p)))",
    "(list (make-vector 2) (let ((x (/ 0. 0.))) (list (eqv? x x) (eqv? x (- x)))))",
    "(write-to-string (string (integer->char 1) (integer->char 27) (integer->char 127) (integer->char 955) (integer->char 8203) (integer->char 12288) (integer->char 133)))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (car 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (cdr '())))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (set-car! '() 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (vector-ref (vector 1) 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (vector-ref '(1) 0)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (vector-ref (vector 1) 'a)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (vector-set! (vector) 0 0)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (string-ref \"abc\" 3)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (substring \"abc\" 2 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (length 5)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (+ 'a 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (+ 1 'a)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (- 'a)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (< 1 'a)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (> 'a 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (= 'a 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (/ 5 0)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (quotient 1 0)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (modulo 'a 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (remainder 1.5 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (symbol->string \"a\")))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-ref (make-equal-hash-table) 'x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (memq 'a 5)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (1 2)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda (x) x))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (floor 'a)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (char->integer \"a\")))))",
    "(list (if #f #f) (cond (#f 1)) (case 1 ((2) 3)) (vector-fill! (make-vector 1) 0) (for-each car '()))",
    "(let ((p (list 1)) (v (vector 1)) (h (make-equal-hash-table))) (list (set-car! p 2) (vector-set! v 0 2) (hash-table-set! h 1 2) (write-string \"\")))",
    "(let* ((x 1) (old (set! x 2))) (list old x))",
    "(let () (define (make flag) (let ((x 0)) (define (inc) (set! x (+ x 1)) x) (if flag (begin (inc) (inc))) inc)) (let* ((a (make #t)) (b (make #f)) (r1 (a)) (r2 (b)) (r3 (a)) (r4 (b)) (r5 (b))) (list r1 r2 r3 r4 r5)))",
    "(let loop ((i 0) (acc '())) (if (= i 3) (reverse acc) (let ((x i)) (define (bump!) (set! x (* x 10)) x) (let* ((p (bump!)) (q (bump!))) (loop (+ i 1) (cons (list p q) acc))))))",
    "(list (do ((i 0 (+ i 1))) ((memv i '(2)))) (do ((i 0 (+ i 1))) ((= i 3))))",
    "(let ((h (make-equal-hash-table))) (hash-table-set! h 1 2) (let* ((a (hash-table-delete! h 1)) (b (hash-table-delete! h 1))) (list a b)))",
    "(list #\\altmode #\\U+41 #\\rubout #\\linefeed #\\nul (integer->char 1) (integer->char 8364) (integer->char 160))",
    "(eq? '#!unspecific (if #f #f))",
    "(map symbol? '(#!optional #!rest #!default #!unspecific))",
    "(write-to-string '(#!optional #!rest #!default))",
    "(list #!default (default-object? #!default) (symbol? #!default) (eq? #!default '#!default))",
    "(let ((f (lambda (#!optional o) o))) (list (f) (symbol? (f)) (default-object? (f)) (write-to-string (f))))",
    "(let ((g (lambda (#!optional o) (if (default-object? o) 'dflt o)))) (list (g) (g #!default) (g 3) (g (string->symbol \"#!default\"))))",
    "(list (default-object? (string->symbol \"#!default\")) (write-to-string (string->symbol \"#!optional\")))",
    "(procedure-arity (eval (list 'lambda (list 'a (string->symbol \"#!optional\") 'b) 'b) system-global-environment))",
    "(let ((p (eval (list 'lambda (list 'a '#!optional 'b) 'b) system-global-environment))) (list (procedure-arity p) (p 1) (p 1 2)))",
    "(list (char-set=? (char-set) (char-set 'alphabetic)) (char-set=? (char-set 'numeric) (char-set)))",
    "(list (char-set=?) (char-set=? 'unused) (char-set= 'unused) (char-set<= 'unused))",
    "(char-set=? (char-set #\\a) (char-set #\\b) 'unused)",
    '(string-find-first-index char=? "" 4)',
    '(string-find-first-index #f "" "abc")',
    '(let ((s (string-copy "abc"))) (string-find-first-index (lambda (ch) (if (char=? ch #\\a) (string-set! s 1 #\\z)) (char=? ch #\\z)) s))',
    '(list (8-bit-char-set? (char-set)) (8-bit-char-set? (char-set (cons 0 256))) (8-bit-char-set? (char-set (cons 256 257))))',
    "(map (lambda (c) (char-in-set? c (char-set 'cased))) (list #\\a #\\A #\\ǅ #\\ª #\\中 #\\1))",
    "(let ((s (string-copy \"1\"))) (let ((set (char-set 'alphabetic s))) (string-set! s 0 #\\2) (list (char-in-set? #\\1 set) (char-in-set? #\\2 set))))",
    "(let ((r (cons 48 49))) (let ((set (char-set 'alphabetic r))) (set-car! r 49) (set-cdr! r 50) (list (char-in-set? #\\0 set) (char-in-set? #\\1 set))))",
    "(char-set 'alphabetic #f)",
    "(char-set 'alphabetic -1)",
    "(char-set 'alphabetic (cons 2 1))",
    "(char-set 'alphabetic (vector 1))",
    '(char-set-hash (char-set #\\a) #f)',
    '(char-set-hash (char-set) #f)',
    "(list (char-set-every char->integer (char-set #\\a #\\b)) (char-set-every (lambda (ch) 'yes) (char-set)) (char-set-every (lambda (ch) #f) (char-set #\\a)))",
    "(let ((k #f) (step 0) (seen '())) (let ((r (take-while (lambda (x) (if (= x 3) (call/cc (lambda (c) (set! k c) #t)) #t)) '(1 2 3 4 5)))) (set! seen (cons r seen)) (if (= step 0) (begin (set! step 1) (k #f)) (reverse seen))))",
    '(map (lambda (s) (list (string-upper-case? s) (string-lower-case? s))) \'("漢" "ª" "ǅ" "ß" "K" "112"))',
    "(let ((s (stream 1 2 3))) (let ((middle (stream-cdr s))) (stream-accumulate (lambda (x acc) (if (= x 3) (set-car! middle 8)) (cons x acc)) '() s)))",
    "(let ((s #f)) (set! s (cons-stream 1 (begin (set-car! s 9) (stream 2)))) (stream->list s))",
    "(let ((s #f)) (set! s (cons-stream 1 (begin (set-car! s 9) (stream 2)))) (stream-head s 2))",
    "(let ((k #f) (step 0) (seen '())) (let ((r (stream->list (cons-stream 1 (cons-stream 2 (cons-stream 3 (begin (call/cc (lambda (c) (set! k c) #f)) (stream 4 5)))))))) (set! seen (cons r seen)) (if (= step 0) (begin (set! step 1) (k #f)) (reverse seen))))",
    "(let ((k #f) (step 0) (seen '())) (let ((r (stream-head (cons-stream 1 (cons-stream 2 (cons-stream 3 (begin (call/cc (lambda (c) (set! k c) #f)) (stream 4 5))))) 5))) (set! seen (cons r seen)) (if (= step 0) (begin (set! step 1) (k #f)) (reverse seen))))",
    "(iota 0 'bad 1)",
    "(iota 0 1 'bad)",
    "(iota 0 1+2i 3+4i)",
    "(let ((xs (list 1 2 3))) (fold-left (lambda (n x y) (set-cdr! xs '()) (+ n x)) 0 xs '(a b c)))",
    "(let ((xs (list 1 2 3))) (fold-right (lambda (x y acc) (if (= x 3) (set-car! xs 9)) (cons (list x y) acc)) '() xs '(a b c)))",
    "(let ((xs (list 1 2 3))) (take-while (lambda (x) (if (= x 1) (set-car! xs 9)) #t) xs))",
    "(let ((xs (list 1 2 3))) (call-with-values (lambda () (span (lambda (x) (if (= x 1) (set-car! xs 9)) #t) xs)) list))",
    "(let ((xs (list 1 2 3))) (count (lambda (x y) (set-cdr! xs '()) #t) xs '(a b c)))",
    "(let ((xs (list 1 2 3))) (fold (lambda (x y n) (set-cdr! xs '()) (+ n x)) 0 xs '(a b c)))",
    "(let ((xs (list 1 2 3))) (call-with-values (lambda () (partition (lambda (x) (if (= x 1) (set-car! xs 9)) #f) xs)) list))",
    '(let ((k #f) (step 0) (seen \'())) (let ((result (string-count (lambda (c) (if (char=? c #\\b) (call/cc (lambda (cont) (set! k cont) #t)) #t)) "abc"))) (set! seen (cons result seen)) (if (= step 0) (begin (set! step 1) (k #f)) (reverse seen))))',
    '(let ((s (string-copy "abc"))) (string-count (lambda (a b) (if (char=? a #\\a) (string-set! s 1 #\\z)) (char=? a b)) s "az"))',
    '(let ((seen \'())) (let ((p (make-parameter 0 (lambda (x) (set! seen (cons x seen)) x)))) (set! seen \'()) (let ((inside (parameterize ((p 1) (p 2)) (p)))) (list inside (reverse seen) (p)))))',
    '(let ((p (make-parameter 0)) (resume #f) (seen \'()) (step 0)) (let ((result (parameterize ((p 1) (p 2)) (let ((tag (call/cc (lambda (k) (set! resume k) \'first)))) (list tag (p)))))) (set! seen (cons (list result (p)) seen)) (if (= step 0) (begin (set! step 1) (resume \'again)) (reverse seen))))',
    '(let ((s (string-copy "abc"))) (string-any (lambda (c) (if (char=? c #\\a) (string-set! s 1 #\\z)) (and (char=? c #\\z) c)) s))',
    '(let ((s (string-copy "abc"))) (string-every (lambda (c) (if (char=? c #\\a) (string-set! s 1 #\\z)) (not (char=? c #\\z))) s))',
    '(let ((v (vector 1 2 3))) (vector-map (lambda (x) (if (= x 1) (vector-set! v 1 9)) x) v))',
    '(let ((s (string-copy "abc"))) (string-map (lambda (c) (if (char=? c #\\a) (string-set! s 1 #\\z)) c) s))',
    '(let ((v (vector 1 2 3)) (seen \'())) (vector-for-each (lambda (x) (set! seen (cons x seen)) (if (= x 1) (vector-set! v 1 9))) v) (reverse seen))',
    '(let ((s (string-copy "abc")) (seen \'())) (string-for-each (lambda (c) (set! seen (cons c seen)) (if (char=? c #\\a) (string-set! s 1 #\\z))) s) (reverse seen))',
    '(let ((n 0)) (%probe (lambda () (string-map (lambda (c) (set! n (+ n 1)) #f) "abc"))) n)',
    '(let ((p (open-output-bytevector))) (close-output-port p) (display "" p))',
    '(let () (define-values (x) (values x)) x)',
    '(let () (define-values (x y) (values 1 x)) (list x y))',
    '(let () (define-values (a) (values 1)) (define-values (b c . r) (values 2 3 4 5)) (list a b c r))',
    "(symbol=? 1 'a)",
    "(symbol=? 'a 1)",
    "(symbol=? 'a 'a 1)",
    "(symbol=? 'a 'b 1)",
    '(stream-truncate 4 (lambda (x) #f))',
    '(stream-write (stream 1) (open-output-string) (open-output-string))',
    '(let* ((i (string-copy "-")) (p (string-copy "[")) (s (string-copy "]")) (j (string-joiner* \'infix i \'prefix p \'suffix s))) (string-set! i 0 #\\!) (string-set! p 0 #\\x) (string-set! s 0 #\\y) (j \'("a" "b")))',
    '(let ((b (string-builder)) (s (string-copy "abc"))) (b s) (string-set! s 0 #\\x) (list (b) (b \'mutable)))',
    # string-set! that changes a character's UTF-8 width, seen through the
    # string, a slice of it and an input port reading it.
    '(let* ((s (make-string 6 #\\a)) (v (string-slice s 1 4)) (p (open-input-string s))) (read-char p) (string-set! s 1 #\\λ) (string-set! v 1 #\\雪) (string-set! s 1 #\\b) (string-set! v 2 #\\Ω) (let* ((c1 (read-char p)) (c2 (read-char p))) (list s v (string-length s) (string-ref s 3) c1 c2 (string-upcase s))))',
    # Initial ports retain their identity and participate in parameterize.
    "(list (eq? (current-input-port) (current-input-port)) (eq? (current-output-port) (current-output-port)) (eq? (current-error-port) (current-error-port)))",
    '(parameterize ((current-output-port (open-output-string))) (display "hello") (get-output-string (current-output-port)))',
    '(parameterize ((current-input-port (open-input-string "42"))) (read))',
    '(parameterize ((current-error-port (open-output-string))) (display "oops" (current-error-port)) (get-output-string (current-error-port)))',
    '(let ((old (current-output-port)) (p (open-output-string))) (dynamic-wind (lambda () #f) (lambda () (current-output-port p) (eq? (current-output-port) p)) (lambda () (set-current-output-port! old))))',
    '(let ((p (open-output-string))) (close-output-port p) (parameterize ((current-output-port p)) (eq? p (current-output-port))))',
    '(let ((p (open-input-string "x"))) (close-input-port p) (parameterize ((current-input-port p)) (eq? p (current-input-port))))',
    '(parameterize ((current-output-port 42)) #t)',
    '(parameterize ((current-output-port (open-input-string "x"))) #t)',
    '(let ((p (open-output-bytevector))) (parameterize ((current-output-port p)) (write-u8 65)) (get-output-bytevector p))',
    '(let ((p (open-output-bytevector))) (parameterize ((current-error-port p)) (write-u8 65 (current-error-port))) (get-output-bytevector p))',
    '(let ((p (open-output-string))) (display "λ𝄞" p) (close-output-port p) (close-output-port p) (get-output-string p))',
    '(call-with-output-string (lambda (p) (display "text" p) (close-output-port p)))',
    "(list 1s2 1F-2 1.2D+3 1l0 #e1.2d-1 1d+2-1s-1i #x1d-2i)",
    """(map string->number '("1s0" ".2D-1" "1L+2@0" "1.0s-" "1e2f3"))""",
    """(map string->symbol '("+1d3" "-1s2+1f-3i" "+1l2@0"))""",
    "(list 1## 1#.#e-1 .23#d-1 #e1#/3# #x1# #e#b10# 1#+3i 1+2#i)",
    """(map string->number '("1.#" "#e1.#" "1#" "1/2#" "1#0" "1#.0" "1e2#" "#x1#d"))""",
    "(list 1/2@0 #x10@0 .5@0 1@-0.0)",
    '(map string->number \'("2@1" "1@1/2" "#e1@0" "#i2@0" "#x10@1" "1@2@3" "1@+i"))',
    "(list (make-polar 1/2 0) (make-polar +inf.0 0) (make-polar 0 1) (make-polar 0.0 -1) (make-polar 2 -0.0))",
    "(let ((r (expt 10 400))) (= (make-polar r 0) r))",
    "(let ((n (expt 2 2000))) (list (angle 0) (angle 1/2) (angle n) (angle (/ 1 n)) (inexact? (angle (make-rectangular 3 0.0)))))",
    "(let ((n (expt 2 2000))) (list (atan 0 0) (atan 0 1/2) (atan 0 n) (atan 0 (/ 1 n)) (inexact? (atan 0 1.0))))",
    "(let* ((n (expt 2 2000)) (tiny (/ 1 n)) (negative (- tiny))) (list (zero? tiny) (positive? tiny) (negative? negative) (expt 0 tiny) (angle negative) (atan 0 negative)))",
    "(let ((x '#1=(1 #1#))) (eq? (cadr x) x))",
    "(let ((x '#1=#2=#(#1#))) (eq? (vector-ref x 0) x))",
    "(let-syntax ((identity (syntax-rules () ((_ x) x)))) (let ((x (identity '#1=(a b))) (y (identity '#1#))) (eq? x y)))",
    "(let-syntax ((m (syntax-rules () ((m) '(|##protected##| . x))))) (m))",
    "(list (list= = '(2) '(1 . tail)) (list= = '() '(1 . tail)) (list= = '(2) '(1) 'tail))",
    "(let ((x (cons 1 'tail))) (list= = x x))",
    "(let ((x (circular-list 1 2))) (list= = x x))",
    "(list= = '(1 2) (circular-list 1 2))",
    "(let ((tail (list 2 3)) (count 0)) (list= (lambda (a b) (set! count (+ count 1)) (= a b)) (cons 1 tail) (cons 1 tail)) count)",
    "(eval '(parameterize (((make-parameter 1) 2)) 3) (environment '(scheme base)))",
    '(eval \'(guard (e (#t 42)) (error "imported guard")) (environment \'(scheme base)))',
    # Core syntax obeys the same import projections as procedures.
    "(guard (e (#t 'excluded)) (eval '(if #t 1 2) (environment '(only (scheme base) +))))",
    "(guard (e (#t 'excluded)) (eval '(if #t 1 2) (environment '(except (scheme base) if))))",
    "(guard (e (#t 'excluded)) (eval '(begin 1 2) (environment '(only (scheme base) +))))",
    "(eval '(custom-if #t 1 (missing)) (environment '(rename (scheme base) (if custom-if))))",
    "(eval '(p:if #f (missing) 2) (environment '(prefix (only (scheme base) if) p:)))",
    # User identifiers resembling implementation names still obey hygiene.
    "(let-syntax ((m (syntax-rules () ((m) |##gensym##999999|)))) (let ((|##gensym##999999| 7)) (m)))",
    "(let ((|##gensym##999998| 42)) (let-syntax ((m (syntax-rules () ((m) |##gensym##999998|)))) (let ((|##gensym##999998| 7)) (m))))",
    # A template's core keywords keep their meaning where the use site
    # rebinds them (they become core aliases).
    "(let-syntax ((m (syntax-rules () ((_ a b) (let ((t a)) (if t t b)))))) (let ((if list)) (m #f 3)))",
    "(let-syntax ((m (syntax-rules () ((_ a b) (let ((t a)) (if t t b)))))) (let ((let 0) (if list) (t 5)) (m #f t)))",
    "(let-syntax ((m (syntax-rules () ((_ a b) (begin a b))))) (let ((begin list)) (m 1 2)))",
    "(let-syntax ((m (syntax-rules () ((_ v) (cond (#f 1) (else v)))))) (let ((else #f)) (m 5)))",
    "(let-syntax ((m (syntax-rules () ((_) (quote (when 1 2)))))) (let ((quote list)) (m)))",
    "(let-syntax ((m (syntax-rules () ((_ v) ((lambda (y) y) v))))) (let ((lambda list)) (m 7)))",
    "(let-syntax ((m (syntax-rules () ((_ a) (lambda () a))))) ((lambda (x y) (let ((lambda list)) (list ((m x)) ((m y))))) 5 6))",
    "(let-syntax ((m (syntax-rules () ((_ a b) (let ((tmp a)) (set! a b) (set! b tmp)))))) (let ((set! list) (let 0) (p 1) (q 2)) (m p q) (list p q)))",
    "(let-syntax ((m (syntax-rules () ((_ n v) (define n v))))) (let ((define list)) (m x 9) x))",
    "(let-syntax ((m (syntax-rules () ((_ n) (letrec ((f (lambda (k) (if (= k 0) n (f (- k 1)))))) (f 3)))))) (let ((letrec list) (lambda list)) (m 8)))",
    "(let-syntax ((m (syntax-rules () ((_ x) (case x ((1) 'one) (else 0)))))) (let ((else #f)) (m 5)))",
    "(let-syntax ((m (syntax-rules () ((_ x) (cond ((assv x '((1 . one))) => cdr) (else 'none)))))) (let ((else #f) (=> #f)) (m 1)))",
    "(let-syntax ((m (syntax-rules () ((_ a b) (let ((t a)) (if t t b)))))) (let-syntax ((if (syntax-rules () ((_ a b c) 'macro-if)))) (m #f 3)))",
    "(let ((if list) (begin list) (letrec list) (lambda list)) (list (when #t 5) (do ((i 0 (+ i 1))) ((= i 3) i)) ((case-lambda ((a) a) ((a b) (+ a b))) 1 2)))",
    "(eval '(let ((else #f)) (case 1 (else 0))) (interaction-environment))",
    "(let-syntax ((quote (syntax-rules () ((quote x) 'macro-quote)))) (quote a))",
    # --- numeric tower ---
    "(+ 1 2)",
    "(exact->inexact 1/3)",
    "(- 1/2+3/4i)",
    "(/ 1/2+3/4i)",
    "(inexact->exact (make-rectangular 1/3 0.5))",
    "(inexact->exact (make-rectangular 0.5 1/3))",
    "(let* ((n (expt 2 2000)) (a (exact->inexact (make-rectangular 3 1.0))) (b (exact->inexact (make-rectangular 1.0 3))) (c (exact->inexact (make-rectangular n 1.0))) (d (exact->inexact (make-rectangular 3 -0.0)))) (list (inexact? (real-part a)) (inexact? (imag-part b)) (infinite? (real-part c)) (inexact? (real-part d)) (negative? (/ 1.0 (imag-part d)))))",
    "(let* ((n (expt 2 2000)) (a (exact->inexact (make-rectangular 1 (/ 1 n)))) (b (exact->inexact (make-rectangular 1 (- (/ 1 n)))))) (list (inexact? (imag-part a)) (positive? (/ 1.0 (imag-part a))) (inexact? (imag-part b)) (negative? (/ 1.0 (imag-part b)))))",
    "(inexact->exact (make-rectangular 9007199254740993 0.5))",
    "(inexact->exact (make-rectangular +inf.0 1.0))",
    "(inexact->exact (make-rectangular 1.0 +inf.0))",
    "(expt 2 100)",
    "(expt 2 -1)",
    "(expt 1/2 3)",
    "(exact (/ 1 3))",
    "(round 2.5)",
    "(round 3.5)",
    "(round -2.5)",
    "(round 7/2)",
    "(floor -7/2)",
    "(ceiling -7/2)",
    "(truncate -7/2)",
    "(rationalize 1/1000 0)",
    "(rationalize -1/1000 -1/1000000)",
    "(rationalize 9007199254740993 0)",
    "(rationalize -3/2 1/2)",
    "(let ((z (make-rectangular (expt 10 400) 1))) (list (finite? z) (infinite? z) (nan? z)))",
    "(list (/ 0 +nan.0) (/ 0 +inf.0 0) (/ 0 +inf.0) (/ 0 0.0))",
    "(/ 0 1.0 0)",
    "(/ 0 0.0 0)",
    "(/ 1 0 1.0)",
    "(/ 1 1.0 0)",
    "(list (/ 1.0 1.0 0) (/ 1e300 1e300 1e300) (/ 1e-300 1e-300 1e-300))",
    "(list (/ 0 0 1.0 +inf.0) (/ 0 0 1.0 +nan.0) (/ 0 1e300 1e300 0))",
    "(list (nan? (/ 0.0 (make-rectangular 1.0 +nan.0))) (nan? (/ (make-rectangular +nan.0 0.0) 1.0)) (nan? (/ 0.0 (make-rectangular +inf.0 +nan.0))))",
    "(list (nan? (/ (make-rectangular 1.0 2.0) (make-rectangular +inf.0 +inf.0))) (nan? (/ 0.0 (make-rectangular +inf.0 +inf.0))) (nan? (/ (make-rectangular 1.0 2.0) (make-rectangular +inf.0 1.0))))",
    "(list (/ (make-rectangular +inf.0 1.0) 2.0) (/ (make-rectangular 1.0 +inf.0) -2.0) (/ (make-rectangular +nan.0 1.0) 2.0))",
    "(let* ((n (expt 2 2000)) (a (/ (make-rectangular n 1.0) 2)) (b (/ (make-rectangular 3 -0.0) 2)) (c (/ (make-rectangular 0 1.0) 0.0))) (list (= (real-part a) (/ n 2)) (exact? (real-part a)) (real-part b) (negative? (/ 1.0 (imag-part b))) (real-part c) (infinite? (imag-part c))))",
    "(/ (make-rectangular 1 1.0) 0)",
    "(list (/ (make-rectangular +inf.0 1.0) (make-rectangular 0 2.0)) (/ (make-rectangular 1.0 +inf.0) (make-rectangular 0 -2.0)) (/ (make-rectangular 1.0 2.0) (make-rectangular 0 -0.0)))",
    "(let* ((n (expt 2 2000)) (a (/ 1 (make-rectangular 0 2.0))) (b (/ 1 (make-rectangular 0 +nan.0))) (c (/ (make-rectangular n 1.0) (make-rectangular 0 2))) (d (/ (make-rectangular 0 2.0)))) (list (real-part a) (= (imag-part a) -0.5) (real-part b) (nan? (imag-part b)) (= (imag-part c) (- (/ n 2))) (exact? (imag-part c)) (real-part d)))",
    "(list (/ 0 (make-rectangular 0 1.0)) (/ 0 (make-rectangular 0 -1.0)) (/ 0 (make-rectangular 0 0.0)) (/ 0 (make-rectangular 0 +inf.0)) (nan? (/ 0 (make-rectangular 0 +nan.0))))",
    "(let ((z (/ 0 (make-rectangular 0 +nan.0)))) (list (real-part z) (exact? (real-part z)) (nan? (imag-part z))))",
    "(let ((n (expt 10 400))) (list (* 0 n 1.0) (* 0 (/ n 3) 1.0)))",
    "(let ((a (+ (make-rectangular 0 1.0))) (b (+ (make-rectangular 3 0.0)))) (list (real-part a) (real-part b) (inexact? (imag-part b))))",
    "(let* ((n (expt 2 2000)) (a (- (make-rectangular n 1.0))) (b (- (make-rectangular 0 1.0))) (c (- (make-rectangular 3 0.0)))) (list (= (real-part a) (- n)) (exact? (real-part a)) (real-part b) (real-part c) (negative? (/ 1.0 (imag-part c)))))",
    "(let* ((n (expt 2 2000)) (z (make-rectangular n 1.0)) (a (+ z 1)) (b (- z 1)) (c (+ (make-rectangular 0 1.0) (make-rectangular 0 -1.0)))) (list (= (real-part a) (+ n 1)) (exact? (real-part a)) (= (real-part b) (- n 1)) (exact? (real-part b)) (real-part c) (inexact? (imag-part c))))",
    "(let ((neg (make-rectangular 1 -0.0)) (pos (make-rectangular 1 0.0))) (list (imag-part (+ neg 1)) (imag-part (+ 1 neg)) (imag-part (- neg 1)) (imag-part (- 1 pos))))",
    "(let* ((z (make-rectangular -1.0 +inf.0)) (a (* 0 z)) (b (* z 0))) (list (real-part a) (nan? (imag-part a)) (real-part b) (nan? (imag-part b))))",
    "(let* ((z (make-rectangular -1.0 +inf.0)) (a (* 0 z 1.0)) (b (* 1.0 0 z)) (c (* z 1.0 0))) (list (real-part a) (nan? (imag-part a)) (real-part b) (nan? (imag-part b)) (real-part c) (nan? (imag-part c))))",
    "(list (* (make-rectangular 1.0 +inf.0)) (* (make-rectangular 1.0 +inf.0) 2.0) (* 2.0 (make-rectangular 1.0 +inf.0)) (* (make-rectangular +inf.0 1.0) 2.0) (* (make-rectangular 1.0 +nan.0) 2.0))",
    "(let* ((n (expt 2 2000)) (z (make-rectangular n 1.0)) (a (* z 2)) (b (* 2 z)) (c (* 2 z 3)) (d (* (make-rectangular 3 0.0) 2))) (list (= (real-part a) (* n 2)) (exact? (real-part a)) (= (real-part b) (* n 2)) (= (real-part c) (* n 6)) (real-part d) (inexact? (imag-part d))))",
    "(list (* (make-rectangular +inf.0 1.0) (make-rectangular 0 2.0)) (* (make-rectangular 0 2.0) (make-rectangular +inf.0 1.0)) (* (make-rectangular 0 2.0) 2.0 (make-rectangular +inf.0 1.0)))",
    "(let ((n (expt 2 2000)) (z (make-rectangular 0 1.0))) (list (* n z) (* z n)))",
    "(let* ((n (expt 2 2000)) (z (make-rectangular n 1.0)) (j (make-rectangular 0 2)) (a (* z j)) (b (* j z)) (c (* z j 3))) (list (= (real-part a) -2.0) (= (imag-part a) (* n 2)) (exact? (imag-part a)) (= (imag-part b) (* n 2)) (= (imag-part c) (* n 6))))",
    "(let ((i (make-rectangular 0 1.0)) (j (make-rectangular 0 2.0)) (z (make-rectangular +inf.0 1.0))) (list (* i j z) (* i j 3.0 z)))",
    "(let ((z (* (make-rectangular 1e308 1e308) (make-rectangular 1e308 -1e308)))) (list (infinite? (real-part z)) (nan? (imag-part z))))",
    "(quotient -7 2)",
    "(remainder -7 2)",
    "(modulo -7 2)",
    "(gcd 0 0)",
    "(gcd 4 6)",
    "(lcm 4 6)",
    # inexactness contagion (R7RS 6.2.6)
    "(min 1 2.0)",
    "(max 1.0 2)",
    "(min 5 3 4.0)",
    "(min 1e300 1/2)",
    "(gcd 0.0 1)",
    "(gcd 4.0 6)",
    "(lcm 0.0 1)",
    "(lcm 4.0 6)",
    "(exact-integer? (round (max 1e-10 1.5 7/2)))",
    "(number->string 255 16)",
    "(number->string 1/3)",
    "(string->number \"#b101\")",
    "(string->number \"#o777\")",
    "(string->number \"#x-ff\")",
    "(string->number \"1/2\" 16)",
    "(= (real-part (string->number \"+inf.0+1.0i\")) +inf.0)",
    "(nan? (imag-part (string->number \"1+NaN.0i\")))",
    "(= (string->number \"+I\") 0+1i)",
    "(eqv? (string->number \"#e1.234567890123456789+1.0i\") 1234567890123456789/1000000000000000000+1i)",
    "(inexact? (real-part (string->number \"#i1+2i\")))",
    "(string->number \"#x1e-2i\")",
    "(string->number \"#e+inf.0+1i\")",
    "(read (open-input-string \"#e1.5+2.5i\"))",
    "(= (read (open-input-string \"#i+i\")) 0+1i)",
    "(read (open-input-string \"#d+inf.0\"))",
    "(read (open-input-string \".5+2i\"))",
    "(eqv? (string->number \"#i-0\") -0.0)",
    "(number->string 30-2i 16)",
    "(number->string 1/2+3/4i 2)",
    "(let* ((z (make-rectangular 1 (expt 10 400))) (s (number->string z))) (= z (string->number s)))",
    "(let ((s (number->string (make-rectangular 1.0 -0.0)))) (eqv? (imag-part (string->number s)) -0.0))",
    "(/ 1.0 0.0)",
    "(< 1 +inf.0)",
    "(sqrt 4)",
    "(sqrt 1/4)",
    "(sqrt -4)",
    "(map sqrt (list +2i -2i +1/2i -1/2i -0.0-8i 4-0.0i -1/4-0.0i))",
    "(map log (list -0.0 -0.0+0.0i -0.0-0.0i 1-0.0i 2+0.0i))",
    "(map log1p (list 0 -2 -1+i -1-i 0-0.0i))",
    "(map expm1 (list 0 1-0.0i 0+0.0i))",
    "(map (lambda (f) (f +i)) (list sin cos tan asin atan))",
    "(map (lambda (f) (f 1-0.0i)) (list exp sin cos tan asin acos atan))",
    "(log -1)",
    "(map log (list -1.0 +i -i +1.0i 0.0+1i -1+0.0i))",
    "(map (lambda (z) (exact? (real-part (acos z)))) (list 2 2.0 3/2 -2 2+0.0i 2-0.0i))",
    "(asin 2)",
    "(acos 2)",
    "(asin -2)",
    "(asin 0.5)",
    "(acos 0.5)",
    "(sin (asin 2))",
    "(atan 1 1)",
    "(atan 1+1i)",
    "(atan 0+2i)",
    "(imag-part (atan 0+1i))",
    "(imag-part (atan 0-1i))",
    "(let ((x (/ (+ (expt 2 1026) 1) 7))) (= (sqrt x) (sqrt (inexact x))))",
    "(imag-part (sqrt (make-rectangular -4.0 -0.0)))",
    "(sqrt 1.7e308+1.7e308i)",
    "(log 1.7e308+1.7e308i)",
    "(imag-part (asin 0.0+1e100i))",
    "(asin (make-rectangular 2.0 0.0))",
    "(acos (make-rectangular -2.0 -0.0))",
    "(sqrt1pm1 1.0+1e-20i)",
    "(sqrt1pm1 +inf.0)",
    "(log1p 1e-20+1e-20i)",
    "(log1p 0.0+1e-20i)",
    "(expm1 0.0+1e-20i)",
    "(log1p 1.7e308+1.7e308i)",
    "(= (expt 0.0+0.0i 2+1i) 0)",
    "(= (expt 0.0+0.0i 0) 1)",
    "(expt 0.0+0.0i -1)",
    "(imag-part (sqrt (exact->inexact (make-rectangular -4.0 -0.0))))",
    "(numerator 0.5)",
    "(denominator 0.5)",
    "(rationalize 3/10 1/10)",
    "(expt 2 1000)",
    "(* (expt 2 500) (expt 2 500))",
    "(gcd (expt 2 100) (expt 2 50))",
    "(quotient (expt 10 30) 7)",
    "(remainder (expt 10 30) 7)",
    "(eqv? 2 2.0)",
    "(eqv? 0.0 -0.0)",
    "(exact? 1/2)",
    "(integer? 2.0)",
    "(rational? 2.5)",

    # --- lists, strings, vectors, chars ---
    "(memq 2 '(1 2 . tail))",
    "(memv 2 '(1 2 . tail))",
    "(member 2 '(1 2 . tail))",
    "((member-procedure =) 2 '(1 2 . tail))",
    "(memq 2 '(1 . tail))",
    "(memv 2 '(1 . tail))",
    "(member 2 '(1 . tail))",
    "(list (memq 'c (list 'a 'b 'c 'd)) (memv 1.5 (list 1 1.5 2)) (member 2.0 '(1 2 3) =))",
    "(list (assq 'b '((a 1) (b 2))) (assv 2 '((1 . a) (2 . b))) (assoc 2.0 '((1 . a) (2 . b)) =))",
    "(assq 1 '((2 . 3) 5))",
    "(assv 1 '((2 . 3) . 4))",
    "(assoc 1 '(5))",
    "(list (caddr '(1 2 3)) (cdadr '(1 (2 3))) (cadddr '(1 2 3 4)) (cddddr '(1 2 3 4 5)) (map cadr '((1 2) (3 4))))",
    "(cadr '(1))",
    "(caddr 5)",
    "(cdddr '(1 2))",
    "(let ((calls 0)) (let ((result (call-with-values (lambda () (span (lambda (x) (set! calls (+ calls 1)) (< calls 3)) '(a b c d))) list))) (list result calls)))",
    "(let ((calls 0)) (let ((result (call-with-values (lambda () (break (lambda (x) (set! calls (+ calls 1)) (>= calls 3)) '(a b c d))) list))) (list result calls)))",
    "(find even? (circular-list 1 2 3))",
    "(any even? (circular-list 1 2 3))",
    "(every odd? (circular-list 1 2 3))",
    "(list-index even? (circular-list 1 2 3))",
    "(take-while odd? (circular-list 1 3 2))",
    "(let ((c (circular-list 1 3 2))) (eq? (drop-while odd? c) (cddr c)))",
    "(let ((c (circular-list 1 3 2))) (eq? (find-tail even? c) (cddr c)))",
    "(let ((c (circular-list 1 3 2))) (eq? (member 3 c) (cdr c)))",
    "(reverse '(1 2 3))",
    "(list-copy '(1 2 . 3))",
    "(last-pair '(1 2 3))",
    "(append '(1) '(2) 3)",
    "(concatenate '((1) (2 . tail)))",
    "(concatenate '(tail))",
    "(concatenate! (list (cons 1 'discarded) (cons 2 'tail)))",
    "(call-with-values (lambda () (unzip1 '((1 2 3 4 5 . tail)))) list)",
    "(call-with-values (lambda () (unzip2 '((1 2 3 4 5 . tail)))) list)",
    "(call-with-values (lambda () (unzip3 '((1 2 3 4 5 . tail)))) list)",
    "(call-with-values (lambda () (unzip4 '((1 2 3 4 5 . tail)))) list)",
    "(call-with-values (lambda () (unzip5 '((1 2 3 4 5 . tail)))) list)",
    "(assoc 2.0 '((1 a) (2 b)))",
    "(member 2.0 '(1 2 3))",
    "(assoc \"a\" '((\"a\" . 1)))",
    '(list (string-match-forward "雪λ😀" "雪λ😁") (string-match-backward "é雪λ" "ĩ雪λ"))',
    '(let ((set (char-set "acegikmoqsuwy😀"))) (list (string-find-next-char-in-set "λb😀yc" set 1 4) (string-find-previous-char-in-set "λb😀yc" set 1 4)))',
    '(list (string-find-next-char-ci "😀ΣςKſẞß" #\\k 1) (string-find-previous-char-ci "😀ΣςKſẞß" #\\σ 0 3))',
    "(substring \"hello\" 1 3)",
    "(string-copy \"hello\" 1)",
    "(string-append \"a\" \"b\" \"c\")",
    "(string-upcase \"straße\")",
    "(string<? \"a\" \"b\" \"c\")",
    "(char-ci=? #\\A #\\a)",
    "(char->integer #\\newline)",
    "(equal? (vector 1 2) (vector 1 2))",
    "(vector->list (vector 1 2 3) 1)",
    "(string->list \"abc\" 1)",
    "(let ((v (vector 1 2 3 4 5))) (vector-copy! v 0 v 2 5) v)",
    "(apply + 1 2 '(3 4))",
    "(map + '(1 2) '(3 4))",
    "(map + '(1) '(4 . tail))",
    "(map + '(4 5 . tail) '(1))",
    "(filter-map + '(1) '(4 . tail))",
    "(count < '(1) '(4 . tail))",
    "(append-map list '(1) '(4 . tail))",
    "(append-map! list '(1) '(4 . tail))",
    "(fold + 0 '(1) '(4 5 . tail))",
    "(fold-right + 0 '(1) '(4 5 . tail))",
    "(fold + 0 '(1) '(4 . tail))",
    "(fold-right + 0 '(1) '(4 . tail))",
    "(pair-fold (lambda (a b acc) (+ (car a) (car b) acc)) 0 '(1) '(4 . tail))",
    "(pair-fold-right (lambda (a b acc) (+ (car a) (car b) acc)) 0 '(1) '(4 . tail))",
    "(let ((sum 0)) (for-each (lambda (a b) (set! sum (+ sum a b))) '(1) '(4 . tail)) sum)",
    "(let ((sum 0)) (pair-for-each (lambda (a b) (set! sum (+ sum (car a) (car b)))) '(1) '(4 . tail)) sum)",
    "(zip '(1 2 3) (circular-list 'a 'b))",
    "(map list '(1) '() 'unused)",
    "(count < '(1) '() 'unused)",
    "(pair-fold #f 9 '(1) '() 'unused)",
    "(zip '(1) '() 'unused)",
    "(let ((saved #f) (first #f) (again? #f)) (let ((result (map (lambda (x) (if (= x 2) (call-with-current-continuation (lambda (k) (set! saved k) x)) x)) '(1 2 3)))) (if again? (list first result) (begin (set! first result) (set! again? #t) (saved 20)))))",
    "(let ((saved #f) (first #f) (again? #f)) (let ((result (map (lambda (x y) (if (= x 2) (call-with-current-continuation (lambda (k) (set! saved k) (+ x y))) (+ x y))) '(1 2 3) '(10 20 30)))) (if again? (list first result) (begin (set! first result) (set! again? #t) (saved 200)))))",
    "(eqv? (symbol->string 'k1) (symbol->string 'k1))",
    "(let* ((a (string->uninterned-symbol \"name\")) (b (string->uninterned-symbol \"name\")) (s (symbol->string a))) (list (eq? s (symbol->string a)) (eq? s (symbol->string b))))",
    "(symbol->string 'Abc)",
    "(symbol->string (string->symbol \"Abc\"))",
    "(eq? (string->symbol \"abc\") 'abc)",
    "(eq? (string->symbol \"123\") (read (open-input-string \"|123|\")))",
    "(let () (define-record-type thing (make-thing x) thing? (x thing-x)) (let ((ctor make-thing)) (set! make-thing (lambda (x) x)) (thing? (ctor 2))))",
    "(let () (define-record-type thing (make-thing x) thing? (x thing-x set-thing-x!)) (let ((obj (make-thing 1))) (set! thing? (lambda (x) #f)) (set-thing-x! obj 2) (thing-x obj)))",
    "(let () (define-record-type thing (make-thing make-thing) thing? (make-thing thing-x)) (let ((obj (make-thing 1))) (list (thing? obj) (thing-x obj))))",
    # Records are opaque and disjoint from every other type. Probes compare
    # predicates and field values only: printed forms carry object-hash
    # numbers, which depend on everything printed before.
    "(let () (define-record-type point (make-point x y) point? (x point-x set-point-x!) (y point-y)) (let ((p (make-point 1 2))) (list (vector? p) (procedure? p) (record? p) (point? p) (point? (vector 1 2)) (eq? (record-type-descriptor p) point) (record-type? point) (record-type? p) (record? point) (pair? p) (string? p) (symbol? p) (number? p) (char? p) (boolean? p) (null? p) (bytevector? p) (port? p))))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (list (equal? (make-point 1 2) (make-point 1 2)) (let ((p (make-point 1 2))) (list (eqv? p p) (equal? p p) (eq? p p)))))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (point-x 5))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (vector-ref (make-point 1 2) 0))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (vector-length (make-point 1 2)))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (length (make-point 1 2)))",
    "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y set-point-y!)) (let ((p (make-point 1 2))) (set-point-y! p 10) (list (point-x p) (point-y p))))",
    "(let () (define-record-type point #f point? (x point-x)) (list (point? 5) (record-type? point)))",
    "(let () (define-record-type point make-point point? (x point-x) (y point-y)) (let ((p (make-point 1 2))) (list (point-x p) (point-y p))))",
    "(let () (define-record-type <pt> (make-pt a) pt? (a pt-a)) (list (record-type-name <pt>) (record-type-field-names <pt>) (record-type? <pt>) (record? <pt>)))",
    "(let () (define-record-type point (make-point point) point? (point point-x)) (list (point-x (make-point 7)) (record-type? point)))",
    "(let () (define-record-type node (make-node rtd layout index obj value) node? (rtd node-rtd) (layout node-layout) (index node-index) (obj node-obj) (value node-value set-node-value!)) (let ((n (make-node 1 2 3 4 5))) (set-node-value! n 50) (list (node-rtd n) (node-layout n) (node-index n) (node-obj n) (node-value n) (node? n))))",
    "(let () (define-record-type k (make-k) k?) (let ((t (make-equal-hash-table)) (a (make-k)) (b (make-k))) (hash-table-set! t a 1) (hash-table-set! t b 2) (list (hash-table-ref/default t a #f) (hash-table-ref/default t b #f) (hash-table-ref/default t (make-k) 'none))))",
    # MIT's procedural record interface.
    "(let* ((q (make-record-type 'q '(a b))) (make-q (record-constructor q)) (q? (record-predicate q)) (q-a (record-accessor q 'a)) (set-q-b! (record-modifier q 'b)) (qq (make-q 1 2))) (set-q-b! qq 5) (list (record-type-name q) (q? qq) (q-a qq) ((record-accessor q 'b) qq) (q? 5) (record? qq) (record-type-field-names q)))",
    "(let* ((q (make-record-type 'q '(a b))) (make-q2 (record-constructor q '(b))) (r (make-q2 9))) (list ((record-accessor q 'a) r) ((record-accessor q 'b) r)))",
    "(let* ((q (make-record-type 'q '(a b))) (make-q (record-constructor q))) (make-q 1))",
    "(let* ((q (make-record-type 'q '(a b)))) ((record-accessor q 'c) 1))",
    "(let* ((q (make-record-type 'q '(a b)))) ((record-accessor q 'a) 1))",
    "(let* ((q (make-record-type \"q\" '(a b)))) (record-type-name q))",
    "(record-type-descriptor (delay 1))",
    # The runtime's other opaque objects: conditions, promises, char-sets and
    # bytevector ports are not vectors; MIT's record? is true of all but
    # promises.
    "(list (record? 5) (record? (vector 1)) (record? (delay 1)) (record? (make-promise 1)) (record? (char-set #\\a)) (record? (open-input-bytevector (bytevector 1))) (record? (open-output-bytevector)) (record? 'a) (record? \"s\") (record? car) (record? (lambda () 1)))",
    "(list (vector? (delay 1)) (vector? (char-set #\\a)) (vector? (open-input-bytevector (bytevector 1))) (vector? (open-output-bytevector)))",
    "(list (promise? (delay 1)) (promise? (make-promise 1)) (promise? (vector 1)) (char-set? (char-set #\\a)) (char-set? (vector 'char-set 'ranges '())))",
    "(let ((p (open-input-bytevector (bytevector 1 2)))) (list (port? p) (input-port? p) (binary-port? p) (textual-port? p) (vector? p) (record? p)))",
    "(let ((p (open-output-bytevector))) (list (port? p) (output-port? p) (binary-port? p) (vector? p)))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (list (vector? e) (record? e) (error-object-message e) (error-object-irritants e) (procedure? e)))) (lambda () (error \"boom\" 1 2)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error \"boom\" 1 \"two\" 'three)))))",

    # --- control, macros, exceptions ---
    "(let loop ((i 0) (a 0)) (if (= i 10) a (loop (+ i 1) (+ a i))))",
    "(do ((i 0 (+ i 1)) (a '() (cons i a))) ((= i 3) a))",
    "(case 2 ((1) 'one) ((2 3) 'two) (else 'other))",
    "(case 'a ((a) => (lambda (x) (list x x))) (else 'no))",
    "(case 'z ((a) 'no) (else => list))",
    "(cond ((assv 1 '((1 2))) => cadr) (else 'no))",
    "(guard (e (#t 'caught)) (call-with-current-continuation (lambda (k) (let ((x (expt 0 -4))) (+ x (k 9))))))",
    "(call-with-current-continuation (lambda (k) (+ 1 (k 42))))",
    "(call-with-values (lambda () (values 1 2)) list)",
    "(let-values (((a b) (values 1 2))) (list a b))",
    "(dynamic-wind (lambda () 1) (lambda () 2) (lambda () 3))",
    "(call-with-current-continuation (lambda (k) (dynamic-wind (lambda () 'in) (lambda () (k 7)) (lambda () 'out))))",
    "(guard (e (#t (list 'caught e))) (raise 'boom))",
    "(guard (e ((symbol? e) 'sym)) (raise 'x))",
    "(guard (e (#t 'outer)) (guard (e ((string? e) 'nope)) (raise 'sym)))",
    "(with-exception-handler (lambda (e) 99) (lambda () (raise-continuable 'c)))",
    "(with-exception-handler (lambda (e) 99) (lambda () (+ 1 (raise-continuable 1))))",
    # A handler returning from a non-continuable raise must raise a secondary
    # exception that an enclosing guard can catch (R7RS 6.11), not abort.
    "(guard (e (#t 'caught)) (with-exception-handler (lambda (e) 'ret) (lambda () (raise 'x))))",
    "(call/cc (lambda (k) (with-exception-handler (lambda (e) (k 'outer)) (lambda () (with-exception-handler (lambda (e) 'ret) (lambda () (raise 'x)))))))",
    "(let ((x 'outer)) (define-syntax m (syntax-rules () ((_) x))) (let ((x 'inner)) (m)))",
    "(let ((tmp 1) (other 2)) (define-syntax sw (syntax-rules () ((_ a b) (let ((tmp a)) (set! a b) (set! b tmp))))) (sw tmp other) (list tmp other))",
    "(let-syntax ((m (syntax-rules () ((_ x) (+ x 1))))) (m 5))",
    "(let ((case-key 5)) (case 1 ((1) case-key)))",
    "(let ((p (delay 1))) (list (force p) (force p)))",
    "(promise? (force (delay (delay 42))))",
    "(force (force (delay (delay 42))))",
    "(let ((first #t) (p #f)) (set! p (delay (if first (begin (set! first #f) (+ 1 (force p))) 2))) (list (force p) (force p)))",
    "(let ((count 0)) (let* ((p (delay (begin (set! count (+ count 1)) 42))) (q (delay-force p))) (force q) (force p) count))",
    "(let ((p (make-parameter 1))) (list (p) (parameterize ((p 2)) (p)) (p)))",
    "(let ((p (make-parameter 1)) (q (make-parameter 2))) (parameterize ((p 10) (q (p))) (list (p) (q))))",
    "(letrec ((f (lambda (x) (begin (begin (define (g) x))) (g)))) (f 42))",
    "(let-syntax ((h (syntax-rules () ((_) 99)))) (letrec ((f (lambda (x) (define (g) (h)) (begin (begin (define (h) x))) (g)))) (f 42)))",
    # procedure-arity: MIT's (min . max) pairs, max #f when unbounded. Vesper
    # takes a primitive's arity from primitive_table.c.
    "(map procedure-arity (list car cons + - * / = vector-ref number->string string-copy list append length call/cc call-with-values values string-append make-vector substring atan exact->inexact memq cadr vector-fill! eof-object bytevector-copy! map for-each max abs))",
    "(map procedure-arity (list (lambda () 1) (lambda (a b) a) (lambda (a . r) a) (lambda r r)))",
    "(let () (define (f a b c) a) (procedure-arity f))",
    "(map procedure-arity (list (lambda (#!optional x y) x) (lambda (x #!optional y z) x) (lambda (x #!optional y #!rest r) r) (lambda (x #!optional y) x)))",
    "(let ((h (expt 2 2000))) (list (* 0 h 1.0) (* h 0 1.0) (* h 1.0 0) (* 1.0 h 0) (* (- h) 1.0 0) (* 1.0 (- h) 0) (* 1e308 2.0 0) (* 0 1e308 2.0)))",
    "(let ((n (make-rectangular 0 +nan.0)) (i (make-rectangular 0 1.0)) (j (make-rectangular 0 +inf.0)) (z (make-rectangular 1.0 +inf.0))) (map (lambda (v) (list (real? v) (nan? (real-part v)) (nan? (imag-part v)))) (list (* 0 z i) (* 1 n i) (* 1 i n) (* 1 i j) (* 1 j i))))",
    "(procedure-arity 5)",
    # Ordinary non-tail recursion should not hit an engine limit at this depth.
    "(let ((f (lambda (f n) (if (= n 0) '() (cons n (f f (- n 1))))))) (length (f f 100000)))",
    # --- unassigned variables: a letrec, letrec* or internal-definition
    # variable read before its init has run is "Unassigned variable: NAME".
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x y) (y 1)) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (+ x 1))) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((v (vector 1 x)) (x 2)) v)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (lambda () y)) (y 1)) (x))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (if y 1 2)) (y #t)) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (letrec ((y z) (z 1)) y))) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x 1)) (letrec ((y x) (x 2)) y))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (begin (set! x 5) x))) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (begin (set! x 5) 7))) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (map (lambda (i) y) '(1 2))) (y 1)) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec ((x (apply (lambda () y) '())) (y 1)) x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec* ((a (lambda () b)) (c (a)) (b 1)) c)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (letrec* ((a 1) (b (+ a 1))) b)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda () (define a (+ a 1)) a))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda () (define a 1) (define b (+ b a)) b))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda () (define (a) c) (define b (a)) (define c 2) b))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda () (define a (lambda () b)) (define c (a)) (define b 2) c))))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda (x) (define x (+ x 1)) x) 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda (x) (define (g) x) (define y (g)) (define x 10) y) 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () ((lambda (x) (define (g) x) (define x 10) (g)) 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (let () (define a 1) (define b (lambda () c)) (define c (b)) c)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (let loop ((i 0)) (if (< i 3) (loop (+ i 1)) i))))))",
    # Procedural transformers (MIT's er-, rsc- and sc-macro-transformer).
    "(let-syntax ((swap! (er-macro-transformer (lambda (f r c) `(,(r 'let) ((,(r 'tmp) ,(cadr f))) (,(r 'set!) ,(cadr f) ,(caddr f)) (,(r 'set!) ,(caddr f) ,(r 'tmp))))))) (let ((tmp 1) (y 2) (let 0) (set! list)) (swap! tmp y) (list tmp y)))",
    "(let-syntax ((my-or (er-macro-transformer (lambda (f r c) `(,(r 'let) ((,(r 't) ,(cadr f))) (,(r 'if) ,(r 't) ,(r 't) ,(caddr f))))))) (let ((t 5) (if list)) (my-or #f t)))",
    "(let-syntax ((loop (er-macro-transformer (lambda (f r c) `(,(r 'call-with-current-continuation) (,(r 'lambda) (break) (,(r 'let) ,(r 'f) () ,@(cdr f) (,(r 'f))))))))) (let ((i 0)) (loop (set! i (+ i 1)) (if (= i 5) (break i)))))",
    "(let-syntax ((m (er-macro-transformer (lambda (f r c) (list (c (cadr f) (r 'else)) (c (r 'if) 'if)))))) (list (m else) (let ((else 1)) (m else)) (let ((if 2)) (m x))))",
    "(let-syntax ((m (er-macro-transformer (lambda (f r c) (eq? (r 'x) (r 'x)))))) (m))",
    "(let ((y 10)) (let-syntax ((m (er-macro-transformer (lambda (f r c) (r 'y))))) (list (m) (let ((z 1)) (m)))))",
    "(letrec-syntax ((ev? (er-macro-transformer (lambda (f r c) (if (null? (cdr f)) #t `(,(r 'od?) ,@(cddr f)))))) (od? (er-macro-transformer (lambda (f r c) (if (null? (cdr f)) #f `(,(r 'ev?) ,@(cddr f))))))) (list (ev? 1 2 3 4) (ev? 1 2 3)))",
    # A transformer sees no locals (they do not exist at syntax time), and its
    # errors are raised as errors (through eval, which defers them to run time
    # in MIT too).
    "(eval '(let ((z 3)) (let-syntax ((m (er-macro-transformer (lambda (f r c) z)))) (m))) (interaction-environment))",
    "(eval '(let-syntax ((m (er-macro-transformer (lambda (f r c) (car '()))))) (m)) (interaction-environment))",
    "(let-syntax ((m (er-macro-transformer (lambda (f r c) `(,(r 'quote) (,(r 'if) ,@(cdr f))))))) (let ((if 1)) (m a b)))",
    "(let ((x 'local)) (let-syntax ((r1 (rsc-macro-transformer (lambda (f e) 'x))) (r2 (rsc-macro-transformer (lambda (f e) (close-syntax 'x e))))) (list (r1) (r2))))",
    "(let-syntax ((push (rsc-macro-transformer (lambda (f e) `(,(make-syntactic-closure e '() 'set!) ,(caddr f) (,(make-syntactic-closure e '() 'cons) ,(cadr f) ,(caddr f))))))) (let ((cons list) (l '())) (push 1 l) l))",
    "(let-syntax ((push (sc-macro-transformer (lambda (f e) (let ((item (make-syntactic-closure e '() (cadr f))) (lst (make-syntactic-closure e '() (caddr f)))) `(set! ,lst (cons ,item ,lst))))))) (let ((cons list) (l '())) (push 3 l) l))",
    "(let-syntax ((m (sc-macro-transformer (lambda (f e) `(quote ,(list (identifier? 'a) (identifier? (close-syntax 'a e)) (identifier? 1) (identifier=? e 'a e 'a) (identifier=? e 'a e 'b))))))) (m))",
    # A call of a primitive compiled before the name is assigned, rebound
    # dynamically or shadowed must see the new binding (the VM skips the
    # check while no such change has happened).
    "(let ((g (lambda (a b) (lcm a b)))) (list (g 2 3) (fluid-let ((lcm (lambda (a b) 'fluid))) (g 2 3)) (g 2 3)))",
    "(let ((g (lambda (x) (exact->inexact x))) (orig exact->inexact)) (set! exact->inexact (lambda (x) 'assigned)) (let ((r (g 1))) (set! exact->inexact orig) (list r (g 1))))",
    "(let ((g (lambda (v) (vector-ref v 0)))) (list (let ((vector-ref (lambda (v i) 'local))) (vector-ref (vector 1) 0)) (let () (define (vector-ref v i) 'internal) (vector-ref (vector 1) 0)) (g (vector 1))))",
    # Fixnum arguments of a procedure whose parameters live on the VM stack.
    "(let ((f (lambda (a b) (list (eq? a b) (eqv? a 5) (+ a b) (* a b))))) (list (f 5 5) (f 3 4)))",
    # read on a string port reads from the port's buffer and leaves it just
    # past the datum, so later reads and read-char/read-line pick up there.
    '(let ((q (open-input-string "λx \\"é\\" (ü) ABC rest\\nnext"))) (let* ((d1 (read q)) (d2 (read q)) (d3 (read q)) (d4 (read q)) (c (read-char q)) (l1 (read-line q)) (l2 (read-line q)) (e (read q))) (list d1 d2 d3 d4 c l1 l2 (eof-object? e))))',
    '(let ((q (open-input-string "abc(1 2)"))) (let* ((a (read q)) (c (peek-char q)) (b (read q))) (list a c b (eof-object? (read q)))))',
]

# Compare every element across the native/fallback boundary. The step and
# count combinations cover both directions, zero steps, and empty progressions.
PROBES.extend(
    f"(iota {count} {start} {step})"
    for count, start, step in itertools.product(
        (0, 1, 2, 3, 17),
        (-(1 << 30) - 1, -(1 << 30), -(1 << 30) + 1,
         -1, 0, 1, (1 << 30) - 2, (1 << 30) - 1, 1 << 30),
        (-2, -1, 0, 1, 2),
    )
)

def list_boundary_probes():
    """Exercise traversal boundaries without following an endless cycle.

    A successful search may stop before a dotted tail; indexed operations
    need only the requested prefix. Mutation cases receive fresh list copies.
    """
    probes = []
    for shape in ("'()", "'tail", "'(1 . tail)", "'(1 2 3 . tail)", "'(1 2 3)"):
        source = f"(list-copy {shape})"
        for proc in ("list-ref", "list-tail", "take", "drop", "take-right",
                     "drop-right", "take!", "drop-right!"):
            for count in (0, 1, 3, 4):
                probes.append(f"({proc} {source} {count})")
        for proc in ("split-at", "split-at!"):
            for count in (0, 1, 3, 4):
                probes.append(
                    f"(call-with-values (lambda () ({proc} {source} {count})) list)")
        for proc in ("find", "find-tail", "take-while", "drop-while",
                     "take-while!", "list-index", "any", "every"):
            for predicate in ("even?", "odd?"):
                probes.append(f"({proc} {predicate} {source})")
        for proc in ("span", "break", "span!", "break!", "partition", "partition!"):
            probes.append(
                f"(call-with-values (lambda () ({proc} even? {source})) list)")
        for proc in ("filter", "remove", "filter!", "remove!"):
            probes.append(f"({proc} even? {source})")
        for proc in ("length", "length+", "last-pair", "last", "reverse",
                     "reverse!", "list-copy"):
            probes.append(f"({proc} {source})")
    probes.extend([
        "(let ((c (circular-list 1 2 3))) (list-ref c 8))",
        "(let ((c (circular-list 1 2 3))) (eq? (list-tail c 8) (cddr c)))",
        "(let ((c (circular-list 1 2 3))) (list-set! c 7 9) (take c 3))",
        "(let ((c (circular-list 1 2 3))) (take! c 5))",
        "(let ((calls 0)) (let ((result (call-with-values (lambda () (partition! (lambda (x) (set! calls (+ calls 1)) (odd? calls)) (list 1 2 3))) list))) (list result calls)))",
        "(let ((xs (list 1 2 3))) (call-with-values (lambda () (partition! (lambda (x) (if (= x 1) (set-cdr! xs '())) (odd? x)) xs)) list))",
        "(let ((xs (list 1 2 3))) (call-with-values (lambda () (partition! (lambda (x) (if (= x 1) (set-cdr! xs '())) (even? x)) xs)) list))",
        "(let ((xs (list 1 2 3))) (call-with-values (lambda () (partition (lambda (x) (if (= x 1) (set-cdr! xs '())) (odd? x)) xs)) list))",
        "(let ((xs (list 1 2 3))) (call-with-values (lambda () (partition (lambda (x) (if (= x 1) (set-cdr! xs (list 8 9))) (even? x)) xs)) list))",
        "(let ((xs (list 1 2 3 4))) (call-with-values (lambda () (partition (lambda (x) (if (= x 1) (set-cdr! (cdr xs) '())) (odd? x)) xs)) list))",
        "(let ((xs (list 1 2 3)) (ys (list 4 5 6))) (map! (lambda (x y) (if (= x 1) (set-cdr! ys '())) (+ x y)) xs ys))",
        "(let ((xs (list 1 2 3)) (ys (list 4 5 6))) (filter-map (lambda (x y) (if (= x 1) (set-cdr! xs '())) (+ x y)) xs ys))",
        "(let ((xs (list 1 2 3)) (ys (list 4 5 6))) (list-index (lambda (x y) (if (= x 1) (set-cdr! ys '())) (= (+ x y) 9)) xs ys))",
        "(let ((xs (list 1 2 3)) (ys (list 4 5 6))) (count (lambda (x y) (if (= x 1) (set-cdr! ys '())) (= (+ x y) 9)) xs ys))",
        "(let ((xs (list 1 2 3)) (ys (list 4 5 6))) (count (lambda (x y) (if (= x 1) (set-cdr! xs '())) (= (+ x y) 9)) xs ys))",
    ])
    return probes


PROBES.extend(list_boundary_probes())


def mit_library_probes():
    """MIT's list, vector, stream, special-form, timing, trace and pp library.

    Streams are compared through their elements (MIT writes a stream as
    {a ...}); trace output contains MIT's object-hash numbers, so it is
    checked for its layout around them.
    """
    probes = [
        # fold-left, reduce-left, there-exists?, for-all?
        "(fold-left list '() '(1 2 3 4))",
        "(fold-left + 0 '())",
        "(fold-left cons* '() '(a b c) '(1 2 3))",
        "(fold-left list '() '(a b c) '(1 2) '(x y z))",
        "(fold-left - 0 '(1 2 3))",
        "(fold-left + 0 '(1 2 . 3))",
        "(fold-left + 0 'x)",
        "(fold-left 3 0 '())",
        "(fold-left 3 0 '(1))",
        "(fold-left list '() (circular-list 1 2) '(a b c))",
        "(fold-left list '() '(1 2) '(a b . c))",
        "(fold-left list '() '() 'x)",
        "(reduce-left list '() '(1 2 3 4 5))",
        "(list (reduce-left + 0 '()) (reduce-left + 0 '(5)) (reduce-left list 'z '(5)) (reduce-left - 0 '(10 2 3)))",
        "(reduce-left + 0 '(1 . 2))",
        "(reduce-left + 0 'x)",
        "(list (there-exists? '(1 2 3) even?) (there-exists? '(1 2 3) (lambda (x) (and (even? x) x))) (there-exists? '() even?) (there-exists? '(1 3) even?) (there-exists? '() 5))",
        "(list (for-all? '(2 4) even?) (for-all? '(2 4) (lambda (x) (and (even? x) x))) (for-all? '() even?) (for-all? '(2 3) even?))",
        "(there-exists? '(1 2 . 4) even?)",
        "(there-exists? '(1 3 . 4) even?)",
        "(for-all? '(2 4 . 5) even?)",
        "(for-all? 'x even?)",
        "(there-exists? '(1 2) 5)",
        # list-head, sublist, except-last-pair(!)
        "(list-head '(1 2) -1)",
        "(list-head '(1 2) 1.)",
        "(list-head '(1 2 3) 'x)",
        "(let ((l (list 1 2))) (eq? l (list-head l 2)))",
        "(sublist '(a b c . d) 1 3)",
        "(sublist '(a b c . d) 1 4)",
        "(sublist 'x 0 0)",
        "(sublist '(a b c) 1 'x)",
        "(sublist '(a b c) 1. 2)",
        "(let ((l (list 1 2 3))) (list (except-last-pair! l) l))",
        "(let ((l (list 1 2 3))) (list (except-last-pair l) l))",
        "(except-last-pair! (list 1))",
        "(except-last-pair! (cons 1 (cons 2 3)))",
        "(except-last-pair! (cons 1 2))",
        "(except-last-pair! '())",
        "(except-last-pair! 'x)",
        "(length (except-last-pair (iota 100000)))",
        "(length (list-head (iota 100000) 99999))",
        # make-initialized-list, list-of-type?, vector-of-type?
        "(make-initialized-list 4 (lambda (i) (* i i)))",
        "(make-initialized-list 0 5)",
        "(make-initialized-list -1 list)",
        "(make-initialized-list 3 5)",
        "(list (list-of-type? '(1 2 3) number?) (list-of-type? '(1 a 3) number?) (list-of-type? '(1 2 . 3) number?) (list-of-type? '() number?) (list-of-type? 5 number?))",
        "(list (vector-of-type? #(1 2) number?) (vector-of-type? #(1 a) number?) (vector-of-type? '(1) number?) (vector-of-type? #() number?))",
        # del-ass*
        "(del-assq 'b '((a . 1) (b . 2) (c . 3) (b . 4)))",
        "(del-assv 2 '((1 . a) (2 . b) (2 . c) (3 . d)))",
        "(del-assoc '(1) '(((1) . a) ((2) . b)))",
        "(del-assq 'a '((a . 1) (a 2) (b . 3)))",
        "(del-assq 'b '())",
        "(del-assq 'b 'x)",
        "(del-assq 'a '((a . 1) x))",
        "(del-assq 'a '((b . 1) 1))",
        "(del-assq 'a '((a . 1) (b . 2) . x))",
        "(let* ((l (list (list 'a 1) (list 'b 2))) (r (del-assq 'c l))) (list (eq? r l) (eq? (car r) (car l))))",
        "(let* ((l (list (cons 'a 1) (cons 'b 2) (cons 'a 3))) (r (del-assq! 'a l))) (list r l))",
        "(del-assv! 1 (list (cons 1 2)))",
        "(del-assoc! \"x\" (list (cons \"x\" 2) (cons \"y\" 3)))",
        "(del-assq! 'a 'x)",
        "(del-assq! 'a '(1))",
        # Vectors
        "(make-initialized-vector 4 (lambda (i) (* i i)))",
        "(make-initialized-vector 0 3)",
        "(make-initialized-vector -1 list)",
        "(make-initialized-vector 1. list)",
        "(make-initialized-vector 2 3)",
        "(let ((id (lambda (x) x))) (map (lambda (key) (vector-binary-search #(1 3 5 7) < id key)) '(0 1 3 4 5 7 8)))",
        "(vector-binary-search #() < (lambda (x) x) 7)",
        "(vector-binary-search #((1 . a) (3 . b) (5 . c)) < car 3)",
        "(vector-binary-search #((1 . a) (3 . b) (5 . c)) < car 4)",
        "(vector-binary-search (vector \"apple\" \"banana\" \"cherry\") string<? (lambda (x) x) \"banana\")",
        "(vector-binary-search #(5 5 5 5 5) < (lambda (x) x) 5)",
        "(let ((log '())) (vector-binary-search #(1 3 5 7 9 11 13) (lambda (a b) (set! log (cons (list a b) log)) (< a b)) (lambda (x) x) 9) (reverse log))",
        "(let ((log '())) (vector-binary-search #(1 3 5 7 9 11 13) (lambda (a b) (set! log (cons (list a b) log)) (< a b)) (lambda (x) x) 4) (reverse log))",
        "(let ((log '())) (vector-binary-search #(1 3 5 7 9 11 13 15) (lambda (a b) (set! log (cons (list a b) log)) (< a b)) (lambda (x) (set! log (cons (list 'u x) log)) x) 1) (reverse log))",
        "(vector-binary-search '(1 2) < (lambda (x) x) 5)",
        "(vector-binary-search #(1 3 5 7) 5 < (lambda (x) x))",
        "(vector-binary-search #(1 3 5 7) 5 -)",
        "(subvector '(a) 0 0)",
        "(subvector #(a b c) 1)",
        "(subvector #(1 2 3) 1. 2)",
        "(list (vector-head #(a b c d) 2) (vector-head #(a b c d) 0) (vector-tail #(a b c d) 2) (vector-tail #(a b c d) 4))",
        "(vector-head #(a b c d) 5)",
        "(vector-tail #(a b c d) 5)",
        "(vector-tail #(a b c d) -1)",
        "(vector-head '(1) 0)",
        "(vector-tail '(1) 0)",
        "(let ((g (vector-grow #(a b c) 5))) (list (vector-length g) (vector-head g 3)))",
        "(let ((v (vector 1 2))) (list (vector-grow v 2) (eq? v (vector-grow v 2))))",
        "(vector-grow (vector) 0)",
        "(vector-grow #(a b c) 2)",
        "(vector-grow '(a) 2)",
        "(vector-grow #(1 2) 'x)",
        "(vector-grow #(1 2) 2.)",
        "(vector-first #(1 2 3))",
        "(vector-first #())",
        "(subvector->list #(a b c d) 1 3)",
        "(subvector->list #(a b c d) 1 5)",
        "(subvector->list #(1 2 3) 2 1)",
        "(subvector->list '(1) 0 0)",
        "(let ((v (vector 1 2 3 4 5))) (subvector-fill! v 1 3 'x) v)",
        "(let ((v (vector 1 2 3 4 5))) (subvector-fill! v 1 6 'x) v)",
        "(subvector-fill! (vector 1 2) 1 0 'x)",
        "(subvector-fill! '(1 2) 0 0 'x)",
        "(let ((v (vector 1 2 3 4 5)) (w (vector 'a 'b 'c 'd 'e))) (subvector-move-left! v 1 3 w 2) w)",
        "(let ((v (vector 1 2 3 4 5)) (w (vector 'a 'b 'c 'd 'e))) (subvector-move-right! v 1 3 w 2) w)",
        "(let ((v (vector 1 2 3 4 5))) (subvector-move-left! v 1 4 v 0) v)",
        "(let ((v (vector 1 2 3 4 5))) (subvector-move-right! v 0 3 v 1) v)",
        "(let ((v (vector 1 2 3 4 5))) (subvector-move-left! v 0 3 v 1) v)",
        "(let ((v (vector 1 2 3))) (subvector-move-left! (vector 'a 'b) 2 2 v 3) v)",
        "(subvector-move-left! (vector 1 2) 0 3 (vector 1 2 3) 0)",
        "(subvector-move-left! (vector 1 2) 1 0 (vector 1 2 3) 0)",
        "(subvector-move-left! (vector 1 2) 0 2 (vector 1 2 3) 2)",
        "(subvector-move-left! (vector 1 2) 0 2 '(1 2 3) 0)",
        "(subvector-move-right! (vector 1 2) 0 2 (vector 1 2 3) -1)",
        # Streams
        "(let ((s (let ints ((n 0)) (cons-stream n (ints (+ n 1)))))) (list (stream-pair? s) (stream-car s) (stream-car (stream-cdr s)) (stream-first s) (stream-first (stream-rest s)) (stream-head s 5) (stream-car (stream-tail s 10)) (stream-ref s 7)))",
        "(list (stream-pair? (cons 1 2)) (stream-pair? (cons 1 (delay 2))) (stream-pair? (cons 1 (make-promise 2))) (stream-pair? '()) (stream-pair? 5) (stream-pair? (stream 1)))",
        "(stream-car '())",
        "(stream-cdr '())",
        "(stream-car (cons 1 2))",
        "(stream-cdr (cons 1 2))",
        "(stream-first '())",
        "(stream-rest '())",
        "(list (stream-null? '()) (stream-null? (stream 1)) (stream-null? 5) (empty-stream? '()) (empty-stream? the-empty-stream) the-empty-stream (stream) (list->stream '()) (stream-rest (stream 1)))",
        "(list (stream-head (stream 1 2 3) 2) (stream-head (stream) 0) (stream-head 5 0) (stream-tail (stream 1 2) 2) (stream-tail (stream) 0) (stream-tail 5 0))",
        "(stream-head (stream 1 2) 3)",
        "(stream-head (stream 1 2) -1)",
        "(stream-head (stream 1 2 3) 1.)",
        "(stream-head 5 1)",
        "(stream-tail (stream 1 2) 3)",
        "(stream-tail '(1 2) 1)",
        "(stream-ref (stream 1 2) 2)",
        "(stream-ref (stream 0 1 2) 1.)",
        "(stream-ref 5 0)",
        "(list (stream->list (stream 1 2 3)) (stream->list (stream)) (stream->list (list->stream '(a b c))) (stream->list (stream-tail (stream 1 2 3) 1)))",
        "(stream->list 5)",
        "(stream->list (cons 1 2))",
        "(stream->list (cons-stream 1 2))",
        "(list->stream 'x)",
        "(stream-car (list->stream '(a b . c)))",
        "(stream->list (list->stream '(a b . c)))",
        "(list (stream-length (stream 1 2 3)) (stream-length (stream)))",
        "(stream-length (cons-stream 1 2))",
        "(stream-length '(1 2))",
        "(stream-length (stream-head (stream 1 2) 1))",
        "(let ((n 0)) (let ((s (cons-stream 1 (begin (set! n (+ n 1)) '())))) (stream-cdr s) (stream-cdr s) n))",
        "(let ((n 0)) (cons-stream (begin (set! n (+ n 1)) 1) (set! n 10)) n)",
        "(let ((n 0)) (stream-head (cons-stream 1 (begin (set! n 1) '())) 1) n)",
        "(let ((n 0)) (stream-tail (cons-stream 1 (begin (set! n 1) '())) 1) n)",
        "(let ((n 0)) (stream-ref (cons-stream 1 (begin (set! n 1) '())) 0) n)",
        "(let ((n 0)) (stream-filter odd? (cons-stream 1 (begin (set! n 1) '()))) n)",
        "(let ((n 0)) (stream-map - (cons-stream 1 (begin (set! n 1) '()))) n)",
        "(let ((n 0)) (stream-append (cons-stream 1 (begin (set! n 1) '())) '()) n)",
        "(let ((s (let ints ((n 0)) (cons-stream n (ints (+ n 1)))))) (list (stream-head (stream-map + s s) 4) (stream-head (stream-filter even? s) 4) (stream-head (stream-filter odd? (stream-map (lambda (x) (* x 3)) s)) 3)))",
        "(list (stream->list (stream-map + (stream 1 2 3) (stream 10 20))) (stream->list (stream-map (lambda (x y) (list x y)) (stream 1 2 3) (stream 'a 'b 'c))) (stream-map car '()) (stream-filter car '()))",
        "(stream-map + '(1 2))",
        "(stream-head (stream-map + (stream 1 2 3)) 5)",
        "(list (stream->list (stream-filter even? (stream 1 2 3 4 5))) (stream-filter odd? (stream 2 4 6)) (stream-pair? (stream-filter odd? (stream 1 2 3))))",
        "(stream-filter even? '(1 2))",
        "(let ((acc '())) (stream-for-each (lambda (x) (set! acc (cons x acc))) (stream 1 2 3)) acc)",
        "(let ((acc '())) (stream-for-each (lambda (x y) (set! acc (cons (list x y) acc))) (stream 1 2 3) (stream 'a 'b)) (reverse acc))",
        "(stream-for-each display 5)",
        "(stream-for-each (lambda (x y) x) (stream 1 2) 5)",
        "(list (stream->list (stream-append (stream 1 2) (stream 3) (stream))) (stream->list (stream-append)) (stream-append 5) (stream-car (stream-append (stream 1) 5)))",
        "(let ((s (let ints ((n 0)) (cons-stream n (ints (+ n 1)))))) (stream-head (stream-append (stream 1 2) s) 4))",
        "(stream->list (stream-append (stream 1) 5))",
        "(stream-length (stream-append (stream 1) (cons-stream 2 3)))",
        "(list (stream->list (stream-append-map (lambda (x) (stream x x)) (stream 1 2 3))) (stream-append-map (lambda (x) (stream)) (stream 1 2)) (stream->list (stream-append-map (lambda (x y) (stream x y)) (stream 1 2) (stream 'a 'b 'c))))",
        "(stream-append-map (lambda (x) 5) (stream 1 2))",
        "(list (stream-accumulate + 0 (stream 1 2 3)) (stream-accumulate cons '() (stream 1 2 3)) (stream-accumulate list 'z (stream 1 2 3)))",
        "(stream-accumulate + 0 '(1))",
        "(list (stream-last (stream 1 2 3)) (stream->list (stream-last-pair (stream 1 2 3))))",
        "(stream-last (stream))",
        "(stream-last-pair (cons-stream 1 2))",
        "(let ((s (let ints ((n 0)) (cons-stream n (ints (+ n 1)))))) (list (stream->list (stream-truncate s (lambda (x) (> x 4)))) (stream->list (stream-truncate (stream 1 2 3) (lambda (x) #f)))))",
        "(list (call-with-output-string (lambda (p) (stream-write (stream 1 \"a\" 3) p))) (call-with-output-string (lambda (p) (stream-write (stream) p))) (call-with-output-string (lambda (p) (parameterize ((current-output-port p)) (stream-write (stream 'a \"b\"))))))",
        "(stream-write (stream 1 2) 5)",
        "(call-with-output-string (lambda (p) (stream-write (cons-stream 1 2) p)))",
        "(list (stream->list (cons-stream* 1 2 (stream 3 4))) (stream->list (cons-stream* (stream 3 4))) (stream-pair? (cons-stream* 1 2)) (cons-stream* 1))",
        "(stream-head prime-numbers-stream 10)",
        "(let ((s (let ints ((n 0)) (cons-stream n (ints (+ n 1)))))) (list (stream-ref s 20000) (length (stream-head s 20000))))",
        "(stream-accumulate + 0 (list->stream (iota 20000)))",
        # Special forms
        "((named-lambda (foo x) (* x 2)) 4)",
        "((named-lambda (foo x) (if (= x 0) 'done (foo (- x 1)))) 4)",
        "(let ((x 1)) (list (fluid-let ((x 2)) x) x))",
        "(let ((x 1) (y 2)) (fluid-let ((x 10) (y 20)) (set! x 11)) (list x y))",
        "(let ((x 1) (y 2)) (list (fluid-let ((x 10) (y x)) (list x y)) x y))",
        "(fluid-let () 5)",
        "(let ((x 1)) (list (call-with-current-continuation (lambda (k) (fluid-let ((x 2)) (k x)))) x))",
        "(let ((x 10) (k #f) (n 0) (log '())) (fluid-let ((x 30)) (call/cc (lambda (c) (set! k c))) (set! log (cons x log)) (set! x (+ x 1))) (set! log (cons x log)) (if (< n 1) (begin (set! n (+ n 1)) (k #f))) (reverse log))",
        "(let () (define-integrable (sq x) (* x x)) (sq 5))",
        "(begin (assert #t) (assert 1) (assert '()) 'ok)",
        "(assert #f)",
        "(let ((x 5)) (assert (> x 3) \"x too small\") 'ok)",
        "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (assert (= 1 2))))))",
        "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (assert #f (string-append \"a\" \"b\") 'x)))))",
        # Miscellaneous
        "(list (call-with-output-string (lambda (p) (write-line '(1 \"a\" #\\b) p))) (call-with-output-string (lambda (p) (parameterize ((current-output-port p)) (write-line \"x\") (write-line 'y)))))",
        "(write-line \"a\" 5)",
        "(list (symbol-append 'foo 'bar) (symbol-append) (symbol-append 'a \"b\") (symbol-append 'a 1) (symbol-append 'a 'b 'c))",
        "(list (symbol<? 'a 'b) (symbol<? 'b 'a) (symbol<? 'a 'a) (symbol<? 'abc 'abd) (symbol<? 'b 'abc))",
        "(symbol<? 'a \"b\")",
        "(symbol<? 'a 'b 'c)",
        "(list (char-ascii? #\\a) (char-ascii? #\\x7f) (char-ascii? #\\x80) (char-ascii? #\\x100))",
        "(char-ascii? 1)",
        "(list (cube 3) (cube 2/3) (cube 1.5))",
        "(cube 'x)",
        "(with-values (lambda () (values 1 2)) list)",
        "(let ((k (constant-procedure 5))) (list (k) (k 1 2 3)))",
        "(list (guarantee integer? 5 'foo) (guarantee (lambda (x) (and (integer? x) 'yes)) 5 'foo))",
        "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (guarantee integer? 'x 'foo)))))",
        "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (guarantee integer? 'x)))))",
        "(let ((h (make-equal-hash-table))) (hash-table/put! h 'a 1) (let* ((a (hash-table/get h 'a #f)) (b (hash-table/get h 'b 'none)) (n (hash-table/count h))) (hash-table/remove! h 'a) (hash-table/put! h 'x 1) (let ((keys (hash-table/key-list h)) (data (hash-table/datum-list h))) (hash-table/clear! h) (list a b n keys data (hash-table/count h)))))",
        "(hash-table/get (make-equal-hash-table) 'a)",
        "(hash-table/get 5 'a #f)",
        # Timing: only the deterministic properties
        "(list (inexact? (runtime)) (exact-nonnegative-integer? (real-time-clock)) (exact-nonnegative-integer? (process-time-clock)) (internal-time/ticks->seconds 1500) (internal-time/seconds->ticks 1.5))",
        "(with-timings (lambda () 'done) (lambda (run gc real) 'ignored))",
        "(let ((got #f)) (with-timings (lambda () 1) (lambda (run gc real) (set! got (map exact-nonnegative-integer? (list run gc real))))) got)",
        # trace: checked around MIT's hash numbers
        "(let ((p (open-output-string))) (define (f x) (* x 2)) (trace f) (let ((r (parameterize ((trace-output-port p)) (f 3)))) (untrace f) (let ((s (get-output-string p))) (list r (string-search-forward \"[Entering #[compound-procedure \" s 0) (and (string-search-forward \" f]\\n    Args: 3]\\n[6\\n      <== #[compound-procedure \" s 0) #t) (and (string-search-forward \" f]\\n    Args: 3]\\n\" (substring s 40 (string-length s)) 0) #t)))))",
        "(let ((p (open-output-string))) (define (h x) (if (> x 0) (h (- x 1)) 'done)) (trace h) (parameterize ((trace-output-port p)) (h 2)) (untrace h) (let ((s (get-output-string p))) (list (length (filter (lambda (c) (char=? c #\\newline)) (string->list s))) (and (string-search-forward \"Args: 0]\\n[done\\n\" s 0) #t))))",
        "(let ((p (open-output-string))) (define (g a . rest) (list a rest)) (trace-entry g) (parameterize ((trace-output-port p)) (g 1 2 3) (g 1)) (untrace g) (let ((s (get-output-string p))) (list (and (string-search-forward \" g]\\n    Args: 1\\n          (2 3)]\\n\" s 0) #t) (and (string-search-forward \" g]\\n    Args: 1\\n          ()]\\n\" s 0) #t) (string-search-forward \"<==\" s 0))))",
        "(let ((p (open-output-string))) (define (g a . rest) (list a rest)) (trace-exit g) (parameterize ((trace-output-port p)) (g 1 2)) (untrace g) (let ((s (get-output-string p))) (list (string-search-forward \"[(1 (2))\\n      <== #[compound-procedure \" s 0) (string-search-forward \"Entering\" s 0))))",
        "(let ((p (open-output-string))) (define (k) 'k) (trace k) (parameterize ((trace-output-port p)) (k)) (untrace k) (let ((s (get-output-string p))) (list (and (string-search-forward \" k]]\\n[k\\n      <== #[compound-procedure \" s 0) #t))))",
        "(let ((p (open-output-string))) (define (big) (iota 30)) (trace big) (parameterize ((trace-output-port p)) (big)) (untrace big) (let ((s (get-output-string p))) (and (string-search-forward \" big]]\\n[(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28...\\n      <== \" s 0) #t)))",
        "(let ((p (open-output-string))) (define (str s) s) (trace str) (parameterize ((trace-output-port p)) (str (make-string 70 #\\a)) (str (make-string 76 #\\b))) (untrace str) (let ((s (get-output-string p))) (list (and (string-search-forward (string-append \"    Args: \\\"\" (make-string 67 #\\a) \"...]\") s 0) #t) (and (string-search-forward (string-append \"[\\\"\" (make-string 70 #\\a) \"\\\"\\n\") s 0) #t) (and (string-search-forward (string-append \"[\\\"\" (make-string 76 #\\b) \"...\\n\") s 0) #t))))",
        "(let ((p (open-output-string))) (define (f x) x) (trace-both f) (trace-entry f) (parameterize ((trace-output-port p)) (f 4)) (untrace-exit f) (parameterize ((trace-output-port p)) (f 5)) (untrace-entry f) (parameterize ((trace-output-port p)) (f 6)) (let ((s (get-output-string p))) (list (and (string-search-forward \"Args: 4]\\n[4\\n\" s 0) #t) (and (string-search-forward \"Args: 5]\\n\" s 0) #t) (string-search-forward \"[5\" s 0) (string-search-forward \"Args: 6\" s 0))))",
        "(let ((p (open-output-string))) (define (thrower x) (car x)) (trace thrower) (parameterize ((trace-output-port p)) (call/cc (lambda (k) (with-exception-handler (lambda (e) (k #f)) (lambda () (thrower 5)))))) (untrace thrower) (let ((s (get-output-string p))) (list (and (string-search-forward \"Entering\" s 0) #t) (string-search-forward \"<==\" s 0))))",
        "(let () (define (f) 1) (untrace f))",
        "(let ((five 5)) (trace five))",
        # pp: layout as MIT prints it
    ]
    pp_cases = [
        "'(if a b c)", "'(1 (if a b c))", "'(cond (a b) (else c))", "'(and a b)",
        "'(or a b)", "'(let ((x 1)) x)", "'(let* ((x 1)) x)", "'(letrec ((x 1)) x)",
        "'(let loop ((x 1)) x)", "'(define x 1)", "'(define-syntax a b)",
        "'(define-record-type p (mk) p?)", "'(named-lambda (f) 1)", "'(lambda () 1)",
        "'(lambda (x))", "'(begin a b)", "'(do ((i 0)) (#t) x)", "'(case x (else 1))",
        "'(when a b)", "'(fluid-let ((x 1)) x)", "'(let-values (((a) 1)) a)",
        "'(parameterize ((p 1)) 1)", "'(guard (e (#t 1)) 1)", "'(set! x 1)",
        "'(let* a b)", "'(let a b)", "'(fluid-let a b)", "'(define* a b)",
        "'(define-library a b)", "'(if)", "'(if a)", "'(let x)", "'(f)",
        "''a", "'(quote a b)", "'(1 'a `b ,c ,@d)", "'(a . b)", "'(a b . c)",
        "'#(a #(b c))", "(list->vector (iota 3))", "(vector)", "\"a\\nb\"",
        "(list 'a (string->symbol \"B c\") \"s\\\\t\" #\\space 1/2 #t '())",
        "'(define (long-function-name-here alpha beta gamma) (let ((delta (+ alpha beta)) (epsilon (* gamma gamma))) (if (> delta epsilon) (list 'delta-wins delta epsilon) (begin (display \"epsilon wins\") (newline) (list 'epsilon-wins epsilon delta)))))",
        "'(aaaaaaaaaa bbbbbbbbbbb ccccccccccc ddddddddddd eeeeeeeeeee fffffffffff ggggggggggg hhhhhhhhhhh iiiiiiiiii)",
        "'((aaaaaaaaaa . 1) (bbbbbbbbbbb . 2) (ccccccccccc . 3) (ddddddddddd . 4) (eeeeeeeeeee . 5) (fffffffffff . 6))",
        "(iota 40)", "(make-vector 30 'abc)", "(list->vector (iota 30))",
        "(list->vector (iota 100))",
        "'(foo (bar baz quux quuux quuuux quuuuux) (bar baz quux quuux quuuux quuuuux) (bar baz quux quuux quuuux quuuuux))",
        "'(let loop ((i 0) (acc '())) (if (= i 10) (reverse acc) (loop (+ i 1) (cons (* i i) acc))))",
        "'(cond ((assv key alist) => cdr) ((eq? key 'default) default-value-here) (else (error \"Unknown key:\" key)))",
        "'(if (and (pair? some-long-variable) (null? (cdr some-long-variable))) (car some-long-variable) (error \"bad\"))",
        "'(do ((i 0 (+ i 1)) (acc '() (cons i acc))) ((= i 100000000000) (reverse acc)) (display i) (newline))",
        "'(case x ((1 2 3) 'small-number-here) ((4 5 6) 'medium-number-here) (else 'large-number-here))",
        "'(f (g (h (i (j (k (l (m (n (o (p (q (r (s (t (u (v (w (x (y (z 1234567890123456789)))))))))))))))))))))",
        "'(define-syntax swap! (syntax-rules () ((_ a b) (let ((tmp a)) (set! a b) (set! b tmp)))))",
        "'(set! some-variable (some-function-with-a-long-name argument-one argument-two arg-three))",
        "'#(aaaaaaaaaaa bbbbbbbbbbbb ccccccccccccc dddddddddddd eeeeeeeeeeeee ffffffffffff ggggggggg)",
        "(list 'ff 'g (make-string 69 #\\a))", "(list 'ff 'g (make-string 70 #\\a))",
        "(list 'ff 'g (make-string 72 #\\a))", "(list 'ff (make-string 72 #\\a) 'g)",
        "(list 'ff (make-string 73 #\\a) 'g)", "(list (make-string 75 #\\a) 'b)",
        "(list 'f (list (make-string 70 #\\a)))",
        "(cons 'f (cons (make-string 40 #\\a) (make-string 40 #\\b)))",
        "(vector 1 2 3 (make-string 80 #\\a))", "(list (vector 1 2 3 (make-string 80 #\\a)))",
        "(list 'f (list 'quote (list (make-string 40 #\\a) (make-string 40 #\\b))))",
        "'(let ((aaaaaaaaaaaaaaaa 1111111111111) (bbbbbbbbbbbbbbbbbbbbbb 2222222222222) (cccccccccccccccccc 33333333333333)) x)",
        "'(let loop ((aaaaaaaaaaaaaaaa 1111111111111) (bbbbbbbbbbbbbbbbbbbbbb 2222222222222) (cccccccccccccccccc 33333333333333)) x)",
        "'(let loop ((aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1111111111111111111111111111111111111) (bbbbbbbbbbbbbbbbbbbbbb 2222222222222) (cccccccccccccccccc 33333333333333)) x)",
        "'(case (aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa x) ((a) 1) (else 2))",
        "'(define (aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbb cccccccccccccccccccccccccc) 1)",
        "''(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)",
        "''(aaaaaaaaaaaaaa (if a b c) cccccccccccccccccccc ddddddddddddddd eeeeeeeeeeeeeeeeeeeeeeeeee)",
        "(vector (make-string 40 #\\a) 1 2 3 (make-string 40 #\\b))",
        "(list 'a (list 'b) (list 'c (list 'd (list 'e (list 'f (make-string 60 #\\x))))))",
        "(vector 'a (vector 'b) (list 'c (list 'd (list 'e (list 'f (make-string 60 #\\x))))))",
    ]
    probes.extend("(call-with-output-string (lambda (port) (pp %s port)))" % case
                  for case in pp_cases)
    probes.extend([
        "(call-with-output-string (lambda (port) (pp '(if a b c) port #f)))",
        "(call-with-output-string (lambda (port) (pp '(1 2 3 'a) port #f)))",
        "(call-with-output-string (lambda (port) (pp '(aaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbb cccccccccccccccccccc ddddddddddddddd eeeeeeeeeeeeeeeeee) port #f)))",
        "(call-with-output-string (lambda (port) (pp '(if a b c) port #t 4)))",
        "(call-with-output-string (lambda (port) (parameterize ((current-output-port port)) (pp '(a b)))))",
        "(let () (define-record-type point (make-point x y) point? (x point-x) (y point-y)) (let ((s (call-with-output-string (lambda (port) (pp (make-point 1 '(a b)) port))))) (substring s (string-search-forward \"]\" s 0) (string-length s))))",
        "(pp '(a) 5)",
    ])
    return probes

# Standard library fast paths: two-list loops for map/for-each/fold/fold-left,
# inline pair tests in the single-list loops, C searches in the lset
# operations for eq?/eqv?/equal?, ASCII digit-value/char->digit, the
# string-builder, the sequence traversals, native string sorts and max/min.
PROBES.extend([
    "(let* ((seen '()) (result (%probe (lambda () (for-each (lambda (x) (set! seen (cons x seen))) '(1 2 . 3)))))) (list result seen))",
    "(fold + 0 '(1 . 2))",
    "(count odd? '(1 3 . 2))",
    "(let ((xs (list 1 2 3))) (for-each (lambda (x) (set-cdr! xs 'end)) xs))",
    "(let ((xs (list 1 2 3))) (fold (lambda (x acc) (set-cdr! xs 'end) (+ x acc)) 0 xs))",
    "(list (map + '(1 2 3) '(1 2)) (map + '(1 2) (circular-list 10)) (map + '(1 2) '(1 2 . tail)) (map + '(1 2 3) '(1 1 1) '(3 4 5 6)))",
    "(map + '(1 2) '(1 . tail))",
    "(let ((seen '())) (for-each (lambda (a b) (set! seen (cons (+ a b) seen))) '(0 1 2) (circular-list 1)) seen)",
    "(for-each + '(1 . tail) '(1 2))",
    "(list (fold cons* '() '(a b c) '(1 2 3)) (fold + 0 '(1 2) '(1 2 3)) (fold-left list '() '(a b) '(1 2 3)) (fold-right cons* '() '(a b) '(1 2 3) '(x y)))",
    "(fold + 0 '(1) '(1 . tail))",
    "(fold-left + 0 '(1) '(1 . tail))",
    "(list (any (lambda (a b) (and (> a b) a)) '(1 5 2) '(2 3 4)) (every < '(1 2) '(2 3) '(3 4)) (count < '(1 5 2) '(2 3 4)) (filter-map (lambda (a b) (and (odd? (+ a b)) (+ a b))) '(1 2 3) '(4 5 5)) (append-map list '(a b) '(1 2)))",
    "(let ((k #f) (results '())) (let ((r (map (lambda (a b) (if (= a 2) (call/cc (lambda (c) (set! k c) (* a b))) a)) '(1 2 3) '(1 1 1)))) (set! results (cons r results)) (if (= (length results) 1) (k 9)) results))",
    "(list (lset-intersection eqv? '(1 2 3 2 4) '(2 3) '(3 2 5)) (lset-difference eq? '(a b c d) '(b) '(c)) (lset-union eqv? '(1 2 3 4) '(5 1) '(4)) (lset-union equal? (list \"x\") (list \"y\" (string #\\x))) (lset-adjoin eqv? '(1 2 3) 2 3 4))",
    """(let* ((a (string->number "+nan.0")) (b (string->number "+nan.0"))
               (h (make-equal-hash-table)))
          (hash-table-set! h (list a) 'found)
          (list (equal? a a) (equal? a b) (equal? (vector a) (vector b))
                (equal? (list a) (list a)) (equal? 0.0 -0.0)
                (hash-table-ref/default h (list a) 'missing)
                (hash-table-ref/default h (list b) 'missing)
                (length (delete-duplicates (list a b a)))))""",
    """(let ((a (string->number "+nan.0")) (b (string->number "+nan.0"))
              (h (make-strong-eqv-hash-table)))
          (hash-table-set! h a 'found)
          (list (hash-table-ref/default h b 'missing)
                (length (delete-duplicates (list a b a) eqv?))))""",
    """(let ((a (iota 80)) (b (reverse (iota 80))) (c (iota 80 40)))
          (list (lset= eqv? a b a) (lset<= eqv? a b c)
                (length (lset-union eqv? a b c))
                (lset-intersection eqv? a b c) (lset-difference eqv? a c)
                (lset-xor eqv? a c)
                (call-with-values (lambda () (lset-diff+intersection eqv? a c)) list)))""",
    """(let* ((a (vector 1)) (b (vector 1)) (xs (list a b b a))
              (removed (cddr xs)) (kept (delete-duplicates! xs eq?)))
          (list (length kept) (eq? kept xs) (eq? (cadr kept) b) (null? (cdr removed))))""",
    """(let ((a (list 1)) (b (list 1)))
          (map (lambda (cmp)
                 (let ((xs (list a b a #f #f)))
                   (list (length (delete-duplicates xs cmp))
                         (length (lset-intersection cmp xs (list b)))
                         (length (lset-difference cmp xs (list b))))))
               (list eq? eqv? equal?)))""",
    r"""(let* ((s (make-string 4096 #\x)) (a (string-slice s 125 520))
                (b (string-slice a 2 10)) (v (string-slice (string-copy s) 100 110)))
           (string-set! b 1 #\λ)
           (string-set! s 130 #\界)
           (string-set! a 6 #\a)
           (list (substring s 127 132) (substring a 2 7) b v))""",
    """(let* ((cs (list->char-set (map integer->char (iota 256 128 2))))
              (lookup (lambda (n) (char-set-contains? cs (integer->char n)))))
          (map lookup '(127 128 129 256 257 637 638 639 640)))""",
    """(let* ((fields (map (lambda (i) (string->symbol (number->string i))) (iota 65)))
              (rt (make-record-type 'wide fields)) (mk (record-constructor rt (reverse fields)))
              (r (apply mk (iota 65))))
          (list ((record-accessor rt (car fields)) r)
                ((record-accessor rt (car (reverse fields))) r)))""",
    r"""(let* ((s (make-string 4096 #\λ)) (x (string-ref s 2000)) (y (string-ref s 3000)))
           (string-set! s 17 #\a)
           (string-set! s 3000 #\界)
           (list x y (string-ref s 17) (string-ref s 3000) (substring s 2999 3002)))""",
    "(list (lset= eq? '(a b) '(b a)) (lset<= eqv? '(1 2) '(2)) (lset<= equal? '(\"a\") '(\"b\" \"a\")))",
    "(list (lset-difference = '(1. 2. 3.) '(2 3)) (lset-intersection (lambda (a b) (> a b)) '(1 2 3) '(1)) (lset-adjoin (lambda (a b) (eq? a b)) '(a b) 'c 'a))",
    "(list (last '(1 2 3)) (last '(1 2 . 3)) (except-last-pair! (list 1 2 3)) (append! (list 1) '(2 . 3)) (dotted-list? '(1 . 2)) (dotted-list? '(1 2)) (dotted-list? (circular-list 1)))",
    "(map digit-value (list #\\0 #\\5 #\\9 #\\a #\\x (integer->char #x669) (integer->char #xFF13) (integer->char #x1D7D0)))",
    "(list (char->digit #\\7) (char->digit #\\8 8) (char->digit #\\f 16) (char->digit #\\F 16) (char->digit #\\Z 36) (char->digit #\\z 35) (char->digit #\\@ 36) (char->digit (integer->char #x669) 10))",
    "(let ((b (string-builder)) (s (string-copy \"cd\"))) (b #\\a) (b #\\b) (b s) (b \"\") (b #\\x) (b \"yz\") (string-set! s 0 #\\!) (let ((r (b))) (list r (b 'count) (string-length (b 'mutable)))))",
    "(list (string-map char-upcase \"abc\") (string-map (lambda (a b) (if (char<? a b) a b)) \"axe\" \"dd\") (vector-map + #(1 2 3) #(4 5)) (let ((seen '())) (vector-for-each (lambda (a b) (set! seen (cons (+ a b) seen))) #(0 1) #(1 2 3)) seen) (let ((seen '())) (string-for-each (lambda (a b) (set! seen (cons (list a b) seen))) \"ab\" \"xyz\") seen))",
    "(string-map (lambda (c) 1) \"ab\")",
    "(let* ((strings (map (lambda (i) (number->string (modulo (* i 7) 5))) (iota 40))) (sorted (sort strings string<?))) (list sorted (every eq? sorted (sort strings (lambda (a b) (string<? a b)))) (sort (list \"b\" \"c\" \"a\") string>?)))",
    "(let ((v (vector \"b\" \"c\" \"a\"))) (sort! v string<?) v)",
    "(sort (list \"b\" 1) string<?)",
    "(list (apply max (iota 1000)) (apply min (iota 1000)) (max 1 2 3 4 5.) (min 5 4 3 2 1.) (max 1/3 1/2 -1) (max (expt 10 29) 1e30 -inf.0) (max 1 +nan.0 +inf.0) (min 3 +nan.0 1/2))",
    "(max 1 2 'x 3)",
    "(let ((loop 3)) (list (let loop ((i loop) (acc '())) (if (= i 0) acc (loop (- i 1) (cons i acc)))) (let loop () 5)))",
    "(let loop ((i 0)) (if (< i 2) (loop)))",
])

# The printer: a pair whose cdr is a promise is written as a stream, {a b ...};
# multiple values kept as an object and uninterned symbols are written in
# brackets (hash numbers are cut off, since they differ); symbol names are
# barred exactly where MIT bars them.
PROBES.extend([
    "(write-to-string (stream 1 2))",
    "(let ((s (let loop ((n 0)) (cons-stream n (loop (+ n 1)))))) (stream-head s 3) (write-to-string s))",
    "(let ((s (stream 1 2))) (stream->list s) (write-to-string s))",
    "(let ((p (cons 1 (delay 2)))) (force (cdr p)) (write-to-string p))",
    "(write-to-string (cons 1 (make-promise 5)))",
    "(let ((s (cons-stream 1 (cons 2 3)))) (stream-cdr s) (write-to-string s))",
    "(write-to-string (cons 1 (make-promise (cons 2 (make-promise 3)))))",
    "(write-to-string (list 1 (cons-stream 2 3)))",
    "(write-to-string (vector (stream 1 2)))",
    "(write-to-string (cons (stream 1) 2))",
    "(write-to-string (cons (cons 1 (make-promise '())) (make-promise '())))",
    "(list (call-with-output-string (lambda (p) (display (cons-stream \"a\" '()) p))) (write-to-string (cons-stream \"a\" '())))",
    "(let ((s (cons-stream 1 2))) (set-car! s s) (write-to-string s))",
    "(let* ((v (vector 1)) (s (cons-stream v v))) (vector-set! v 0 s) (stream-cdr s) (write-to-string s))",
    "(let ((s (cons-stream 1 (cons-stream 2 '())))) (stream-cdr s) (list (write-to-string (list s s)) (call-with-output-string (lambda (p) (write-shared (list s s) p)))))",
    "(let ((s (cons-stream 2 3))) (call-with-output-string (lambda (p) (write-shared (list (cons 1 s) s) p))))",
    "(let ((s (stream 1 2))) (stream->list s) (call-with-output-string (lambda (p) (write-simple s p))))",
    "(list (string-head (write-to-string (list (values 1 2) 3)) 15) (string-head (write-to-string (vector (values))) 16))",
    "(let ((s (write-to-string (list (string->uninterned-symbol \"A b\"))))) (list (string-head s 21) (string-tail s (- (string-length s) 8))))",
    "(let ((s (call-with-output-string (lambda (p) (display (string->uninterned-symbol \"x\") p))))) (list (string-head s 20) (string-tail s (- (string-length s) 3))))",
    "(map (lambda (n) (write-to-string (string->symbol n))) '(\"a#\" \"a#b\" \"#a\" \"a[b\" \"a]b\" \"a{b\" \"a}b\" \"x\\x3000;y\" \"a\\xa0;b\" \"\\x1680;\" \"-1+\" \".a\" \"1+\" \"..\" \".\" \"\" \"+.a\" \"+1a\" \"+5x\" \"a.b\" \"+i\" \"-i\" \"+inf.0\" \"-nan.0\" \"+inf.0i\" \"+1/2\" \"-1/x\" \"-1e5\" \"+1e\" \"+1e+\" \"+1@2\" \"-1@x\" \"+1+2i\" \"+1-i\" \"-1i\" \"+i5\" \"+.5\" \"-1\" \"1e\" \"abc.\" \"@a\" \",@\" \"a|b\" \"-inf.0x\" \"+1.5.5\" \"+1_000\"))",
])


# CRLF and Hangul jamo form single graphemes in the padding helpers.
PROBES.extend([
    r'''((string-padder) "\ńx" 2)''',
    r'''(list ((string-padder) "a\r\nb" 3) ((string-padder) "a\r\nb" 2) ((string-padder) "가x" 2) ((string-padder) "각x" 2))''',
])

# Spacing marks with combining class zero are still part of a grapheme.
PROBES.extend([
    "((string-padder) \"কাx\" 2)",
])

# Delimiter predicates observe each input character once, even after runs.
PROBES.extend([
    "(let ((seen '())) (let ((parts ((string-splitter 'delimiter (lambda (c) (set! seen (cons c seen)) (char=? c #\\,))) \"a,,b,c\"))) (list parts (reverse seen))))",
])

# The splitter scans before invoking its copier, in reverse segment order.
PROBES.extend([
    "(let ((seen '())) (let ((parts ((string-splitter 'delimiter (lambda (c) (set! seen (cons (list 'p c) seen)) (char=? c #\\,)) 'copier (lambda (s a b) (set! seen (cons (list 'c a b) seen)) (substring s a b))) \"a,,b,c\"))) (list parts (reverse seen))))",
])

# The default trimmer shares storage; an explicit copy stays independent.
PROBES.extend([
    "(let* ((s (string-copy \" abc \")) (v ((string-trimmer) s)) (c ((string-trimmer 'copy? #t) s))) (string-set! v 0 #\\X) (list s v c))",
])

# Clipping a mutable string produces a shared view.
PROBES.extend([
    "(let* ((s (string-copy \"abc\")) (v ((string-padder) s 2))) (string-set! v 0 #\\X) (list s v))",
])

# Full string slices and default string utilities preserve the source object;
# explicit copies remain distinct.
PROBES.extend([
    "(let ((s (string-copy \"abc\"))) (list (eq? (string-slice s) s) (eq? (string-slice s 0 3) s) (eq? (substring s 0 3) s) (eq? ((string-trimmer) s) s) (eq? (car ((string-splitter 'delimiter #\\,) s)) s)))",
])

# File output ports are buffered: a reader opened on the file sees nothing
# until flush-output, and everything once the port is closed.
PROBES.extend([
    "(let* ((path (string-append \"/tmp/vesper-diff-buffer-\" (number->string (random 1000000000)) \".txt\")) (out (open-output-file path))) (write 'hello out) (newline out) (let* ((before (call-with-input-file path read-line)) (after (begin (flush-output out) (call-with-input-file path read-line)))) (write-string \"abc\" out) (write-char #\\space out) (display 42 out) (close-port out) (let ((all (call-with-input-file path (lambda (in) (read-string 100 in))))) (delete-file path) (list (eof-object? before) after all))))",
])

# Atoms written to a string port print as write and display print them.
PROBES.extend([
    "(call-with-output-string (lambda (p) (for-each (lambda (x) (write x p) (display \" \" p) (display x p) (display \" \" p)) (list 0 -7 (expt 2 62) 1.5 #\\a #\\space #\\newline #\\x3bb 'abc #t #f '())) (for-each (lambda (x) (write x p)) (list #\\x7f #\\x0 '|a b| (string->symbol \"\") (string->symbol \"1x\")))))",
])

# Hash-table equivalence must agree with eqv? for both equal and distinct
# numeric representations, including signed zero and compound numbers.
PROBES.extend([
    "(let ((check (lambda (a b) (let ((h (make-eqv-hash-table))) (hash-table-set! h a #t) (list (eqv? a b) (hash-table-exists? h b)))))) (list (check 1 1.0) (check -0.0 0.0) (check 1/2 (/ 1 2)) (check 1+2i (make-rectangular 1 2))))",
])

# Structure options exercise the same forms through both Vesper engines and
# MIT, including defaults in the definition environment rather than the
# constructor's argument scope.
PROBES.extend([
    "(let ((x 100)) (define-structure (ds-scope (keyword-constructor ds-key) (constructor ds-pos (x #!optional y))) (x 2) (y (+ x 3))) (list (ds-scope-y (ds-key 'x 5)) (ds-scope-y (ds-pos 4))))",
    "(let () (define-structure (ds-names (conc-name f/) (copier clone-ds)) x (y 3 read-only #t)) (let* ((a (make-ds-names 1 3)) (b (clone-ds a))) (set-f/x! b 7) (list (f/x a) (f/x b) (f/y b) (eq? a b))))",
    "(let () (define-structure (ds-rest (constructor ds-rest-make (x #!optional y #!rest tail))) (x 1) (y 9) tail) (list (ds-rest-y (ds-rest-make 1)) (ds-rest-tail (ds-rest-make 1 2 3 4))))",
    "(let () (define-structure (ds-descriptor (type-descriptor <ds-descriptor>)) x) (list (record-type? <ds-descriptor>) (ds-descriptor-x (make-ds-descriptor 5))))",
    "(let () (define-structure (ds-false (constructor false) (keyword-constructor ds-false-make) (predicate nil) (copier nil) (conc-name nil)) unique-slot) (unique-slot (ds-false-make 'unique-slot 8)))",
    "(eval '(define-structure (ds-conflict (constructor ds-build (x)) (constructor ds-build (y))) x y) (interaction-environment))",
    "(let () (define-structure (ds-duplicates keyword-constructor) x) (make-ds-duplicates 'x 1 'x 2))",
])

# Control and syntax: a handler returning from a non-continuable raise passes
# the original object outward; guard's normal return; fluid-let of the
# procedures its expansion would otherwise call; declare; parameters;
# 1D/2D tables, association-procedure, promises and within-continuation;
# record procedure names and wrong-type errors; define-structure's value.
PROBES.extend([
    "(guard (e (#t (list 'outer e))) (with-exception-handler (lambda (e) 'ignored) (lambda () (raise 'inner))))",
    '(guard (e (#t (list \'outer (condition/report-string e)))) (with-exception-handler (lambda (e) \'ignored) (lambda () (error "inner" 1))))',
    "(let ((log '())) (guard (e (#t (reverse (cons e log)))) (with-exception-handler (lambda (e) (set! log (cons 'h1 log))) (lambda () (with-exception-handler (lambda (e) (set! log (cons 'h2 log))) (lambda () (raise 'x)))))))",
    "(call-with-values (lambda () (guard (e (#t 0)) (values 1 2))) list)",
    "(fluid-let ((list (lambda args 'user))) ((case-lambda ((x) x) ((x y) (+ x y))) 2 3))",
    "(fluid-let ((cons (lambda args 'user))) ((case-lambda ((x) (cons x '())) ((x y) (+ x y))) 2 3))",
    "(fluid-let ((list (lambda args 'user))) (let-values (((x) (values 1)) ((y) (values 2))) (+ x y)))",
    "(fluid-let ((car (lambda args 'user))) (let () (define-values (x y) (values 1 2)) (+ x y)))",
    "(fluid-let ((apply (lambda args 'user))) (list (guard (e (#t e)) 'normal) (guard (e (#t e)) (raise 'caught)) (guard (e (#t (apply list (list e)))) (raise 'caught))))",
    "(let* ((a (fluid-let ((car cdr)) (car (list 1 2)))) (b (car (list 1 2))) (c (fluid-let ((set-car! 0) (cdr 1) (list 2)) (+ cdr list))) (d (cdr (list 1 2)))) (list a b c d))",
    "(let ((x 1) (k #f) (n 0) (log '())) (let ((v (fluid-let ((x 5)) (call/cc (lambda (c) (set! k c))) (set! x (+ x 1)) x))) (set! log (cons (list v x) log)) (set! n (+ n 1)) (if (< n 2) (k #f) (reverse log))))",
    "(let () (define (f x) (declare (integrate x)) (define y 2) (* x y)) (f 3))",
    "(let () (declare (integrate-operator g)) 5)",
    "(let ((p (make-parameter 1))) (p 5) (p))",
    "(let ((p (make-unsettable-parameter 1))) (p 5) (p))",
    "(let ((p (make-settable-parameter 1 (lambda (x) (* x 10))))) (p 5) (p))",
    "(let ((p (make-settable-parameter 1))) (parameterize ((p 2)) (p 3)) (p))",
    "(list (parameter? (make-parameter 1)) (parameter? car) (parameter? current-output-port) (parameter? (make-settable-parameter 1)) (parameter? 5))",
    "(let* ((p (make-parameter 1 (lambda (x) (* x 10)))) (inside (parameterize* (list (cons p 5)) (lambda () (p))))) (list inside (p)))",
    "(let* ((t (make-1d-table)) (_ (1d-table/put! t 'a 1)) (_ (1d-table/put! t 'b 2)) (_ (1d-table/put! t 'c 3)) (_ (1d-table/put! t 'a 4)) (al (1d-table/alist t)) (a (1d-table/get t 'a #f)) (z (1d-table/get t 'z 'none)) (l1 (1d-table/lookup t 'a (lambda (v) (list 'found v)) (lambda () 'nf))) (l2 (1d-table/lookup t 'q (lambda (v) (list 'found v)) (lambda () 'nf))) (_ (1d-table/remove! t 'a)) (g (1d-table/get t 'a 'gone)) (al2 (1d-table/alist t))) (list al a z l1 l2 g al2 (1d-table? t) (1d-table? '())))",
    "(let* ((t (make-1d-table)) (_ (1d-table/put! t 'a 1)) (_ (1d-table/put! t 'b 2)) (acc '())) (1d-table/for-each (lambda (k v) (set! acc (cons (list k v) acc))) t) acc)",
    "(let* ((_ (2d-put! 'dx 'dy 5)) (_ (2d-put! 'dx 'dz 6)) (_ (2d-put! 'dw 'dy 7)) (_ (2d-put! 'dx 'dq 9)) (a (2d-get 'dx 'dy)) (b (2d-get 'dx 'nope)) (c (2d-get-alist-x 'dx)) (d (2d-get-alist-y 'dy)) (_ (2d-remove! 'dx 'dy)) (e (2d-get 'dx 'dy)) (f (2d-get-alist-x 'dx)) (g (2d-get-alist-x 'dnone))) (list a b c d e f g))",
    "(let* ((a ((association-procedure eqv? car) 2 '((1 a) (2 b)))) (b ((association-procedure string=? cadr) \"b\" '((1 \"a\") (2 \"b\")))) (c ((association-procedure eqv? car) 9 '((1 a))))) (list a b c))",
    "(let* ((p (delay (+ 1 2))) (a (promise-forced? p)) (b (force p)) (c (promise-forced? p)) (d (promise-value p))) (list a b c d))",
    "(condition/report-string (call/cc (lambda (k) (with-exception-handler k (lambda () (promise-value 5))))))",
    "(promise-value (delay 1))",
    "(let* ((n 0) (p (make-unforced-promise (lambda () (set! n (+ n 1)) (delay (* n 10))))) (a (promise-forced? p)) (b (force p)) (c (force p))) (list a b c n))",
    "(+ 1 (call/cc (lambda (k) (within-continuation k (lambda () 10)))))",
    "(call-with-values (lambda () (call/cc (lambda (k) (within-continuation k (lambda () (values 1 2)))))) list)",
    "(let ((log '())) (dynamic-wind (lambda () (set! log (cons 'in log))) (lambda () (call/cc (lambda (k) (dynamic-wind (lambda () #f) (lambda () (within-continuation k (lambda () (set! log (cons 'thunk log)) 1))) (lambda () (set! log (cons 'out2 log))))))) (lambda () (set! log (cons 'out log)))) (reverse log))",
    "(let* ((a (int:->flonum 3)) (b (int:modulo -7 2)) (c (int:integer? 3)) (d (int:integer? 3.))) (list a b c d))",
    "(let () (define-record-type rp (make-rp x) rp? (x rp-x set-rp-x!)) (let* ((a (write-to-string rp-x)) (b (write-to-string set-rp-x!)) (c (string-search-forward \" rp-x]\" a 0)) (d (string-search-forward \" set-rp-x!]\" b 0))) (list (number? c) (number? d))))",
    "(let () (define-record-type rp (make-rp x) rp? (x rp-x)) (let ((e (call/cc (lambda (k) (with-exception-handler k (lambda () (rp-x 'a))))))) (string=? (condition/report-string e) (string-append \"The object a, passed as an argument to \" (write-to-string rp-x) \", is not the correct type.\"))))",
    "(map (lambda (form) (eval form system-global-environment)) '((define-structure ds-ship x y) (define-structure (ds-s1 (predicate nil)) x) (define-structure (ds-s4 (conc-name nil) (copier cp-ds-s4)) x) (define-structure (ds-s8 (constructor nil) (predicate nil) (copier nil)))))",
])

# MIT 12's hash-table API: SRFI 69 and SRFI 125 forms, equivalence-keyed
# constructors and string tables. Iteration order differs from MIT, so these
# compare sorted keys, and let* fixes the order of effects (MIT evaluates
# operands right to left).
HT_SORTED = "(lambda (t) (sort (hash-table->alist t) (lambda (a b) (< (car a) (car b)))))"
PROBES.extend([
    "(let ((t (alist->hash-table '((1 . 2) (3 . 4))))) (list (hash-table-fold t (lambda (k v acc) (+ k v acc)) 0) (hash-table-fold (lambda (k v acc) (+ k v acc)) 0 t)))",
    "(map (lambda (equiv) (hash-table? (make-hash-table equiv))) (list eq? eqv? equal? string=? string-ci=? int:=))",
    "(make-hash-table 'foo)",
    "(make-hash-table string=? #f)",
    "(let ((t (make-hash-table string=?))) (hash-table-set! t (string #\\a) 1) (list (hash-table-ref/default t \"a\" #f) (eq? (hash-table-equivalence-function t) string=?)))",
    "(let ((t (make-hash-table string-ci=? string-ci-hash))) (hash-table-set! t \"Ab\" 1) (list (hash-table-ref/default t \"aB\" #f) (hash-table-keys t)))",
    "(let* ((t (make-string-ci-hash-table)) (a (hash-table-set! t \"Ab\" 1)) (b (hash-table-set! t \"AB\" 2))) (list (hash-table-ref/default t \"aB\" #f) (hash-table-keys t) (eq? (hash-table-equivalence-function t) string-ci=?)))",
    "(let ((t (make-string-ci-hash-table))) (hash-table-set! t \"Straße\" 1) (hash-table-ref/default t \"STRASSE\" #f))",
    "(hash-table-set! (make-string-hash-table) 'a 1)",
    "(hash-table-ref/default (make-string-ci-hash-table) 1 #f)",
    "(list (hash-table-ref/default (alist->hash-table '((\"a\" . 1)) string=?) \"a\" #f) (hash-table-ref/default (alist->hash-table '((\"a\" . 1)) string=? string-hash) \"a\" #f))",
    "(map (lambda (make) (let ((e (hash-table-equivalence-function (make)))) (cond ((eq? e eq?) 'eq) ((eq? e eqv?) 'eqv) (else 'other)))) (list make-key-weak-eqv-hash-table make-key-weak-eq-hash-table make-datum-weak-eqv-hash-table make-datum-weak-eq-hash-table make-key-ephemeral-eqv-hash-table make-key-ephemeral-eq-hash-table make-symbol-hash-table))",
    "(hash-table? (make-key-weak-eqv-hash-table 10))",
    f"(let ((t (make-equal-hash-table))) (hash-table-set! t 1 2 3 4 5 6) ({HT_SORTED} t))",
    "(hash-table-set! (make-equal-hash-table) 1 2 3)",
    f"(let* ((t (make-equal-hash-table)) (a (hash-table-set! t 1 2 3 4)) (n (hash-table-delete! t 1 5 1))) (list n (hash-table-delete! t) ({HT_SORTED} t)))",
    f"(let* ((t (alist->hash-table '((1 . 2)))) (c (hash-table-copy t #t)) (a (hash-table-set! c 5 6))) (list ({HT_SORTED} c) ({HT_SORTED} t) (hash-table-mutable? c)))",
    "(hash-table-copy (make-equal-hash-table) #f)",
    "(hash-table-update! (make-equal-hash-table) 1 (lambda (x) x))",
    f"({HT_SORTED} (hash-table equal? 1 2 3 4))",
    f"({HT_SORTED} (hash-table-unfold (lambda (i) (> i 3)) (lambda (i) (values i (* i i))) (lambda (i) (+ i 1)) 0 eqv?))",
    "(hash-table-unfold (lambda (i) #t) values values 0 eqv? 'ignored)",
    "(let ((t (alist->hash-table '((1 . 2) (3 . 4))))) (list (hash-table-count (lambda (k v) (> k 2)) t) (call-with-values (lambda () (hash-table-entries (hash-table eqv? 1 2))) list)))",
    "(let* ((t (hash-table eqv? 1 2)) (popped (call-with-values (lambda () (hash-table-pop! t)) list))) (list popped (hash-table-size t)))",
    "(hash-table-pop! (make-equal-hash-table))",
    "(let ((e (hash-table-empty-copy (alist->hash-table '((1 . 2)) eqv?)))) (list (hash-table-size e) (eq? (hash-table-equivalence-function e) eqv?)))",
    "(let ((a (alist->hash-table '((1 . 10) (2 . 20))))) (list (hash-table-every (lambda (k v) (> v k)) a) (hash-table-every (lambda (k v) (> v 15)) a) (hash-table-every (lambda (k v) #f) (make-equal-hash-table))))",
    f"(let ((mk (lambda () (alist->hash-table '((1 . a) (2 . b))))) (other (alist->hash-table '((2 . x) (3 . y))))) (map {HT_SORTED} (list (hash-table-union! (mk) other) (hash-table-intersection! (mk) other) (hash-table-difference! (mk) other) (hash-table-xor! (mk) other))))",
    f"(let ((m (alist->hash-table '((1 . 10) (2 . 20))))) (hash-table-map! (lambda (k v) (+ k v)) m) ({HT_SORTED} m))",
    f"(let* ((t (make-equal-hash-table)) (a (hash-table/intern! t 1 (lambda () 'a))) (b (hash-table/intern! t 1 (lambda () 'b))) (found (hash-table/lookup t 1 list (lambda () 'missing))) (missing (hash-table/lookup t 9 list (lambda () 'missing))) (m1 (hash-table/modify! t 1 0 list)) (m2 (hash-table/modify! t 5 0 list))) (list a b found missing m1 m2 ({HT_SORTED} t)))",
    f"(let* ((t (make-equal-hash-table)) (r (%probe (lambda () (hash-table-set! t 1 2 3 4 5))))) (list r ({HT_SORTED} t)))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-set! (make-equal-hash-table) 1 2 3)))))",
    "(make-hash-table =)",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-delete! (make-string-hash-table) \"a\" \"b\" 'x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-ref/default (make-string-hash-table) 'x 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-contains? (make-string-ci-hash-table) 'x)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (hash-table-update!/default (make-string-ci-hash-table) 'x (lambda (v) v) 1)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:wrong-type-argument 5 'integer 'foo)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:wrong-type-argument 5 \"exact integer\" 'foo)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:wrong-type-argument 5 \"list\" #f)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:wrong-type-argument 5 #f \"foo\")))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:bad-range-argument 5 #f)))))",
    "(call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error:bad-range-argument 5 'foo)))))",
    "(error:wrong-type-argument 5 'foo)",
])

# load: a name that does not exist is retried with ".scm" appended, in both
# Vesper engines as in MIT; a wrong argument count to a control primitive is
# an error. procedure-arity agrees for each kind of procedure.
PROBES.extend([
    "(let* ((base (string-append \"/tmp/vesper-load-probe-\" (number->string (random 1000000000)))) (path (string-append base \".scm\"))) (call-with-output-file path (lambda (p) (write '(define load-probe-value 42) p) (write '(+ load-probe-value 1) p))) (let ((r (load base))) (delete-file path) r))",
    "(load \"/nonexistent/vesper-load-probe\")",
    "(list (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k 'apply)) (lambda () (apply car))))) (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k 'cwv)) (lambda () (call-with-values 1))))) (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k 'ie)) (lambda () (interaction-environment 1))))))",
    "(map procedure-arity (list car (lambda (a b) a) (lambda (a . r) a) (lambda r r)))",
    # A directory named like the file is not loaded; NAME.scm is.
    "(let* ((base (string-append \"/tmp/vesper-load-dir-probe-\" (number->string (random 1000000000)))) (path (string-append base \".scm\"))) (make-directory base) (call-with-output-file path (lambda (p) (write ''dir-probe p))) (let ((r (load base))) (delete-file path) (delete-directory base) r))",
    "(list (apply list) (apply (lambda () 7)) (procedure-arity apply))",
    "(list (procedure-arity (lambda (a #!optional b) a)) (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (let ((m (condition/report-string e))) (substring m (string-search-forward \"has been\" m 0) (string-length m))))) (lambda () ((lambda (a #!optional b) a)))))))",
])

# read takes back nesting as deep as write produces, and an error that
# unwinds with-output-to-string leaves the console as the current output.
PROBES.extend([
    "(let* ((d (let loop ((i 0) (acc '())) (if (= i 5000) acc (loop (+ i 1) (list acc))))) (s (call-with-output-string (lambda (p) (write d p))))) (list (string-length s) (equal? d (read (open-input-string s)))))",
    "(list (procedure? console-i/o-port) (output-port? (console-i/o-port)) (eq? (console-i/o-port) (current-output-port)))",
    "(list (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k 'caught)) (lambda () (with-output-to-string (lambda () (car 1))))))) (eq? (current-output-port) (console-i/o-port)))",
])

PROBES.extend(mit_library_probes())


def mit_error_text_probes():
    """MIT's wording for argument, arity and other errors.

    Each probe yields the condition's report string. An arity report names
    the procedure as MIT writes it - "#[compiled-procedure 17 ("list" #x10)
    #xbc car]" there, "#[compiled-procedure 17 ("car") car]" here - so only
    the text after the procedure is compared.
    """
    report = ("(call-with-current-continuation (lambda (k) "
              "(with-exception-handler (lambda (e) (k (condition/report-string e))) "
              "(lambda () {}))))")
    arity = ("(call-with-current-continuation (lambda (k) "
             "(with-exception-handler (lambda (e) (k (let ((s (condition/report-string e))) "
             "(substring s (string-search-forward \"] has been called\" s 0) "
             "(string-length s))))) (lambda () {}))))")
    errors = [
        # Improper lists: the tail is named, under the procedure called.
        "(for-each (lambda (x) x) '(1 2 . 3))",
        "(fold + 0 '(1 . 2))", "(fold-left + 0 '(1 . 2))",
        "(fold-right + 0 '(1 . 2))", "(reduce + 0 '(1 . 2))",
        "(reduce-left + 0 '(1 . 2))",
        "(any odd? 5)", "(every odd? 5)", "(any odd? '(2 . 3))",
        "(any odd? '(2 4) 5)", "(every odd? '(1 3) 5)",
        "(filter-map odd? '(1 . 2))", "(map list '(1 . 2))",
        "(map (lambda (x y) x) '(1 . 2) '(1 2))",
        "(count odd? '(1 . 2))", "(there-exists? '(2 . 3) odd?)",
        "(pair-for-each list '(1 . 2))", "(pair-fold cons 0 '(1 . 2))",
        "(null-list? 5)", "(null-list? 5 'foo)", "(null-list? 5 #f)",
        "(memq 'c '(a b . c))", "(member 1 '(2 . 3))",
        "(assq 'b '((a 1) b))", "(assv 1 '((2 . 3) . 4))",
        "(assoc 1 '((2 . 3) 5) =)", "(assoc 2.0 '((1 1) . 5) =)",
        "((member-procedure eq?) 1 '(2 . 3))",
        "(append '(1 2 . 3) '(4))", "(reverse '(1 . 2))",
        "(append-reverse '(1 . 2) '())", "(reverse! (cons 1 2))",
        "(append! (list 1) 5 (list 2))",
        "(filter odd? '(1 . 2))", "(remove odd? '(1 . 2))",
        "(delete 1 '(1 . 2))", "(delete! 1 (cons 1 2))",
        "(partition odd? '(1 . 2))", "(delete-duplicates '(1 . 2))",
        "(find odd? '(2 . 3))", "(find-tail odd? '(2 . 3))",
        "(list-index even? '(1 . 3))", "(length+ '(1 . 2))",
        "(alist-copy '((a . 1) 5))", "(del-assq 'a '((a . 1) 5))",
        "(del-assv 'a 5)", "(del-assq! 'a '((a . 1) . 2))",
        "(sort '(3 . 1) <)", "(lset-adjoin eq? '(1 . 2) 3)",
        "(apply + 1 2 3)", "(apply + 1 '(2 . 3))", "(apply + 5)",
        "(apply + (circular-list 1))",
        "(list->string '(#\\a 1))", "(list->string '(#\\a . 1))",
        "(vector->string (vector #\\a 1))",
        # A list that runs out fails in car or cdr, as MIT's take and drop do.
        "(take '(1 2) 5)", "(drop '(1 2) 5)", "(take-right '(1 2) 5)",
        "(drop-right '(1 2) 5)", "(list-head '(1 2) 5)",
        "(sublist '(1 2) 0 5)", "(sublist '(1 2 3) 2 1)",
        "(split-at '(1 2) 3)", "(take! (list 1 2) 3)",
        "(last '())", "(last 5)", "(except-last-pair 5)",
        # Negative string and list indices are the wrong type.
        '(string-ref "abc" -1)', '(substring "abc" 0 -1)',
        '(string-head "abc" -1)', '(make-string -1 #\\a)',
        '(string-copy "abc" -1)', '(string->list "abc" 0 -1)',
        '(string-pad-left "abc" -1)', "(make-list -1)", "(iota -1)",
        "(list-tabulate -1 list)", "(make-initialized-list -1 list)",
        "(take '(1 2) -1)", "(list-head '(1 2) -1)",
        "(sublist '(1 2 3) -1 2)", "(stream-head (stream 1 2) -1)",
        # Vectors, bytevectors and strings in range.
        "(vector-ref (vector 1) -1)", "(vector->list (vector 1 2) 1 3)",
        "(vector->list (vector 1 2) 2 1)",
        "(vector-fill! (make-vector 2) 0 1 3)",
        "(subvector->list (vector 1 2) 0 3)",
        "(subvector (vector 1 2 3 4) 1 9)", "(vector-head (vector 1 2) 5)",
        "(vector-tail 5 1)", "(vector-grow (vector 1 2) 1)",
        "(vector-append (vector 1) '(2))", "(vector-first (vector))",
        "(vector-copy (vector 1 2) 0 3)",
        "(bytevector 256)", "(make-bytevector 2 'a)",
        "(bytevector-u8-set! (bytevector 1) 0 256)",
        "(bytevector-fill! (bytevector 1) 256)",
        "(bytevector-copy (bytevector 1 2) 0 3)",
        "(bytevector-copy! (bytevector 1 2) 0 (bytevector 1 2 3))",
        "(utf8->string (bytevector 65) 0 3)",
        "(write-u8 256 (open-output-bytevector))",
        "(bytevector-u16le-ref (bytevector 1 2) 1)",
        "(bytevector-u32be-ref (bytevector 1 2 3) 0)",
        '(string-set! "abc" 0 #\\x)',
        '(string-copy! (make-string 1) 0 "ab")',
        '(string->vector "abc" 0 5)',
        '(string-search-forward "l" "hello" 10)',
        '(string-search-backward "l" "hello" -1)',
        '(string-search-forward "" "hello" 0)',
        '(string-search-all "l" "hello" 10)',
        '(string-find-next-char "abc" #\\a 5)',
        "(stream-head (stream 1 2) 5)", "(digit->char 11 10)",
        "(digit->char 1 40)", '(name->char "foo")',
        "(ucs-range->char-set 5 2)", "(integer->char 'a)",
        # MIT's error signallers and report strings.
        "(error:bad-range-argument 5 #f)", "(error:bad-range-argument 5 'foo)",
        "(error:wrong-type-argument 5 \"integer\" 'foo)",
        "(error:wrong-type-argument 5 \"list\" #f)",
        "(error:wrong-type-argument 5 #f #f)",
        "(error:wrong-type-argument 5 'x 'foo)",
        "(error:not-a list? 5 'foo)", "(error:not-a list? 5)",
        "(error:datum-out-of-range 5)", "(error:wrong-type-datum 5 \"integer\")",
        "(error:divide-by-zero '/ '(1 0))", "(guarantee integer? 'x #f)",
        "(error 'foo \"bar\")", "(error 42)", "(error '(a \"b\") 1)",
        "(error \"foo\" (error-irritant/noise \" bar\") 1)",
        "(error \"foo\" 1 (error-irritant/noise \"bar\") 2)",
        "(set! %differential-unbound-variable 2)",
        "(let ((x 1)) (set! %differential-unbound-variable x))",
        "(condition/report-string (ignore-errors (lambda () (error \"x\" 1))))",
        # Index fixnums, the index named, and MIT's order of checks.
        '(string-ref "abc" 10000000000000000000000)',
        "(make-string 10000000000000000000000)",
        "(make-list 10000000000000000000000)",
        "(utf8->string (bytevector 65) -1)",
        "(utf8->string (bytevector 65) 10000000000000000000000)",
        "(bytevector-u8-ref (bytevector 1) -1)",
        "(bytevector-u8-ref (bytevector 1) 'a)",
        "(bytevector-u8-set! (bytevector 1) 1 0)",
        "(bytevector-copy! (bytevector 1 2) 3 (bytevector 1 2 3) 0 0)",
        "(bytevector-copy! (bytevector 1 2) -1 (bytevector 1 2 3))",
        "(bytevector-copy! (bytevector 1 2) 'a (bytevector 1 2 3))",
        "(bytevector-copy! (bytevector 1 2) 2 (bytevector 1 2 3) 0 1)",
        "(write-bytevector (bytevector 1 2) (open-output-bytevector) 0 5)",
        "(write-bytevector (bytevector 1 2) (open-output-bytevector) -1)",
        "(read-bytevector! (make-bytevector 2) (open-input-bytevector (bytevector 1 2)) 0 5)",
        "(read-bytevector! (make-bytevector 2) (open-input-bytevector (bytevector 1 2)) -1)",
        "(read-bytevector! (make-bytevector 2) (open-input-bytevector (bytevector 1 2)) 2 1)",
        "(bytevector-u16le-ref (bytevector 1 2) 'a)",
        "(bytevector-u16le-ref (bytevector 1 2) 1.5)",
        "(bytevector-u16le-ref (bytevector 1 2) -1)",
        "(bytevector-u16le-set! (bytevector 1 2) 'a 1)",
        "(bytevector-u16le-set! (bytevector 1 2) 0 'b)",
        '(string-copy! "abc" 0 "x")', '(string-copy! "abc" 5 "x")',
        "((add-member-procedure eq?) 'a 5)",
        "((add-member-procedure eq?) 'a '(b . 5))",
        "(format-error-message 5 5 5)", "(write-char #\\a 5)",
        '(display "a" 5)', "(read-char 5)",
        '(write-string "abc" (open-output-string) 2 1)',
        '(write-string "abc" (open-output-string) -1)',
        '(write-string "abc" (open-output-string) 0 5)',
        # apply reports every argument it was spreading.
        "(let ((l (list 1 2))) (set-cdr! (cdr l) l) (apply + 1 l))",
        "(let ((l (list 1 2))) (set-cdr! (cdr l) l) (apply + 1 2 l))",
        # vector-copy! leaves its checks to subvector-move-left!, which
        # checks every type in order, then end, start and at, by position.
        "(vector-copy! (make-vector 2) 0 (vector 1 2 3))",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) 2 1)",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) 0 4)",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) 5 4)",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) -1)",
        "(vector-copy! (make-vector 5) -1 (vector 1 2 3))",
        "(vector-copy! (make-vector 5) 'a (vector 1 2 3))",
        "(vector-copy! 5 9 (vector 1 2 3) 7)",
        "(vector-copy! (make-vector 1) 9 (vector 1 2 3) 7)",
        "(vector-copy! (make-vector 5) 0 5)",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) 1.5)",
        "(vector-copy! (make-vector 5) 0 (vector 1 2 3) 100000000000000000000000)",
        "(subvector-move-left! (vector 1 2 3) 0 9 5 0)",
        "(subvector-move-left! (vector 1 2 3) 'a 9 (make-vector 5) 0)",
        "(subvector-move-left! (vector 1 2 3) 0 'a 5 'b)",
        "(subvector-move-left! (vector 1 2 3) 2 1 (make-vector 5) 'c)",
        "(subvector-move-left! (vector 1 2 3) 0 3 (make-vector 5) 3)",
        "(subvector-move-right! (vector 1 2 3) 0 3 (make-vector 2) 0)",
        "(subvector-move-right! (vector 1 2 3) 2 1 (make-vector 5) 0)",
        # string-fill! reports a bad or constant string from string-fill.
        '(string-fill! "abc" #\\x)', "(string-fill! (make-string 3) 5)",
        "(string-fill! 5 #\\a)", '(string-fill! "abc" #\\a 9)',
        '(string-pad-left "abc" 100000000000000000000000)',
        '(string-pad-right "abc" 100000000000000000000000)',
        # Ports of the wrong type, named as MIT names them.
        "(peek-char 5)", "(newline 5)", "(flush-output 'a)",
        '(close-port "s")', "(close-input-port 5)", "(close-output-port 5)",
    ]
    arities = [
        "(car)", "(car 1 2)", "(cons 1 2 3)", "(make-vector)",
        "(vector-ref (vector 1))", "(string-ref \"a\")", "(apply car '(1 2))",
        "(atan 1 2 3)", "(number->string 1 2 3)", "(memq 1)", "(eval)",
        "(-)", "(char<? #\\a)", "(string=? \"a\")", "(not)",
        "(newline 1 2 3)", "(display 1 2 3)", "(write-char #\\a 1 2)",
        "(write-u8 1 2 3)",
        # (apply f) is (f), as in MIT; apply itself needs a procedure.
        "(apply car)", "(apply)", "(call-with-values 1)",
    ]
    return ([report.format(e) for e in errors]
            + [arity.format(e) for e in arities]
            + [
                "(ignore-errors (lambda () 42))",
                # A dotted apply list is MIT's (error "apply: Improper
                # argument list" args): the arguments are an irritant.
                "(let ((e (call-with-current-continuation (lambda (k) (with-exception-handler k (lambda () (apply + 1 '(2 . 3)))))))) (list (error-object-message e) (error-object-irritants e) (condition/report-string e)))",
                "(condition? (ignore-errors (lambda () (car 1))))",
                "(call-with-output-string (lambda (port) (format-error-message 'msg '(1 \"s\") port)))",
                "(call-with-output-string (lambda (port) (format-error-message \"msg\" '(1 \"s\") port)))",
                "(list (delq 'a '(a b a c)) (delv 1 '(1 2 1 3)) (delq! 'a (list 'a 'b)) (delv! 1 (list 1 2)))",
                "((association-procedure eq? car) 'b '((a 1) (b 2)))",
                "((association-procedure string=? car) \"z\" '((\"a\" 1)))",
                "((delete-member-procedure list-deletor eq?) 'a '(a b a))",
                "((delete-association-procedure list-deletor eq? car) 'a '((a 1) (b 2) (a 3)))",
                "(list ((add-member-procedure eq?) 'b '(a b)) ((add-member-procedure eq?) 'c '(a b)))",
                "(list (reverse* '(1 2 3) '(4)) (cons-last! 3 (list 1 2)) (cons-last! 3 '()))",
                "(list (char-set-empty? (char-set)) (char-set-empty? (char-set #\\a)) (char-set-member? (char-set #\\a) #\\a))",
                "(list (bytevector-u16le-ref (bytevector 1 2) 0) (bytevector-u16be-ref (bytevector 1 2) 0) (bytevector-u32le-ref (bytevector 1 2 3 4) 0) (bytevector-u32be-ref (bytevector 1 2 3 4) 0))",
                "(let ((b (make-bytevector 6 0))) (bytevector-u16le-set! b 0 513) (bytevector-u32be-set! b 2 67305985) b)",
                "(burst-string \"a b\\tc\" char-whitespace? #f)",
                "(list (lset-xor eq? '(a b) '(b c)) (lset-xor eq? '(a b) '(b c) '(c e)) (lset-xor eq? '(a b c d e) '(a e i o u)))",
            ])


PROBES.extend(mit_error_text_probes())


def exact_zero_product_probes():
    """Check exactness and non-finite components across factor orderings."""
    values = (
        "0", "1", "1.0", "-1.0", "+inf.0", "+nan.0",
        "(make-rectangular 1.0 +inf.0)",
        "(make-rectangular +inf.0 1.0)",
        "(make-rectangular 0 +inf.0)",
        "(make-rectangular 1.0 +nan.0)",
    )
    probes = []
    for factors in itertools.product(values, repeat=3):
        if "0" not in factors:
            continue
        product = " ".join(factors)
        probes.append(
            f"(let* ((z (* {product})) (a (real-part z)) (b (imag-part z))) "
            "(list (exact? a) (nan? a) (infinite? a) "
            "(exact? b) (nan? b) (infinite? b)))")
    return probes


PROBES.extend(exact_zero_product_probes())


def complex_component_probe(expression):
    """Observe component exactness and signed zero, ignoring NaN sign."""
    return (f"(let* ((z {expression}) (r (real-part z)) (i (imag-part z))) "
            "(list (exact? r) (nan? r) (infinite? r) "
            "(and (inexact? r) (zero? r) (negative? (/ 1.0 r))) "
            "(exact? i) (nan? i) (infinite? i) "
            "(and (inexact? i) (zero? i) (negative? (/ 1.0 i)))))")


def complex_addition_probes():
    """Exercise addition and subtraction across complex component types."""
    reals = ("0", "1.0", "+inf.0")
    imags = ("0", "0.0", "-0.0", "+nan.0")
    probes = []
    for op, ar, ai, br, bi in itertools.product(("+", "-"), reals, imags,
                                                  reals, imags):
        expression = (f"({op} (make-rectangular {ar} {ai}) "
                      f"(make-rectangular {br} {bi}))")
        probes.append(complex_component_probe(expression))
    return probes


PROBES.extend(complex_addition_probes())


def pure_imaginary_division_probes():
    """Check component exactness and special values for division by di."""
    numerators = ("0", "0.0", "-0.0", "1", "1.0", "-1.0", "+inf.0", "+nan.0")
    divisors = ("0.0", "-0.0", "1", "1.0", "-1.0", "+inf.0", "+nan.0")
    probes = []
    for real, imag, divisor in itertools.product(numerators, numerators, divisors):
        expression = (f"(/ (make-rectangular {real} {imag}) "
                      f"(make-rectangular 0 {divisor}))")
        probes.append(complex_component_probe(expression))
    return probes


PROBES.extend(pure_imaginary_division_probes())


def scalar_complex_product_probes():
    """Exercise both operand orders for scalar and complex multiplication."""
    values = ("0", "0.0", "-0.0", "1", "+inf.0", "+nan.0")
    probes = []
    for scalar, real, imag in itertools.product(values, repeat=3):
        complex_value = f"(make-rectangular {real} {imag})"
        for left, right in ((scalar, complex_value), (complex_value, scalar)):
            probes.append(complex_component_probe(f"(* {left} {right})"))
    return probes


PROBES.extend(scalar_complex_product_probes())


def complex_scalar_division_probes():
    """Exercise exactness and non-finite values when dividing by a real."""
    values = ("0", "0.0", "-0.0", "1", "+inf.0", "+nan.0")
    return [complex_component_probe(
                f"(/ (make-rectangular {real} {imag}) {divisor})")
            for real, imag, divisor in itertools.product(values, repeat=3)]


PROBES.extend(complex_scalar_division_probes())


# Probes where vesper deliberately differs from MIT. Keep this list short and
# justified; each entry is (probe, reason).
EXPECTED_DEVIATIONS = {
    # Vesper short-circuits before inspecting the dotted tail. MIT validates
    # the full input first; dotted lists are outside SRFI-1's input contract.
    "(any odd? (list-copy '(1 . tail)))":
        "Vesper returns the first true result without inspecting the tail",
    "(every even? (list-copy '(1 . tail)))":
        "Vesper returns the first false result without inspecting the tail",
    # MIT's vector-copy! copies backwards, which corrupts this overlap. R7RS
    # requires the result to be as if the source were copied first.
    "(let ((v (vector 1 2 3 4 5))) (vector-copy! v 0 v 2 5) v)":
        "MIT copies overlapping ranges backwards; R7RS requires copy-first semantics",
}


LITERAL = r'#\\(?:[^\s()]+|.)|"(?:\\.|[^"\\])*"|\|(?:\\.|[^|\\])*\|'
DATUM_TOKEN = re.compile(LITERAL + r'|[()]|\s+|[^()\s]+')
NUMERIC_START = re.compile(
    r'^[+-]?(?:[0-9]|\.[0-9])|^[+-](?:inf\.0|nan\.0|i$)', re.IGNORECASE)


def normalize_number(text):
    text = text.lower()
    # MIT writes .5 and 1. where vesper writes 0.5 and 1.0
    text = re.sub(r"(?<![0-9a-zA-Z_.])(-?)\.([0-9])", r"\g<1>0.\g<2>", text)
    text = re.sub(r"([0-9])\.(?![0-9])", r"\g<1>.0", text)
    # exponent shape: 1e+21 / 1e-07 vs 1e21 / 1e-7
    text = re.sub(r"e\+?(-?)0*(\d)", r"e\g<1>\g<2>", text)
    # Only an exact zero real part disappears. Inexact zeros carry
    # information about the type and the side of a complex branch cut.
    return re.sub(r"^0(?=[+-].*i$)", "", text)


def normalize(text):
    """Normalize number spelling while preserving literal data and symbols."""
    return "".join(normalize_number(token) if NUMERIC_START.match(token) else token
                   for token in DATUM_TOKEN.findall(text.strip()))


NUMBER = re.compile(r"-?(?:\d+\.\d+(?:e-?\d+)?|\d+e-?\d+)")


def equivalent(a, b):
    """Equal after normalization, allowing last-ULP drift in inexact numbers.

    Vesper and MIT reach the same inexact value by different routes (asin/acos
    via the complex logarithm, say), so results can differ in the final digit.
    Compare the non-numeric skeleton exactly and the floats with a relative
    tolerance.
    """
    if a == b:
        return True
    left = DATUM_TOKEN.findall(a)
    right = DATUM_TOKEN.findall(b)
    if len(left) != len(right):
        return False
    for first, second in zip(left, right):
        if first == second:
            continue
        if not (NUMERIC_START.match(first) and NUMERIC_START.match(second)):
            return False
        if NUMBER.sub("#", first) != NUMBER.sub("#", second):
            return False
        for x, y in zip(NUMBER.findall(first), NUMBER.findall(second)):
            x, y = float(x), float(y)
            if x == y == 0 and math.copysign(1, x) != math.copysign(1, y):
                return False
            if not math.isclose(x, y, rel_tol=1e-12, abs_tol=0):
                return False
    return True


def build_source(probes):
    """One program that prints one line per probe.

    Running every probe in a single process keeps this usable inside
    `make test-all`: mit-scheme takes about a second to start, so a process
    per probe per implementation costs minutes. %probe contains errors, so one
    failing probe cannot swallow the ones after it.
    """
    body = "".join("(%%emit (lambda () %s))\n" % probe for probe in probes)
    return PRELUDE + body


# Whole programs, for what a probe cannot do in its shared top level: each
# runs on its own, printing one line per %emit, in all three systems - once
# loaded as a file and once typed into the REPL. A core
# keyword redefined at top level reaches code written afterwards, and a user
# macro defined before (it shares the frame), but not procedures written
# before nor the standard library's macros.
PROGRAMS = [
    # MIT source files start with a declaration; fluid-let of car must leave
    # car intact afterwards (it used to hang the error handler).
    """(declare (usual-integrations))
(define (twice x) (declare (integrate x)) (* x 2))
(%emit (lambda () (twice 3)))
(%emit (lambda () (fluid-let ((car cdr)) (car (list 1 2)))))
(%emit (lambda () (car (list 1 2))))
""",
    """(define (g x) (if x 1 2))
(define-syntax m (syntax-rules () ((_ x) (if x 1 2))))
(define if list)
(%emit (lambda () (g #t)))
(%emit (lambda () (m #t)))
(%emit (lambda () (if 1 2 3)))
(%emit (lambda () (when #t 7)))
(%emit (lambda () (map (lambda (x) (* x x)) '(1 2 3))))
(%emit (lambda () (call-with-output-string (lambda (p) (display 42 p)))))
""",
    """(define (if a b c) (list a b c))
(%emit (lambda () (if 1 2 3)))
(%emit (lambda () (map (lambda (x) (+ x 1)) '(1 2 3))))
(%emit (lambda () (assq 'b '((a 1) (b 2)))))
(%emit (lambda () (call-with-output-string (lambda (p) (write 'ok p)))))
""",
    """(define if 5)
(%emit (lambda () (if #t 1 2)))
(%emit (lambda () (call-with-output-string (lambda (p) (write 'still-printing p)))))
(%emit (lambda () (unless #f 'unless-works)))
""",
    # The stdlib's case keeps matching its else and => literals after a
    # top-level definition of those names (a binding comparison, as in MIT).
    """(define else #f)
(%emit (lambda () (case 3 ((1) 'a) (else 'b))))
(define => #f)
(%emit (lambda () (case 2 ((2) => (lambda (x) (* x 3))) (else 0))))
""",
    # Top-level procedural macros: a transformer calling a helper defined
    # after the macro, hygiene against a global of the renamed name, and an
    # sc macro whose output is closed in the macro environment.
    """(define-syntax pm-m (er-macro-transformer (lambda (f r c) (pm-helper (cadr f)))))
(define (pm-helper x) (list 'quote (list 'helped x)))
(%emit (lambda () (pm-m 1)))
(define-syntax pm-swap! (er-macro-transformer (lambda (f r c) `(,(r 'let) ((,(r 'tmp) ,(cadr f))) (,(r 'set!) ,(cadr f) ,(caddr f)) (,(r 'set!) ,(caddr f) ,(r 'tmp))))))
(define tmp 1)
(define pm-y 2)
(pm-swap! tmp pm-y)
(%emit (lambda () (list tmp pm-y)))
(define pm-x 'global)
(define-syntax pm-sc (sc-macro-transformer (lambda (f e) 'pm-x)))
(define-syntax pm-rsc (rsc-macro-transformer (lambda (f e) 'pm-x)))
(%emit (lambda () (let ((pm-x 'local)) (list (pm-sc) (pm-rsc)))))
(define-syntax pm-loop-until
  (sc-macro-transformer
   (lambda (exp env)
     (let ((id (cadr exp)) (init (caddr exp)) (test (cadddr exp))
           (return (cadddr (cdr exp))) (step (cadddr (cddr exp)))
           (close (lambda (exp free) (make-syntactic-closure env free exp))))
       `(letrec ((loop (lambda (,id) (if ,(close test (list id)) ,(close return (list id)) (loop ,(close step (list id)))))))
          (loop ,(close init '())))))))
(%emit (lambda () (let ((loop 5)) (pm-loop-until i 0 (> i 10) (* i loop) (+ i 1)))))
""",
    # User code runs in user-initial-environment, a child of
    # system-global-environment: a user define of a name the standard library
    # uses shadows it for user code only.
    """(define (filter seq pred) (cond ((null? seq) '()) ((pred (car seq)) (cons (car seq) (filter (cdr seq) pred))) (else (filter (cdr seq) pred))))
(define (any x) x) (define (every x) x)
(%emit (lambda () (list (delete 3 '(1 3 4)) (del-assq 'a '((a . 1) (b . 2))) (lset-union eq? '(a) '(b)))))
(define saved-car car)
(define (car x) 'mine)
(%emit (lambda () (list (car '(1 2)) (assq 'b '((a 1) (b 2))) (list-tail '(1 2 3) 1) (map cadr '((1 2) (3 4))))))
(set! car saved-car)
(define *current-exception-handler* (lambda (e) 'hijacked))
(%emit (lambda () (call-with-current-continuation (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e))) (lambda () (error "boom:" 1)))))))
(define (not x) 'user-not)
(%emit (lambda () (vector-map + #(1 2) #(10 20))))
(define (not x) (if x #f #t))
(%emit (lambda () (call-with-output-string (lambda (p) (write 'ok p)))))
""",
    """(%emit (lambda () (list (eq? user-initial-environment (interaction-environment)) (eq? user-initial-environment system-global-environment) (eq? system-global-environment (interaction-environment)))))
(define user-only 5)
(%emit (lambda () (eval 'user-only system-global-environment)))
(eval '(define sys-y 42) system-global-environment)
(%emit (lambda () sys-y))
(define sys-y 'mine)
(%emit (lambda () (list sys-y (eval 'sys-y system-global-environment))))
(define saved-ca char-ascii?)
(set! char-ascii? (lambda (c) 'set-ca))
(%emit (lambda () (list (char-ascii? #\\a) (eval '(char-ascii? #\\a) system-global-environment))))
(set! char-ascii? saved-ca)
(define (list-index . args) 'user-list-index)
(set! list-index (lambda args 'user-set))
(%emit (lambda () (list (list-index 1) (eval '(list-index even? '(1 2)) system-global-environment))))
(define else #f)
(%emit (lambda () (list (case 3 ((1) 'a) (else 'b)) (cond (#f 'a) (else 'b)) (guard (e (else 'caught)) (raise 'x)))))
(%emit (lambda () (let ((else #f)) (cond (#f 'a) (else 'b)))))
(define pm-g 'global)
(define-syntax pm-ref (er-macro-transformer (lambda (f r c) (r 'pm-g))))
(define-syntax pm-sc (sc-macro-transformer (lambda (f e) 'pm-g)))
(%emit (lambda () (let ((pm-g 'local)) (list (pm-ref) (pm-sc)))))
""",
    # A user macro's free names are the user environment's variables: a
    # stdlib binding they reach when the macro is defined gives way to a
    # later top-level user define, while a use-site local still cannot
    # capture them. A system macro's literal that nothing there binds still
    # matches after the user defines it at top level, but not a local one.
    """(define-syntax um-car (syntax-rules () ((_ x) (car x))))
(define (um-use) (um-car '(1 2)))
(%emit (lambda () (list (um-car '(1 2)) (um-use))))
(define saved-car car)
(define (car x) 'mine)
(%emit (lambda () (list (um-car '(1 2)) (um-use) (let ((car cdr)) (um-car '(1 2))))))
(set! car saved-car)
(define-syntax um-add1 (syntax-rules () ((_ x) (+ x 1))))
(define (+ a b) (- a b))
(%emit (lambda () (um-add1 5)))
(define-syntax um-keep (syntax-rules () ((_ s p) (filter s p))))
(define (filter seq pred) (cond ((null? seq) '()) ((pred (car seq)) (cons (car seq) (filter (cdr seq) pred))) (else (filter (cdr seq) pred))))
(%emit (lambda () (um-keep '(1 2 3 4) even?)))
(define-syntax um-check (syntax-rules () ((_ e) (if e 'ok (error "check failed")))))
(define (error . args) 'user-error)
(%emit (lambda () (um-check #f)))
(define (um-inner) (define-syntax m (syntax-rules () ((_ x) (cddr x)))) (m '(1 2 3)))
(%emit (lambda () (um-inner)))
(define (cddr x) 'my-cddr)
(%emit (lambda () (um-inner)))
(eval '(define-syntax um-sysm (syntax-rules (um-lit) ((_ um-lit) 'matched) ((_ x) 'nope))) system-global-environment)
(%emit (lambda () (eval '(um-sysm um-lit) user-initial-environment)))
(define um-lit 1)
(%emit (lambda () (list (eval '(um-sysm um-lit) user-initial-environment) (eval '(let ((um-lit 2)) (um-sysm um-lit)) user-initial-environment))))
""",
    # MIT compiles its runtime with its primitives integrated: neither a
    # user define nor a user set! of car, null?, not, cdr ... reaches map,
    # for-each, length or filter, while a set! reaches user code and code
    # evaluated in system-global-environment. One program per reproducer, at
    # top level, as a script or REPL user would write it. MIT's own printer
    # and REPL rely on car and cdr, so the set! programs restore them before
    # anything is reported.
    """(define (car x) 'mine)
(for-each display '(1 2 3))
(newline)
(%emit (lambda () (car '(1))))
""",
    """(define (null? x) #f)
(%emit (lambda () (length (list 1 2))))
""",
    """(define (not x) 1)
(%emit (lambda () (filter odd? '(1 2 3))))
""",
    """(define saved-car car)
(set! car (lambda (x) 'z))
(for-each display (list 1 2))
(define r (list (car '(1)) (eval '(car '(2)) system-global-environment) (map (lambda (x) x) '(1 2)) (length '(1 2 3)) (assq 'b '((a 1) (b 2))) (list-tail '(1 2 3) 2) (vector->list (vector-map (lambda (x) x) #(1 2))) (apply + '(1 2)) (filter odd? '(1 2 3)) (reduce + 0 '(1 2 3)) (fold-left cons '() '(1 2)) (string-pad-left "a" 2) (append '(1) '(2)) (last-pair '(1 2)) (delete 1 '(1 2)) (sort '(3 1 2) <)))
(set! car saved-car)
(newline)
(%emit (lambda () r))
""",
    """(define saved-cdr cdr)
(define saved-not not)
(define saved-vector-ref vector-ref)
(set! cdr (lambda (x) '()))
(set! not (lambda (x) 1))
(set! vector-ref (lambda (v i) 'vr))
(define r (list (cdr '(1 2)) (not #t) (vector-ref #(1) 0) (eval '(cdr '(1 2)) system-global-environment) (map (lambda (x) (* x 2)) '(1 2 3)) (length '(1 2 3)) (filter odd? '(1 2 3)) (assv 2 '((1 . a) (2 . b))) (list-tail '(1 2 3) 2) (vector->list (vector-map (lambda (x) x) #(1 2))) (reverse '(1 2 3)) (append '(1 2) '(3)) (delete 2 '(1 2 3)) (last-pair '(1 2 3)) (list-index even? '(1 3 4)) (string-search-forward "b" "abc" 0)))
(set! cdr saved-cdr)
(set! not saved-not)
(set! vector-ref saved-vector-ref)
(%emit (lambda () r))
""",
    # The runtime's own macros are integrated too: a user set! of not does
    # not reach the unless in dynamic-wind's unwinding, nor one of memv the
    # case in access-condition, record-constructor and pp.
    """(define-record-type point (make-point x y) point? (x point-x) (y point-y))
(define saved-not not)
(define saved-memv memv)
(define out '())
(set! not (lambda (x) x))
(set! memv (lambda (k l) #f))
(define r (list (call/cc (lambda (k) (dynamic-wind (lambda () (set! out (cons 'in out))) (lambda () (k 'esc)) (lambda () (set! out (cons 'out out)))))) (call/cc (lambda (k) (with-exception-handler (lambda (e) (k (access-condition e 'message))) (lambda () (error "boom" 1))))) (point-y ((record-constructor point) 1 2)) (with-output-to-string (lambda () (pp ''a)))))
(set! not saved-not)
(set! memv saved-memv)
(%emit (lambda () (list (reverse out) r)))
(%emit (lambda () (call/cc (lambda (k) (with-exception-handler (lambda (c) (k (condition/report-string c))) (lambda () (set! never-bound-xyz 1)))))))
""",
]


def run_scheme(argv_for, source, timeout=600, repl=False):
    """Run source as a file, or with repl=True typed into the REPL.

    In the REPL each form is read and evaluated in turn in the user's
    environment, where the file path loads the whole file: both have to agree
    with MIT. A REPL transcript's value reports (";Value: ...") and the blank
    lines around them are not part of the result.
    """
    handle, path = tempfile.mkstemp(suffix=".scm")
    try:
        with os.fdopen(handle, "w") as f:
            f.write(source)
        try:
            # stdin must be closed: mit-scheme drops into its REPL after
            # --load and would otherwise wait on an inherited stdin forever.
            with open(path) if repl else contextlib.nullcontext() as stdin:
                done = subprocess.run(argv_for(None if repl else path),
                                      capture_output=True, text=True,
                                      timeout=timeout,
                                      stdin=stdin if repl
                                      else subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            raise RuntimeError(f"timed out after {timeout}s") from None
        if done.returncode != 0:
            detail = done.stderr.strip()
            raise RuntimeError(
                f"exited with status {done.returncode}"
                + (f"\n{detail}" if detail else ""))
        out = done.stdout
        # vesper's --interpreter banner is not part of the result
        return "\n".join(line for line in out.split("\n")
                         if not line.startswith("; CPS interpreter")
                         and not (repl and (not line or line.startswith(";"))))
    finally:
        os.unlink(path)


def main():
    mit = shutil.which("mit-scheme")
    if not mit:
        print("SKIP: mit-scheme not installed; differential probes not run")
        return 0
    if not os.path.exists(VESPER):
        print("FAIL: %s not built" % VESPER)
        return 1

    source = build_source(PROBES)
    engines = [
        ("vm", lambda path: [VESPER, path]),
        ("cps", lambda path: [VESPER, "--interpreter", path]),
        ("mit", lambda path: [mit, "--quiet", "--load", path, "--eval", "(exit)"]),
    ]

    results = {}
    for name, argv_for in engines:
        try:
            output = run_scheme(argv_for, source)
        except (OSError, RuntimeError) as error:
            print(f"FAIL: {name}: {error}")
            return 1
        lines = [normalize(line) for line in output.splitlines()]
        if len(lines) != len(PROBES):
            print("FAIL: %s produced %d result lines for %d probes"
                  % (name, len(lines), len(PROBES)))
            if len(lines) < len(PROBES):
                print("      stopped at probe: %s" % PROBES[len(lines)])
            return 1
        results[name] = lines

    failures = []
    deviations = 0
    for i, probe in enumerate(PROBES):
        vm, cps, ref = results["vm"][i], results["cps"][i], results["mit"][i]
        if not equivalent(vm, cps):
            failures.append((probe, "VM and CPS interpreter disagree", vm, cps, ref))
            continue
        if probe in EXPECTED_DEVIATIONS:
            if equivalent(vm, ref):
                failures.append((probe, "listed as an expected deviation but "
                                 "now agrees with MIT", vm, cps, ref))
            else:
                deviations += 1
        elif not equivalent(vm, ref):
            failures.append((probe, "vesper and MIT disagree", vm, cps, ref))

    repl_engines = [
        ("vm", lambda _: [VESPER]),
        ("cps", lambda _: [VESPER, "--interpreter"]),
        ("mit", lambda _: [mit, "--quiet"]),
    ]
    for program, repl in itertools.product(PROGRAMS, (False, True)):
        outputs = {}
        for name, argv_for in repl_engines if repl else engines:
            try:
                # A program that loops forever is the failure this catches.
                outputs[name] = run_scheme(argv_for, PRELUDE + program,
                                           timeout=60, repl=repl)
            except (OSError, RuntimeError) as error:
                outputs[name] = f"<{error}>"
        vm, cps, ref = (normalize(outputs[n]) for n in ("vm", "cps", "mit"))
        label = ("[repl] " if repl else "") + program.strip().replace("\n", " ")
        if not equivalent(vm, cps):
            failures.append((label, "VM and CPS interpreter disagree", vm, cps, ref))
        elif not equivalent(vm, ref):
            failures.append((label, "vesper and MIT disagree", vm, cps, ref))

    for probe, why, vm, cps, ref in failures:
        print("FAIL: %s" % probe)
        print("      %s" % why)
        print("      vm  : %s" % vm)
        print("      cps : %s" % cps)
        print("      mit : %s" % ref)
    # An entry that matches no probe exempts nothing and hides a typo.
    unused = [probe for probe in EXPECTED_DEVIATIONS if probe not in PROBES]
    for probe in unused:
        print("FAIL: expected deviation is not a probe: %s" % probe)

    print("%d probes, %d programs (as files and at the REPL), %d failures "
          "(%d expected deviations skipped)"
          % (len(PROBES), len(PROGRAMS), len(failures) + len(unused), deviations))
    return 1 if failures or unused else 0


if __name__ == "__main__":
    sys.exit(main())
