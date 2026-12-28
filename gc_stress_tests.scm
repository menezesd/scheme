;;; Workload for `make test-gcstress`.
;;;
;;; Run with VESPER_GC_STRESS=N, which forces a minor collection every N
;;; allocations instead of waiting for the 256K-cell nursery to fill. The
;;; point is not the assertions below - it is that loading the stdlib and
;;; exercising the compiler at all is enough to catch a cell reference that
;;; was held across a collection without being rooted.
;;;
;;; Keep this file small. Every collection copies the live set, so a stress
;;; run is orders of magnitude slower than a normal one.

(define failures 0)

(define (check name expected actual)
  (if (equal? expected actual)
      (begin (display "  PASS: ") (display name) (newline))
      (begin
        (set! failures (+ failures 1))
        (display "  FAIL: ") (display name)
        (display " - expected ") (write expected)
        (display " got ") (write actual) (newline))))

(check "a saved operator survives collection and reassignment of its source"
       '(42 38)
       (let* ((op +)
              (saved op)
              (first (saved 40 (begin (set! op -) (gc-flip) 2))))
         (list first (op 40 2))))

(check "replaying the last argument preserves the evaluated prefix"
       '((1 2 3) (1 2 4) (1 2 5))
       (let ((resume #f) (log '()))
         (let ((args ((lambda xs xs) 1 2 (call/cc (lambda (k) (set! resume k) 3)))))
           (set! log (cons (list-copy args) log))
           (let ((n (caddr args)))
             (set-car! args 'modified)
             (if (= n 5)
                 (reverse log)
                 (begin (gc-flip) (resume (+ n 1))))))))

;; Named-let loops go through the compiler's loop optimization, which reads
;; the loop parameter list out of the compile context. A stale copy there
;; emits SETs against the wrong symbols and the loop never terminates.
(check "named let accumulates" 15
       (let loop ((i 1) (acc 0)) (if (> i 5) acc (loop (+ i 1) (+ acc i)))))
(check "named let over a list" '(3 2 1)
       (let loop ((l '(1 2 3)) (acc '()))
         (if (null? l) acc (loop (cdr l) (cons (car l) acc)))))
(check "nested named lets" 30
       (let outer ((i 0) (total 0))
         (if (= i 3)
             total
             (outer (+ i 1)
                    (+ total (let inner ((j 0) (s 0))
                               (if (= j 5) s (inner (+ j 1) (+ s j)))))))))

;; for-each and map are the stdlib's own loop-optimized traversals.
(check "for-each visits every element" '(3 2 1)
       (let ((seen '()))
         (for-each (lambda (x) (set! seen (cons x seen))) '(1 2 3))
         seen))
(check "map over a list" '(1 4 9) (map (lambda (x) (* x x)) '(1 2 3)))
(check "map over two lists" '(5 7 9) (map + '(1 2 3) '(4 5 6)))
(check "iota retains its growing list across collections" '(100 297 0 14850)
       (let ((values (iota 100 297 -3)))
         (gc-flip)
         (list (length values) (car values) (list-ref values 99)
               (apply + values))))
(check "native sort roots its result for boxed integer inputs" '(-3 0 2 9)
       (let ((values (%sort-fixnums '(9 -3 2 0) #f)))
         (gc-flip)
         values))
(check "exact-zero division roots intermediate divisor products" 0
       (let ((large (expt 2 400)))
         (/ 0 large large 1.0)))
(check "complex division roots exact divisor products" #t
       (let ((z (make-rectangular (expt 2 200) 1)))
         (= (/ z z z) (/ 1 z))))
(check "complex zero divided by NaN retains both components" '(#t #t)
       (let ((z (/ 0 (make-rectangular 0 +nan.0))))
         (gc-flip)
         (list (eqv? (real-part z) 0) (nan? (imag-part z)))))
(check "huge exact multiplication preserves a rooted pure imaginary result" '(#t #t)
       (let ((z (* (expt 2 2000) (make-rectangular 0 1.0))))
         (gc-flip)
         (list (eqv? (real-part z) 0) (infinite? (imag-part z)))))
(check "zero times complex infinity roots the finite component" '(#t #t)
       (let ((z (* 0 (make-rectangular (expt 2 2000) +inf.0))))
         (gc-flip)
         (list (eqv? (real-part z) 0) (nan? (imag-part z)))))
(check "multi-factor zero product roots intermediate complex values" '(#t #t)
       (let ((z (* 1.0 0 (make-rectangular (expt 2 2000) +inf.0) 1.0)))
         (gc-flip)
         (list (eqv? (real-part z) 0) (nan? (imag-part z)))))
(check "complex negation roots its exact and inexact components" '(#t -1.0)
       (let* ((n (expt 2 2000)) (z (- (make-rectangular n 1.0))))
         (gc-flip)
         (list (= (real-part z) (- n)) (imag-part z))))
(check "complex sums root exact and inexact components" '(#t #t #t)
       (let* ((n (expt 2 400)) (z (make-rectangular n 1.0))
              (a (+ z 1)) (b (- z 1)))
         (gc-flip)
         (list (= (real-part a) (+ n 1)) (= (real-part b) (- n 1))
               (and (= (imag-part a) 1.0) (= (imag-part b) 1.0)))))
(check "complex multiplication roots independently exact components" '(#t 6.0)
       (let* ((n (expt 2 400)) (z (* 2 (make-rectangular n 1.0) 3)))
         (gc-flip)
         (list (= (real-part z) (* n 6)) (imag-part z))))
(check "pure imaginary multiplication roots mixed components" '(-2.0 #t)
       (let* ((n (expt 2 400)) (z (* (make-rectangular n 1.0)
                                       (make-rectangular 0 2) 3)))
         (gc-flip)
         (list (/ (real-part z) 3) (= (imag-part z) (* n 6)))))
(check "complex division roots independently exact components" '(#t 0.5)
       (let* ((n (expt 2 400)) (z (/ (make-rectangular n 1.0) 2)))
         (gc-flip)
         (list (= (real-part z) (/ n 2)) (imag-part z))))
(check "pure imaginary division roots mixed components" '(0.5 #t)
       (let* ((n (expt 2 400))
              (z (/ (make-rectangular n 1.0) (make-rectangular 0 2))))
         (gc-flip)
         (list (real-part z) (= (imag-part z) (- (/ n 2))))))
(check "complex exact->inexact roots both converted components" '(#t #t)
       (let ((z (exact->inexact (make-rectangular (expt 2 2000) 1))))
         (gc-flip)
         (list (infinite? (real-part z)) (inexact? (imag-part z)))))
(check "map stops before an unused dotted tail under collection" '(5 7)
       (map (lambda (x y) (gc-flip) (+ x y)) '(1 2) '(4 5 . tail)))
(check "map continuations retain immutable accumulated prefixes" '((1 2 3) (1 20 3))
       (let ((saved #f) (first #f) (again? #f))
         (let ((result (map (lambda (x)
                              (if (= x 2)
                                  (call/cc (lambda (k) (set! saved k) x))
                                  x))
                            '(1 2 3))))
           (if again?
               (list first result)
               (begin (set! first result) (set! again? #t)
                      (gc-flip) (saved 20))))))
(check "assoc finds a pair" '(2 . b) (assoc 2 '((1 . a) (2 . b))))
(check "destructive partition survives allocating predicates" '((2 4) (1 3))
       (call-with-values
         (lambda ()
           (partition! (lambda (x) (gc-flip) (even? x)) (list 1 2 3 4)))
         list))
(check "circular searches survive allocating predicates" '(2 #f)
       (let ((cycle (circular-list 1 2 3)))
         (list (any (lambda (x) (gc-flip) (and (even? x) x)) cycle)
               (every (lambda (x) (gc-flip) (odd? x)) cycle))))
(check "constructed circular list retains its shared fill across collection" #t
       (let* ((value (list 'fill)) (cycle (make-circular-list 100 value)))
         (gc-flip)
         (and (eq? cycle (list-tail cycle 100))
              (eq? value (car (list-tail cycle 99))))))
(check "concatenate copies live prefixes and shares the final tail" #t
       (let* ((value (list 'value)) (tail (list 'tail))
              (chunks (append (make-list 100 (list value)) (list tail)))
              (result (concatenate chunks)))
         (gc-flip)
         (and (eq? value (car result))
              (eq? tail (list-tail result 100)))))
(check "string-append* retains strings across collection" #t
       (let* ((pieces (make-list 100 "λ"))
              (result (string-append* pieces)))
         (gc-flip)
         (and (= (string-length result) 100)
              (char=? (string-ref result 99) #\λ))))
(check "string-joiner* retains its captured options across collection" "<λ>|<x>"
       (let ((join (string-joiner* 'prefix "<" 'suffix ">" 'infix "|")))
         (gc-flip)
         (join '("λ" "x"))))
(check "delete-duplicates keeps equal keys across collection" '(#t #t)
       (let* ((one (circular-list 'x)) (two (circular-list 'x 'x))
              (first (list 'key)) (second (list 'key))
              (result (delete-duplicates (list first second one two))))
         (gc-flip)
         (list (eq? (car result) first)
               (and (eq? (cadr result) one) (null? (cddr result))))))
(check "identity duplicate removal retains relocated keys" '(#t #t)
       (let* ((a (vector 1)) (b (vector 1)) (xs (list a b a b)))
         (list (list= eq? (delete-duplicates xs eq?) (list a b))
               (list= eq? (delete-duplicates! xs eqv?) (list a b)))))
(check "delete-duplicates! keeps atomic keys across collection" '(1 2 3)
       (let ((result (delete-duplicates! (list 1 2 1 3 2))))
         (gc-flip)
         result))
(check "lset indexes retain identity and distinct membership across GC" '(#t #f #t)
       (let* ((a (list 'same)) (b (list 'same))
              (xs (list a b a)) (ys (list b b a)))
         (list (lset= eq? xs ys xs)
               (lset= eqv? xs ys (list a a a))
               (list= eq? (lset-intersection eqv? xs ys (list a)) (list a a)))))
(check "custom circular searches survive collecting comparisons" '(3 (2 . b) #t)
       (let ((xs (circular-list 1 2 3))
             (as (circular-list '(1 . a) '(2 . b))))
         (define (compare a b) (gc-flip) (= a b))
         (list (car (member 3 xs compare))
               (assoc 2 as compare)
               (guard (e (else #t)) (member 9 xs compare) #f))))
(check "any and every short-circuit after collecting predicates" '(found #f #t)
       (let ((xs (cons 1 'tail)))
         (list (any (lambda (x) (gc-flip) 'found) xs)
               (every (lambda (x) (gc-flip) #f) xs)
               (guard (e (else #t))
                 (any (lambda (x) (gc-flip) #f) xs) #f))))
(check "flatten retains nested shared lists across collection" '(1 2 1 2)
       (let ((shared (list 1 2)))
         (flatten (list shared shared))))
(check "take retains list elements across collection" '((a) (b) (a) (b) (a))
       (take (circular-list (list 'a) (list 'b)) 5))
(check "take-while retains its prefix across collecting predicates" '(1 2 3)
       (take-while (lambda (x) (gc-flip) (< x 4)) '(1 2 3 4 5)))
(check "character-set constructors retain sorted unique characters"
       '((#\a #\b #\λ) (#\a #\b #\λ) (#\a #\b #\λ))
       (list (char-set->list (list->char-set (list #\λ #\a #\b #\λ #\a)))
             (char-set->list (string->char-set "λbaλa"))
             (char-set->list (char-set "λbaλa"))))
(check "finite character-set searches reuse the index after collection"
       '(1 3 #t)
       (let* ((set (char-set "acegikmoqsuwy😀"))
              (s (string-slice (string-copy "zλ😀λyλz") 1 6))
              (first (string-find-next-char-in-set s set)))
         (gc-flip)
         (list first (string-find-previous-char-in-set s set)
               (char-in-set? #\😀 set))))
(check "UTF-8 field ranges and copies survive collection"
       '(("a" "b" "c") ("a" "b" "c"))
       (let ((s (string-slice (string-copy "xa界b😀cy") 1 6))
             (set (char-set "界😀")))
         (list (burst-string s set #t)
               ((string-splitter 'delimiter set
                                 'copier (lambda (s a b)
                                           (gc-flip) (substring s a b))) s))))
(check "character-set unfold retains mutable seeds across collection"
       '(#\a #\b #\c)
       (let ((seed (list 0)))
         (char-set->list
          (char-set-unfold (lambda (s) (= (car s) 3))
                           (lambda (s) (gc-flip) (integer->char (+ 97 (car s))))
                           (lambda (s) (gc-flip) (set-car! s (+ (car s) 1)) s)
                           seed))))
(check "character-set range copies stay independent across collection"
       '(((98 . 100)) ((97 . 100)) 3)
       (let* ((set (char-set (cons 97 100)))
              (ranges (char-set->code-points set)))
         (gc-flip)
         (set-car! (car ranges) 98)
         (list ranges (char-set->code-points set) (char-set-size set))))
(check "character-set insertion preserves its original across collection"
       '(3 5 #t #t)
       (let* ((original (char-set #\a #\c #\e))
              (updated (char-set-adjoin original #\b #\z)))
         (gc-flip)
         (list (char-set-size original) (char-set-size updated)
               (char-set-contains? updated #\b)
               (char-set-contains? updated #\z))))
(check "mixed character sets retain constructor snapshots across collection"
       '(#t #f #t #f)
       (let* ((text (string-copy "1")) (range (cons 48 49))
              (set (char-set 'alphabetic text range)))
         (string-set! text 0 #\2)
         (set-car! range 49)
         (set-cdr! range 50)
         (gc-flip)
         (list (char-in-set? #\1 set) (char-in-set? #\2 set)
               (char-in-set? #\0 set) (char-in-set? #\3 set))))
(check "character-set fold retains its accumulator across collection"
       '(#\c #\b #\a)
       (char-set-fold (lambda (ch acc) (gc-flip) (cons ch acc))
                      '() (char-set #\a #\b #\c)))
(check "character-set cursors retain range positions across collection"
       '(#\a #\c #\e #t)
       (let* ((set (char-set #\a #\c #\e))
              (first (char-set-cursor set)))
         (gc-flip)
         (let ((second (char-set-cursor-next set first)))
           (gc-flip)
           (let ((third (char-set-cursor-next set second)))
             (list (char-set-ref set first) (char-set-ref set second)
                   (char-set-ref set third)
                   (end-of-char-set? (char-set-cursor-next set third)))))))
(check "multi-list right folds survive collecting callbacks"
       '((11 22 13) ((1 a) (2 b) (3 a)))
       (list (fold-right (lambda (x y acc) (gc-flip) (cons (+ x y) acc))
                         '() '(1 2 3) (circular-list 10 20))
             (pair-fold-right (lambda (x y acc)
                                (gc-flip)
                                (cons (list (car x) (car y)) acc))
                              '() '(1 2 3) (circular-list 'a 'b))))
(check "stream accumulation retains its input across collection" '(1 2 3)
       (stream-accumulate (lambda (x acc) (gc-flip) (cons x acc))
                          '() (stream 1 2 3)))
(check "unfold-right retains its current value across collection" '(2 1 0)
       (let ((seed (list 0)))
         (unfold-right (lambda (s) (= (car s) 3))
                       (lambda (s) (gc-flip) (car s))
                       (lambda (s) (gc-flip) (set-car! s (+ (car s) 1)) s)
                       seed)))
(check "append! shares circular final lists across collection" '(#t #t)
       (let ((prefix (list 'x)) (cycle (circular-list 'a 'b)))
         (let ((result (append! prefix cycle)))
           (gc-flip)
           (list (eq? result prefix) (eq? (cdr result) cycle)))))
(check "symbol names retain identity across collection" '(#t #t)
       (let* ((sym (string->uninterned-symbol "λ"))
              (s (symbol->string sym))
              (t (symbol->string 'another-name)))
         (gc-flip)
         (list (eq? s (symbol->string sym))
               (eq? t (symbol->string 'another-name)))))
(check "generated symbols retain identity across collection" '(#f #t)
       (let* ((fresh (gensym))
              (ordinary (string->symbol (symbol->string fresh))))
         (gc-flip)
         (list (eq? fresh ordinary)
               (eq? ordinary (string->symbol (symbol->string fresh))))))
(check "equivalent cyclic hash keys survive collection" '(#t 42 42)
       (let ((table (make-hash-table))
             (one (circular-list 'x))
             (two (circular-list 'x 'x)))
         (hash-table-set! table one 42)
         (gc-flip)
         (list (= (hash one) (hash two))
               (hash-table-ref table two)
               (hash-table-ref (hash-table-copy table) two))))

;; Macro expansion mints gensyms and defines them into the compile-time
;; environment, which is where two of the rooting bugs lived.
(define-syntax swap!
  (syntax-rules ()
    ((_ a b) (let ((tmp a)) (set! a b) (set! b tmp)))))
(check "hygienic swap" '(2 1)
       (let ((x 1) (y 2)) (swap! x y) (list x y)))
(check "macro in a loop" 10
       (let loop ((i 0) (acc 0))
         (if (= i 5) acc (loop (+ i 1) (let ((t i)) (+ acc t))))))

;; Allocation-heavy work, so collections land mid-construction.
(check "string round trip" "abcabc" (string-append "abc" (string-copy "abc")))
(check "nested string-slices retain their original through collections" "Xλ"
       (let ((slice (string-slice (string-slice (string-copy "aé𝄞def") 1 5) 1 3)))
         (gc-flip)
         (string-set! slice 0 #\X)
         (string-set! slice 1 #\λ)
         slice))
(check "string views follow moved roots after sibling collection"
       '("a雪λXYf" "雪λX" "λXY" "λX" "bcde" "")
       (let* ((root (string-copy "abcdef"))
              (left (string-slice root 1 4))
              (other (string-slice (string-copy root) 1 5))
              (right (string-slice root 2 5))
              (nested (string-slice right 0 2))
              (empty (string-slice root 3 3)))
         (gc-flip)
         (string-slice root 1 5)
         (gc-flip)
         (string-fill! left #\雪)
         (string-set! nested 0 #\λ)
         (gc-flip)
         (string-copy! right 1 "XZ")
         (string-set! root 4 #\Y)
         (list root left right nested other empty)))
(check "indexed siblings survive gaps, duplicate starts and subtree removal"
       '("aabc雪雪λZaa" "abc雪雪λZ" "雪雪λ" "雪雪λ" "λZ" ""
         ("a" "b" "雪" "λ" "a"))
       (let* ((root (make-string 10 #\a))
              (wide (string-slice root 1 8))
              (nested (string-slice wide 3 6))
              (twin (string-slice root 4 7))
              (right (string-slice root 6 8))
              (empty (string-slice root 5 5))
              (pieces (list-tabulate 5 (lambda (i)
                        (let ((j (* 2 i))) (string-slice root j (+ j 1)))))))
         (do ((i 0 (+ i 1))) ((= i 9))
           (string-slice root i (+ i 2)))
         (gc-flip)
         (string-set! root 7 #\Z)
         (string-copy! wide 1 "bcde")
         (string-fill! nested #\雪)
         (gc-flip)
         (string-set! right 0 #\λ)
         (list root wide nested twin right empty pieces)))
(check "vector build" '#(0 1 4 9)
       (let ((v (make-vector 4 0)))
         (let loop ((i 0)) (if (< i 4) (begin (vector-set! v i (* i i)) (loop (+ i 1)))))
         v))
(check "bignum arithmetic" 1267650600228229401496703205376 (expt 2 100))
(check "rational arithmetic" 5/6 (+ 1/2 1/3))
(check "machine rational rounding survives collection"
       '(-3074457345618258603 -3074457345618258602 -3074457345618258603)
       (let ((x -9223372036854775808/3))
         (list (floor x) (ceiling x) (round x))))
(check "unary complex arithmetic keeps rational signs" '(-1/2-3/4i 8/13-12/13i)
       (list (- 1/2+3/4i) (/ 1/2+3/4i)))
(check "complex conversion preserves exact components" 1/3+1/2i
       (inexact->exact (make-rectangular 1/3 0.5)))
(check "complex conversion roots both components" #t
       (= (inexact->exact (make-rectangular 0.1 0.2))
          (make-rectangular (inexact->exact 0.1) (inexact->exact 0.2))))
(check "complex math results survive collections" '(#t -2.0 0.0 1.0)
       (list (finite? (atan 1+1i))
             (imag-part (sqrt (make-rectangular -4.0 -0.0)))
             (expt 0.0+0.0i 2)
             (expt 0.0+0.0i 0)))
(check "complex parsing keeps the temporary slice alive between components"
       1/3+2/7i
       (string->number (string-slice (string-copy "x1/3+2/7iy") 1 9)))

(check "nonfinite complex text survives collections" '(#t #t)
       (list (infinite? (real-part (string->number "+inf.0+1/3i")))
             (nan? (imag-part (string->number "1/3+nan.0i")))))
(check "numeric prefixes preserve complex components across collections"
       '(1234567890123456789/1000000000000000000+1i 30.0+10.0i 0.0+1.0i)
       (list (string->number "#e1.234567890123456789+1.0i")
             (read (open-input-string "#x#i1e+ai"))
             (read (open-input-string "#i+i"))))
(check "complex radix formatting roots both components" #t
       (let ((z (make-rectangular 12345678901234567890/7 -9/11)))
         (eqv? z (string->number (number->string z 16) 16))))
(check "complex radix round trips survive collection" '(#t #t #t)
       (let ((z (make-rectangular 12345678901234567890/7 -9/11))
             (imag (make-rectangular 0 18)))
         (list (eqv? z (string->number (number->string z 3) 3))
               (eqv? z (string->number (number->string z 36) 36))
               (eqv? imag (string->number (number->string imag 36) 36)))))
(check "rationalize exact bounds survive collections" '(1/1000 -1/1000 355/113)
       (list (rationalize 1/1000 1/1000000)
             (rationalize -1/1000 -1/1000000)
             (rationalize 314159265/100000000 1/1000000)))
(check "promise aliases share memoized state across collections" '(42 42 1)
       (let ((count 0))
         (let* ((p (delay (begin (set! count (+ count 1)) 42)))
                (q (delay-force p)))
           (let ((value (force q)))
             (gc-flip)
             (list value (force p) count)))))
(check "parameterize evaluates values before rebinding" '(10 1)
       (let ((p (make-parameter 1)) (q (make-parameter 2)))
         (parameterize ((p 10) (q (p))) (list (p) (q)))))
(check "nested definitions shadow outer syntax before use" 42
       (let-syntax ((h (syntax-rules () ((_) 99))))
         (letrec ((f (lambda (x)
                       (define (g) (h))
                       (begin (begin (define (h) x)))
                       (g))))
           (f 42))))
(check "record procedures retain their type across rebinding and GC" 2
       (let ()
         (define-record-type thing (make-thing x) thing? (x thing-x set-thing-x!))
         (let ((constructor make-thing))
           (set! make-thing #f)
           (set! thing? #f)
           (gc-flip)
           (let ((obj (constructor 1)))
             (set-thing-x! obj 2)
             (thing-x obj)))))
(check "sort a list" '(1 2 3 4 5) (sort '(3 1 4 5 2) <))
(check "deep-ish recursion" 5050
       (let ()
         (define (sum n) (if (= n 0) 0 (+ n (sum (- n 1)))))
         (sum 100)))

;; Continuations and dynamic-wind copy the operand stack, another place a
;; cell reference can go stale.
(check "call/cc escape" 42 (call-with-current-continuation (lambda (k) (+ 1 (k 42)))))
(check "dynamic-wind order" '(in body out)
       (let ((r '()))
         (dynamic-wind (lambda () (set! r (cons 'in r)))
                       (lambda () (set! r (cons 'body r)))
                       (lambda () (set! r (cons 'out r))))
         (reverse r)))
(check "guard catches" 'caught (guard (e (#t 'caught)) (raise 'boom)))
(check "current port parameters survive collection and restore identity" '("42" #t)
       (let ((old (current-output-port)))
         (let ((result
                 (parameterize ((current-output-port (open-output-string)))
                   (gc-flip)
                   (display 42)
                   (get-output-string (current-output-port)))))
           (list result (eq? old (current-output-port))))))
(check "closed output string port retains its buffer through collection" "λ𝄞"
       (let ((p (open-output-string)))
         (display "λ𝄞" p)
         (close-output-port p)
         (gc-flip)
         (get-output-string p)))
(check "polar reader retains allocating components under collection" #t
       (= (string->number "12345678901234567890/7@1/2")
          (make-polar 12345678901234567890/7 1/2)))
(check "macro substitution preserves cyclic data under collection" #t
       (let ((x '#1=#2=#(#1#)))
         (gc-flip)
         (eq? (vector-ref x 0) x)))

;; The CPS interpreter's quasiquote expander builds its result by walking a
;; reversed copy of the template and consing/appending each transformed
;; element. Every step allocates, so an unrooted cursor into that copy reads
;; reclaimed cells after a collection - the output once contained [builtin]
;; objects spliced in as elements. Nested quasiquote makes the walk deep
;; enough for a stress collection to land inside it.
(check "nested quasiquote with unquote" '(a (quasiquote (b (unquote x) (unquote (quote y)) d)) e)
       (let ((name1 'x) (name2 'y))
         `(a `(b ,,name1 ,',name2 d) e)))
(check "nested vector quasiquote reconstructs keywords around a movable value"
       '((quasiquote #((unquote "value"))) 1)
       (let ((runs 0))
         (let ((value ``#(,,(begin (set! runs (+ runs 1))
                                    (string-copy "value")))))
           (list value runs))))
(check "self-tail calls evaluate allocating arguments in order under GC"
       '("left" "right" (right left))
       (let ((seen '()))
         (let loop ((n 1) (left #f) (right #f))
           (if (= n 0)
               (list left right seen)
               (loop (- n 1)
                     (begin (set! seen (cons 'left seen)) (string-copy "left"))
                     (begin (set! seen (cons 'right seen)) (string-copy "right")))))))
(check "lambda frame construction preserves fixed and rest arity under GC"
       '(empty 5 (1 2 3 4) (5 6 7))
       (let ((procedures (vector (lambda () 'empty)
                                 (lambda (a b) (+ a b))
                                 (lambda (a b . rest) (cons a (cons b rest)))
                                 (lambda args args))))
         (list ((vector-ref procedures 0))
               ((vector-ref procedures 1) 2 3)
               ((vector-ref procedures 2) 1 2 3 4)
               ((vector-ref procedures 3) 5 6 7))))
(check "compile-time frames preserve an internal definition over a let binding"
       '(12 6 3)
       (list (let ((+ *))
               (define (+ x y) (- x (- y)))
               (+ 5 7))
             (let ((+ *)) (+ 2 3))
             (let () (+ 1 2))))
(check "let* initializers see the preceding shadowed bindings under GC"
       '(3 6 9)
       (let* ((n (+ 1 2))
              (+ (lambda (x y) (* x y)))
              (m (+ n 2))
              (+ (lambda (x y) (- x (- y)))))
         (list n m (+ n m))))
(check "proper list quasiquote evaluates elements left to right under GC"
       '("1" ("2" literal) "3" 3)
       (let ((n 0))
         (let ((next (lambda () (set! n (+ n 1)) (number->string n))))
           (let ((value `(,(next) (,(next) literal) ,(next))))
             (append value (list n))))))
(check "constant nested quasiquote retains an inactive splice across collection"
       '(quasiquote (before (unquote-splicing (list a b)) after))
       ``(before ,@(list a b) after))
(check "quasiquote keeps nested vector siblings across collection"
       '(#(#(left (a b)) #((c d) right))
         #(#(left "a") #("b" right)))
       (list `#(#(left (a b)) #((c d) right))
             `#(#(left ,(string-copy "a")) #(,(string-copy "b") right))))
(check "vector quasiquote retains later siblings during macro compilation"
       '#("first" #("second") "third")
       `#(,(let-syntax ((build (syntax-rules () ((_ x) (string-copy x)))))
             (build "first"))
          #(,(string-copy "second"))
          ,(string-copy "third")))
(check "vector quasiquote analyzes active forms at either end"
       '(22 "left" left right "right" 2)
       (let ((runs 0))
         (let ((v `#(,(begin (set! runs (+ runs 1)) (string-copy "left"))
                     0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17
                     ,@(begin (set! runs (+ runs 1)) (list 'left 'right))
                     right)))
           (vector-set! v 21 (string-copy "right"))
           (list (vector-length v) (vector-ref v 0) (vector-ref v 19)
                 (vector-ref v 20) (vector-ref v 21) runs))))
(check "deep vector quasiquote evaluates an active splice once"
       '((start "left" "right" end) 1)
       (let ((runs 0))
         (let ((v `
                      #(#(#(#(#(#(
                      #(#(#(#(#(#(
                      #(#(#(#(#(#(
                      #(#(#(#(#(#(
                      #(start ,@(begin
                                  (set! runs (+ runs 1))
                                  (list (string-copy "left")
                                        (string-copy "right")))
                              end)))))))))))))))))))))))))))
           (let loop ((depth 24) (value v))
             (if (= depth 0)
                 (list (vector->list value) runs)
                 (loop (- depth 1) (vector-ref value 0)))))))
(check "macro vector templates preserve ellipsis order across collection"
       '(#("prefix" #("a") #("b") "suffix") #("prefix" "suffix"))
       (let-syntax ((build (syntax-rules ()
                             ((build item ...)
                              #("prefix" #(item) ... "suffix")))))
         (list (build "a" "b") (build))))
(check "reader vector keeps movable elements and shared labels across collection"
       '("left" "right" #t #t)
       (let ((v (read (open-input-string
                       "#1=#(\"left\" #1# 2 3 4 5 6 7 8 #1# \"right\")"))))
         (list (vector-ref v 0) (vector-ref v 10)
               (eq? v (vector-ref v 1)) (eq? v (vector-ref v 9)))))
(check "reader retains sparse datum labels across collection"
       '(192 #t)
       (let* ((text
               (call-with-output-string
                (lambda (port)
                  (display "(" port)
                  (do ((i 0 (+ i 1))) ((= i 96))
                    (display "#" port) (write (+ 1000000 i) port)
                    (display "=(x) " port))
                  (do ((i 0 (+ i 1))) ((= i 96))
                    (display "#" port) (write (+ 1000000 i) port)
                    (display "# " port))
                  (display ")" port))))
              (items (read (open-input-string text))))
         (gc-flip)
         (list (length items)
               (let loop ((left items) (right (list-tail items 96)) (n 96))
                 (or (= n 0)
                     (and (eq? (car left) (car right))
                          (loop (cdr left) (cdr right) (- n 1))))))))
(check "chained sparse datum labels preserve sharing across collection"
       '(#t #t #t)
       (let* ((items (read (open-input-string
                           "(#1000000=#2147483647=(#1000000# #2147483647#) #1000000# #2147483647#)")))
              (value (car items)))
         (gc-flip)
         (list (eq? (car value) value) (eq? (cadr value) value)
               (and (eq? (cadr items) value) (eq? (caddr items) value)))))
(check "text bytevector output retains per-byte chunks and shares the old tail"
       '(#u8(1 206 187 65 2) #t #!unspecific)
       (let* ((port (open-output-bytevector))
              (old (begin (write-u8 1 port) (%bvout-chunks port)))
              (result (display "λA" port))
              (chunks (begin (write-u8 2 port) (%bvout-chunks port))))
         (list (get-output-bytevector port)
               (eq? (list-tail chunks 4) old)
               result)))
(check "cleared hash tables can be reused after collection"
       '(0 () #f 1 fresh)
       (let ((table (make-strong-eq-hash-table))
             (old (vector 'old))
             (new (vector 'new)))
         (hash-table-set! table old (vector 'value))
         (hash-table-clear! table)
         (hash-table-clear! table)
         (gc-flip)
         (let ((size (hash-table-size table))
               (keys (hash-table-keys table)))
           (hash-table-set! table new 'fresh)
           (list size keys (hash-table-exists? table old)
                 (hash-table-size table) (hash-table-ref table new)))))
(check "hash table snapshots retain movable keys and values during allocation"
       '(#("key") #("value") (#("key") . #("value")))
       (let ((table (make-strong-eq-hash-table)))
         (hash-table-set! table (vector (string-copy "key"))
                          (vector (string-copy "value")))
         (list (car (hash-table-keys table))
               (car (hash-table-values table))
               (car (hash-table->alist table)))))
(check "a weak table snapshot outlives removal of its entries" '(1 2 3)
       (let ((table (make-key-ephemeral-eq-hash-table))
             (keys (vector (list 1) (list 2) (list 3))))
         (vector-for-each (lambda (k) (hash-table-set! table k (vector (car k)))) keys)
         (let ((visited
                (hash-table-fold
                 table
                 (lambda (k v acc)
                   (set! keys #f)
                   (hash-table-clear! table)
                   (gc-flip)
                   (cons (and (= (car k) (vector-ref v 0)) (car k)) acc))
                 '())))
           (sort visited <))))
(check "pop returns movable objects after a weak table is rehashed" '(#t #t 0)
       (let ((table (make-key-weak-eq-hash-table))
             (key (list 'key))
             (value (vector 'value)))
         (hash-table-set! table key value)
         (gc-flip)
         (call-with-values (lambda () (hash-table-pop! table))
           (lambda (k v)
             (gc-flip)
             (list (eq? key k) (eq? value v) (hash-table-size table))))))
(check "hash table updates retain the stored key and the new value under GC"
       '(1 #t #("new"))
       (let ((table (make-hash-table))
             (original (vector 'key)))
         (hash-table-set! table original 'old)
         (gc-flip)
         (hash-table-set! table (vector 'key) (vector (string-copy "new")))
         (gc-flip)
         (list (hash-table-size table)
               (eq? (car (hash-table-keys table)) original)
               (hash-table-ref table (vector 'key)))))
(check "hash table finds all identity keys after growth and collection"
       '(40 780 40 40 (40 39) 39)
       (let ((table (make-strong-eq-hash-table 1))
             (keys (make-vector 40)))
         (do ((i 0 (+ i 1))) ((= i 40))
           (let ((key (vector i)))
             (vector-set! keys i key)
             (hash-table-set! table key i)))
         (gc-flip)
         (list (hash-table-size table)
               (let loop ((i 0) (sum 0))
                 (if (= i 40)
                     sum
                     (loop (+ i 1)
                           (+ sum (hash-table-ref table
                                                  (vector-ref keys i))))))
               (length (hash-table-keys table))
               (length (hash-table->alist table))
               (let ((copy (hash-table-copy table)))
                 (hash-table-delete! table (vector-ref keys 39))
                 (gc-flip)
                 (list (hash-table-size copy)
                       (hash-table-ref copy (vector-ref keys 39))))
               (hash-table-size table))))
(check "quasiquote splicing" '(1 2 3 4 5)
       (let ((mid '(2 3 4))) `(1 ,@mid 5)))
(check "spliced quasiquote vector retains heap objects across collection"
       '#("left" "middle" "right")
       (let ((left (string-copy "left"))
             (middle (list (string-copy "middle"))))
         `#(,left ,@middle ,(string-copy "right"))))
(check "quasiquote vector" '#(1 2 3)
       (let ((two 2)) `#(1 ,two 3)))
(check "small lists retain operands across boxing and allocation"
       '((1000000001) ("heap" 1000000002) ("heap" 1000000003 (tail)))
       (let ((n 1000000000)
             (s (string-copy "heap"))
             (tail (cons 'tail '())))
         (list (list (+ n 1))
               (list s (+ n 2))
               (list s (+ n 3) tail))))
(check "variadic lists and multiple values retain argument order across GC"
       '(("one" "two" "three" "four" "five")
         ("five" "four" "three" "two" "one"))
       (let ((a (string-copy "one")) (b (string-copy "two"))
             (c (string-copy "three")) (d (string-copy "four"))
             (e (string-copy "five")))
         (list (list a b c d e)
               (call-with-values (lambda () (values e d c b a)) list))))
(check "define-values retains heap results across collection"
       '("first" "second" ("third" "fourth"))
       (let ()
         (define-values (a b . rest)
           (values (string-copy "first") (string-copy "second")
                   (string-copy "third") (string-copy "fourth")))
         (gc-flip)
         (list a b rest)))
(check "mixed exact comparisons preserve order without multiplying by one"
       '(#t #t #f #t)
       (let* ((n (+ 100000000000000000000 7))
              (f (/ (+ (* n 3) 1) 3)))
         (list (< n f) (> f n) (= f n) (< f (+ n 1)))))
(check "opposite signs determine exact rational order"
       '(#t #t #f #t #t)
       (let ((negative (/ -100000000000000000001 3))
             (positive (/ 100000000000000000001 7)))
         (list (< negative positive) (> positive negative)
               (= negative positive) (< negative 0) (> positive -1))))
(check "rationals with a shared denominator compare their exact numerators"
       '(#t #t #t #f #t)
       (let ((a (/ -9223372036854775808 3))
             (b (/ 9223372036854775808 3))
             (same (/ 18446744073709551616 6))
             (different-denom (/ 9223372036854775808 5)))
         (list (< a b) (>= b a) (= b same) (= a same)
               (> b different-denom))))
(check "bignums compare in both directions against machine integer limits"
       '(#t #t #t #t #f #t #t)
       (let* ((high 9223372036854775807)
              (low (- -9223372036854775807 1))
              (above (+ high 1))
              (below (- low 1)))
         (list (< high above) (> above high)
               (< below low) (> low below) (= above high)
               (if (> above 1) #t #f) (< -1 above))))
(check "bignum comparison preserves sign and low-order differences"
       '(#t #t #t #f #t)
       (let* ((n (+ 100000000000000000000000000000000000001 1))
              (next (+ n 1))
              (same (- next 1)))
         (list (< n next) (< (- next) (- n)) (= n same)
               (= n next) (>= next same))))
(check "rationals with equal bignum denominators compare without rounding"
       '(#t #t #f #t)
       (let ((a (/ -1 100000000000000000003))
             (b (/ 2 (+ 100000000000000000000 3)))
             (same (/ 4 200000000000000000006)))
         (list (< a b) (= b same) (= a b) (>= b a))))
(check "complex equality retains imaginary components across real comparison"
       '(#t #f #f)
       (let ((a (make-rectangular (/ 7 3) (/ 13 5)))
             (b (make-rectangular (/ 14 6) (/ 26 10)))
             (different-imag (make-rectangular (/ 7 3) (/ 14 5)))
             (different-real (make-rectangular (/ 8 3) (/ 13 5))))
         (list (= a b) (= a different-imag) (= a different-real))))
(check "zero? retains its operand across comparison allocations"
       '(#f #f "The object \"not numeric\", passed as the first argument to integer-equal?, is not the correct type.")
       (list (zero? (/ 1 3))
             (zero? (make-rectangular 0 1))
             (guard (e ((error-object? e) (error-object-message e)))
               (zero? (string-copy "not numeric")))))
(check "division builds and reduces rational results from fixnums"
       '(-3/4 -3/4 3/4 1073741824/3)
       (let ((a (+ 2 4)) (b (+ 5 3)) (low (- 0 1073741824)))
         (list (/ a (- b)) (/ (- a) b) (/ (- a) (- b)) (/ low -3))))
(check "mixed integer division reduces rationals at the boxed boundaries"
       '(-536870912/3 -3/536870912 -9223372036854775808/3
         9223372036854775808/3 -3/9223372036854775808)
       (let ((wide (+ 1073741823 1))
             (low (- -9223372036854775807 1))
             (three (+ 2 1)))
         (list (/ wide -6) (/ 6 (- wide)) (/ low three)
               (/ low (- three)) (/ three low))))
(check "mixed comparisons retain precision across the double integer boundary"
       '(#t #t #f #t #t #t #f #t)
       (let* ((limit (+ 9007199254740991 1))
              (rounded (exact->inexact limit))
              (larger (+ limit 1))
              (negative (- limit))
              (negative-inexact (exact->inexact negative))
              (smaller (- negative 1)))
         (list (= rounded limit)
               (<= limit rounded)
               (= larger rounded)
               (if (> larger rounded) #t #f)
               (if (< rounded larger) #t #f)
               (= negative-inexact negative)
               (= smaller negative-inexact)
               (if (> negative-inexact smaller) #t #f))))
(check "two inexact operands retain IEEE comparison behavior"
       '(#t #t #f #f #t)
       (let ((negative-zero -0.0) (positive-zero 0.0)
             (finite (exact->inexact (/ 9 4))) (nan +nan.0))
         (list (= negative-zero positive-zero)
               (< finite +inf.0)
               (<= nan finite)
               (if (= nan nan) #t #f)
               (if (>= finite negative-zero) #t #f))))
(check "fixnum and inexact comparisons preserve numeric ordering"
       '(#t #t #f #f #t #t)
       (let ((low (- 0 1073741824))
             (high (+ 1073741822 1))
             (z (- 1 1)))
         (list (< low -1073741823.5)
               (> 1073741823.5 high)
               (>= +nan.0 high)
               (= z +nan.0)
               (if (= -0.0 z) #t #f)
               (if (<= high +inf.0) #t #f))))
(check "numeric comparisons retain mixed operands across collection"
       '(#t #t #t #f yes yes)
       (let ((small (+ 1 1))
             (fraction (/ 1 3))
             (inexact (exact->inexact (/ 49 8))))
         (list (< fraction small)
               (> small fraction)
               (<= small inexact)
               (= fraction small)
               (if (>= inexact small) 'yes 'no)
               (if (= (exact->inexact small) small) 'yes 'no))))
(check "first-class values retains heap arguments across collection"
       '(() ("one") ("one" "two" "three"))
       (let ((emit values))
         (list (call-with-values (lambda () (emit)) list)
               (call-with-values (lambda () (emit (string-copy "one"))) list)
               (call-with-values
                   (lambda ()
                     (emit (string-copy "one")
                           (string-copy "two")
                           (string-copy "three")))
                 list))))
(check "reverse copies pairs and retains their elements across collection"
       '(#t ("three" "two" "changed") ("one" "two" "three"))
       (let* ((one (string-copy "one"))
              (source (list one (string-copy "two") (string-copy "three")))
              (result (reverse source))
              (shared? (eq? (caddr result) one)))
         (set-car! (cddr result) "changed")
         (list shared? result source)))
(check "list-copy retains a movable element and dotted tail across collections"
       '(#f #f #t #t)
       (let* ((element (vector 'element))
              (tail (vector 'tail))
              (source (cons element (cons 'middle tail)))
              (copy (list-copy source)))
         (list (eq? copy source) (eq? (cdr copy) (cdr source))
               (eq? (car copy) element) (eq? (cddr copy) tail))))
(check "case-insensitive comparisons mix ASCII views and Unicode folds under GC"
       '(#t #t #f)
       (let ((view (string-slice (string-copy "λSTRASSE雪") 1 8)))
         (list (string-ci=? view "Straße" "strasse" "STRAẞE")
               (string-ci<? "A" "ß" "z")
               (string-ci<? "S" "a" 'unreached))))
(check "string->vector handles an ASCII range inside multibyte text under GC"
       '#(#\A #\b #\Z)
       (string->vector (string-copy "λAbZ雪") 1 4))
(check "string->list preserves ASCII and mixed-width slice order under GC"
       '((#\A #\b #\Z) (#\λ #\A #\b #\Z #\雪))
       (let ((s (string-copy "λAbZ雪")))
         (list (string->list s 1 4) (string->list s))))
(check "string->vector retains characters across collections" #t
       (let* ((ch (integer->char #x1D11E))
              (vec (string->vector (make-string 300 ch) 1 299)))
         (and (= (vector-length vec) 298)
              (let loop ((i 0))
                (or (= i 298)
                    (and (char=? (vector-ref vec i) ch)
                         (loop (+ i 1))))))))
(check "vector->list retains movable values from a temporary vector"
       '("one" "two" "three")
       (vector->list (vector (string-copy "zero") (string-copy "one")
                             (string-copy "two") (string-copy "three")
                             (string-copy "four"))
                     1 4))
(check "vector->list copies the slice spine and shares its elements"
       '(#t ("changed" "up") #("outside" "up" "up") ())
       (let* ((item (string-copy "up"))
              (v (vector "outside" item item))
              (slice (vector->list v 1 3))
              (shared? (and (eq? (car slice) item)
                            (eq? (cadr slice) item))))
         (set-car! slice "changed")
         (list shared? slice v (vector->list v 3 3))))

;; R7RS import environments are built by walking the pristine stdlib
;; environment and defvar-ing selected bindings into a fresh one. Those
;; cursors point into old-generation cells, so only a *major* collection
;; landing mid-walk exposes an unrooted one - a minor collection never moves
;; them. This is why test-gcstress runs VESPER_GC_STRESS_MAJOR intervals too.
(check "environment import walks the stdlib env" 5
       (eval '(+ 2 3) (environment '(scheme base))))
(check "built-in import modifier validation survives collection" '(#t #t)
       (let ((env (interaction-environment)))
         (list (begin (eval '(import (only (scheme base) + if)) env) #t)
               (guard (e (#t #t))
                 (eval '(import (only (scheme base) nonexistent-import-name)) env)
                 #f))))
(import (prefix (only (scheme char) char-upcase) gc-builtin:))
(check "prefixed built-in binding survives collection" #\A
       (begin (gc-flip) (gc-builtin:char-upcase #\a)))
(import (rename (only (scheme base) if) (if gc-builtin-if)))
(check "renamed core syntax survives collection" 7
       (begin (gc-flip) (gc-builtin-if #t 7 8)))
(define-syntax gc-core-literal
  (syntax-rules (if) ((_ if) 'same) ((_ other) 'different)))
(check "renamed core syntax identity survives collection" 'same
       (begin (gc-flip)
              (eval '(gc-core-literal gc-builtin-if)
                    (interaction-environment))))
(import (prefix (only (scheme base) else =>) gc-marker:))
(check "renamed cond markers survive collection" 'value
       (begin (gc-flip)
              (eval '(cond ((assq 'key '((key . value))) gc-marker:=> cdr)
                           (gc-marker:else 'missing))
                    (interaction-environment))))
(import (rename (only (scheme base) +) (+ gc-imported-add)))
(define-syntax gc-import-literal
  (syntax-rules (+) ((_ +) 'same) ((_ other) 'different)))
(check "import binding identity survives collection" 'same
       (begin (gc-flip)
              (eval '(gc-import-literal gc-imported-add)
                    (interaction-environment))))
(import (prefix (only (scheme base) when) gc-syntax:))
(define-syntax gc-syntax-literal
  (syntax-rules (when) ((_ when) 'same) ((_ other) 'different)))
(check "imported syntax identity survives collection" 'same
       (begin (gc-flip)
              (eval '(gc-syntax-literal gc-syntax:when)
                    (interaction-environment))))
(check "imported macro retains private bindings under collection" 6
       (eval '(let ((p (make-parameter 5))) (parameterize ((p 6)) (p)))
             (environment '(scheme base))))
(check "environment import isolates other bindings" #t
       (guard (e (#t #t))
         (eval 'no-such-binding-here (environment '(scheme base)))
         #f))
(check "scheme-report-environment evaluates" '(2 3)
       (let ((r (scheme-report-environment 5)))
         (list (eval '(length (map (lambda (x) (+ x 1)) '(1 2))) r)
               (eval '(+ 1 2) r))))

;; TRMC keeps its accumulator in two operand-stack slots rather than in
;; vm_state, on the theory that the collectors already trace the whole stack.
;; TRMC_APPEND allocates a cell per element, so at a forced collection per
;; allocation every single iteration collects between reading the head/tail
;; slots and writing them back. If that reasoning is wrong this is where it
;; shows: a stale head returns a truncated or corrupted list.
(check "trmc list length under forced collections" 200
       (length (let loop ((k 200)) (if (= k 0) '() (cons k (loop (- k 1)))))))
(check "trmc list contents under forced collections" '(4 3 2 1)
       (let loop ((k 4)) (if (= k 0) '() (cons k (loop (- k 1))))))
(check "trmc dotted tail survives collection" '(2 1 . end)
       (let loop ((k 2)) (if (= k 0) 'end (cons k (loop (- k 1))))))
(check "trmc element expression allocates too" '((3) (2) (1))
       (let loop ((k 3)) (if (= k 0) '() (cons (list k) (loop (- k 1))))))

;; The append shape copies a spine per iteration, so TRMC_SPLICE allocates
;; several cells per element rather than one - more chances for a collection
;; to land mid-copy, with the accumulator half-linked.
(check "trmc append splices under forced collections" '(3 3 2 2 1 1)
       (let loop ((k 3)) (if (= k 0) '() (append (list k k) (loop (- k 1))))))
(check "trmc append length under forced collections" 40
       (length (let loop ((k 20))
                 (if (= k 0) '() (append (list k k) (loop (- k 1)))))))

;; The functional accumulator allocates a cell per level while building and
;; then applies the operator once per level at the return, so a forced
;; collection lands on both halves. The cursor walking it during the replay is
;; the accumulator's own stack slot, which is what makes it survive.
(check "trmc fold rebuilds a list under forced collections" '(30 20 10)
       (let ((scale (lambda (x) (* x 10))))
         (let loop ((k 3))
           (if (= k 0) '() (cons (scale k) (loop (- k 1)))))))
(check "trmc fold string-append under forced collections" "3,2,1,"
       (let loop ((k 3))
         (if (= k 0) "" (string-append (number->string k) "," (loop (- k 1))))))
(check "trmc fold arithmetic under forced collections" 210
       (let loop ((k 20)) (if (= k 0) 0 (+ k (loop (- k 1))))))

;; The same accumulator reached through cond and through a let frame - the
;; let case also unwinds an environment frame on every iteration, so a
;; collection can land between the unwind and the jump.
(check "trmc under cond with forced collections" '(4 3 2 1)
       (let loop ((k 4))
         (cond ((= k 0) '()) (else (cons k (loop (- k 1)))))))
(check "trmc under a let frame with forced collections" '(8 6 4 2)
       (let loop ((k 4))
         (if (= k 0) '() (let ((d (* k 2))) (cons d (loop (- k 1)))))))

(check "rebound recursive call preserves captured prefixes" '((2 a) (2 b))
       (let ((saved #f) (first #f) (phase 0))
         (letrec ((f (lambda (n)
                       (if (= n 0) '() (cons n (f (- n 1)))))))
           (let ((old f))
             (set! f (lambda (n)
                       (call/cc (lambda (k) (set! saved k) '(a)))))
             (let ((answer (old 2)))
               (if (= phase 0)
                   (begin (set! first answer) (set! phase 1) (saved '(b)))
                   (list first answer)))))))

(check "rebound primitive captures deferred operations" '((3 2 1) (3 x))
       (let ((original-cons cons) (saved #f) (first #f) (phase 0))
         (letrec ((f (lambda (n)
                       (if (= n 0) '() (cons n (f (- n 1)))))))
           (set! cons
                 (lambda (a b)
                   (call/cc (lambda (k)
                              (if (= a 2) (set! saved k))
                              (original-cons a b)))))
           (let ((answer (f 3)))
             (if (= phase 0)
                 (begin (set! first answer) (set! phase 1) (saved '(x)))
                 (begin (set! cons original-cons) (list first answer)))))))

;; Both collectors copy a cell first and trace its references later, from
;; their scan loops, so a structure's nesting depth is bounded by the heap
;; rather than the C stack. The old recursive walk overflowed on a chain about
;; 300K deep (a linked list of records - records are vectors); building one is
;; far too slow under forced collections, so these only check that records,
;; vectors and hash tables reached through one another still come through both
;; collectors whole.
(define-record-type gc-node (make-gc-node val next) gc-node?
  (val gc-node-val) (next gc-node-next))
(check "record chain survives collection" 4950
       (let ((chain (let loop ((i 0) (acc '()))
                      (if (= i 100) acc (loop (+ i 1) (make-gc-node (list i) acc))))))
         (gc-flip)
         (let loop ((l chain) (sum 0))
           (if (gc-node? l)
               (loop (gc-node-next l) (+ sum (car (gc-node-val l))))
               sum))))
(check "nested vectors survive collection" 50
       (let ((v (let loop ((i 0) (v '()))
                  (if (= i 50) v (loop (+ i 1) (vector v (list i)))))))
         (gc-flip)
         (let loop ((v v) (d 0))
           (if (vector? v) (loop (vector-ref v 0) (+ d 1)) d))))
(check "nested hash tables survive collection" '(49 . 0)
       (let ((t (let loop ((i 0) (t #f))
                  (if (= i 50)
                      t
                      (let ((h (make-strong-eqv-hash-table)))
                        (hash-table-set! h 'next t)
                        (hash-table-set! h 'val (list i))
                        (loop (+ i 1) h))))))
         (gc-flip)
         (cons (car (hash-table-ref/default t 'val #f))
               (let loop ((t t))
                 (let ((next (hash-table-ref/default t 'next #f)))
                   (if next (loop next) (car (hash-table-ref/default t 'val #f))))))))
;; eqv tables hash a vector key by its cell index, so every table whose keys
;; moved must be rehashed after the collection; the rehash is now registered
;; when the scan loop reaches the table rather than when it is copied.
(check "eqv table keyed by moved vectors still finds them" #t
       (let* ((keys (let loop ((i 0) (acc '()))
                      (if (= i 20) acc (loop (+ i 1) (cons (vector i) acc)))))
              (t (make-strong-eqv-hash-table))
              (holder (vector t)))
         (for-each (lambda (k) (hash-table-set! t k (vector-ref k 0))) keys)
         (gc-flip)
         (let loop ((ks keys))
           (or (null? ks)
               (and (eqv? (hash-table-ref/default (vector-ref holder 0) (car ks) #f)
                          (vector-ref (car ks) 0))
                    (loop (cdr ks)))))))

;; Records are vector payloads under their own cell type. An old record
;; mutated to point at a fresh object is only found by the minor collection's
;; dirty-card scan; error objects, promises, bytevector ports and char-sets
;; are records too, and the C runtime builds error objects itself.
(check "an old record's field set to fresh data survives collections"
       '(0 1 2 3 4 5 6 7 8 9)
       (let ()
         (define-record-type box (make-box value) box?
           (value box-value set-box-value!))
         (let ((b (make-box #f)))
           (gc-flip)
           (set-box-value! b (iota 10))
           (let churn ((i 0))
             (if (< i 2000) (begin (cons i i) (churn (+ i 1)))))
           (box-value b))))
(check "the procedural record API survives collections" '(#f 9 (1 #f 3))
       (let* ((q (make-record-type 'q '(a b c)))
              (make-q2 (record-constructor q '(b)))
              (make-q3 (record-constructor q '(c a))))
         (gc-flip)
         (let ((r (make-q2 9)) (s (make-q3 3 1)))
           (gc-flip)
           (list ((record-accessor q 'a) r) ((record-accessor q 'b) r)
                 (map (lambda (f) ((record-accessor q f) s)) '(a b c))))))
(check "error objects survive collections"
       '(("boom" (1 (2 3))) ("The object (), passed as the first argument to car, is not the correct type." ()) #t)
       (let ((user (guard (e (#t e)) (error "boom" 1 (list 2 3))))
             (runtime (guard (e (#t e)) (car (list-tail (list 1) 1)))))
         (gc-flip)
         (list (list (error-object-message user) (error-object-irritants user))
               (list (error-object-message runtime)
                     (error-object-irritants runtime))
               (and (error-object? user) (error-object? runtime)))))
(check "bytevector ports survive collections" '(1 2 eof #u8(9 8))
       (let ((in (open-input-bytevector (bytevector 1 2)))
             (out (open-output-bytevector)))
         (write-u8 9 out)
         (gc-flip)
         (let* ((a (read-u8 in)) (b (read-u8 in)) (c (read-u8 in)))
           (write-u8 8 out)
           (list a b (if (eof-object? c) 'eof c) (get-output-bytevector out)))))
(check "promises and char-sets survive collections" '(3 #t #f)
       (let ((p (delay (+ 1 2))) (set (char-set "abc")))
         (gc-flip)
         (list (force p) (char-in-set? #\b set) (char-in-set? #\z set))))

;; Template keywords the use site rebinds become core aliases, through the
;; renamer, the matcher (case's else) and the interpreter's expansion of
;; procedure bodies; each of those allocates while holding forms.
(define-syntax gc-ck-or (syntax-rules () ((_ a b) (let ((t a)) (if t t b)))))
(define-syntax gc-ck-case (syntax-rules () ((_ x) (case x ((1) 'one) (else 0)))))
(define-syntax gc-ck-define (syntax-rules () ((_ n v) (define n v))))
(define (gc-ck-procedure n)
  (let ((if list) (let 0) (else #f) (define list))
    (gc-ck-define m (gc-ck-or #f n))
    (list m (gc-ck-case n)
          ((lambda (k) (cond ((assv k '((1 . one))) => cdr) (#t 'none))) n)
          (letrec ((loop (lambda (i acc) (cond ((= i 0) acc) (#t (loop (- i 1) (+ acc 1)))))))
            (loop 3 0)))))
(check "core aliases under keyword shadowing" '((5 0 none 3) (1 one one 3))
       (list (gc-ck-procedure 5) (gc-ck-procedure 1)))
;; The stdlib's macros had their keywords replaced by core aliases as it
;; loaded (macros_freeze_core_keywords); a template walk that lost a cell
;; there breaks every later use.
(check "stdlib do, case and when after loading" '(3 b 7)
       (list (do ((i 0 (+ i 1))) ((= i 3) i))
             (case 2 ((1) 'a) ((2) 'b) (else 'c))
             (when #t 7)))

;; The VM's variable caches hold cell indices that every collection moves;
;; each collection must drop them. Under stress one lands between nearly
;; every fill and its next use.
(define gcs-x 'global)
(define (gcs-make flag)
  (let ()
    (if flag (define gcs-x (list 'local flag)))
    (lambda () gcs-x)))
(check "cached lookups across activations and collections"
       '(global (local #t) global (local #t))
       (let* ((a (gcs-make #t)) (b (gcs-make #f)))
         (list (b) (a) (b) (a))))
(define (gcs-adder n) (lambda (y) (+ y n)))
(check "closures over many activations" '(11 12 13 14 15)
       (map (lambda (f) (f 10)) (map gcs-adder '(1 2 3 4 5))))
(define (gcs-sum l) (if (null? l) 0 (+ (car l) (gcs-sum (cdr l)))))
(check "assigning a global used through cached call sites" '(6 2)
       (let* ((saved +) (r1 (gcs-sum '(1 2 3))))
         (set! + -)
         (let ((r2 (gcs-sum '(1 2 3))))
           (set! + saved)
           (list r1 r2))))
;; Let bindings in stack slots live on the VM stack between the parameters
;; and the operands. A collection in the middle of a let body has to find and
;; forward them like parameters, and a re-entered continuation restores them.
(define (gc-ls-loop n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (let ((pair (cons i (* i i))) (tag (list 'x i)))
          (gc-flip)
          (let* ((sum (+ (car pair) (cdr pair))) (cell (list sum tag)))
            (loop (+ i 1) (cons cell acc)))))))
(check "let slots survive collections" '((0 (x 0)) (2 (x 1)) (6 (x 2)))
       (gc-ls-loop 3))
(define gc-ls-k #f)
(define (gc-ls-reenter)
  (let ((a (list 1 2)) (b (call/cc (lambda (k) (set! gc-ls-k k) 0))))
    (gc-flip)
    (cons b a)))
(check "re-entered let body after collections" '((0 1 2) (1 1 2) (2 1 2))
       (let ((n 0) (out '()))
         (let ((v (gc-ls-reenter)))
           (set! out (cons v out))
           (set! n (+ n 1))
           (if (< n 3) (gc-ls-k n))
           (reverse out))))
;; Each of these went through code that rooted a local inside a block and
;; kept allocating after the block ended, so a collection wrote through the
;; dead stack slot: a call the compiler cannot inline as a let, a body macro
;; with a custom ellipsis, free locals and a quasiquote, a macro-defining
;; macro, and a procedure whose body macro needs an alias of a local (the
;; expander's fallback walk).
(define (gc-scope-not-inlined)
  (guard (e (#t 'arity))
    ((lambda (a b) (list a b)) 1)))
(define (gc-scope-body-macro x)
  (define-syntax twice
    (syntax-rules ::: ()
      ((_ e :::) (list (list x e) ::: `(x ,x)))))
  (twice 1 2))
(define-syntax gc-scope-def-macro
  (syntax-rules ()
    ((_ name v)
     (define-syntax name
       (syntax-rules ::: () ((_ a :::) (list v a :::)))))))
(gc-scope-def-macro gc-scope-m 0)
(define (gc-scope-placeholder n)
  (let ((k n))
    (define-syntax get-k (syntax-rules () ((_) k)))
    (let ((k 'shadow))
      (lambda () (list k (get-k))))))
(check "block-scoped roots"
       '(arity ((5 1) (5 2) (x 5)) (0 1 2) (shadow 4) #t)
       (list (gc-scope-not-inlined)
             (gc-scope-body-macro 5)
             (gc-scope-m 1 2)
             ((gc-scope-placeholder 4))
             (equal? (char-set #\a #\b) (char-set #\b #\a))))

;; Unassigned letrec variables and internal definitions: the marker is a
;; permanent cell, so it must survive every collection as itself, and the
;; error raised on reading it must be an ordinary, catchable error object.
(define (gc-unassigned thunk)
  (guard (e ((error-object? e) (error-object-message e))) (thunk)))
(define (gc-unassigned-defs flag)
  (define (get) v)
  (define w (if flag (get) (make-list 50 'w)))
  (define v (make-list 50 'v))
  (list (length w) (length (get))))
(check "unassigned variables"
       '("Unassigned variable: y" "Unassigned variable: v" (50 50)
         "Unassigned variable: b" 5 (1 2 3))
       (list (gc-unassigned
              (lambda () (letrec ((x (list 1 2 y)) (y (make-list 9 0))) x)))
             (gc-unassigned (lambda () (gc-unassigned-defs #t)))
             (gc-unassigned-defs #f)
             (gc-unassigned
              (lambda () (letrec* ((a (lambda () b)) (c (a)) (b 1)) c)))
             (letrec ((x (begin (set! x (make-list 5 0)) (length x)))) x)
             (letrec ((a 1) (b (+ a 1)) (c (list a b 3))) c)))
;; Procedural transformers run Scheme code while a unit is being expanded or
;; compiled: the transformer allocates freely, and everything the expander
;; and compiler hold across the call must be rooted.
(define-syntax gc-er-swap!
  (er-macro-transformer
   (lambda (form rename compare)
     (let ((a (cadr form)) (b (caddr form)))
       `(,(rename 'let) ((,(rename 'tmp) ,a))
          (,(rename 'set!) ,a ,b)
          (,(rename 'set!) ,b ,(rename 'tmp)))))))
(define-syntax gc-sc-push
  (sc-macro-transformer
   (lambda (exp env)
     (let ((item (make-syntactic-closure env '() (cadr exp)))
           (lst (make-syntactic-closure env '() (caddr exp))))
       `(set! ,lst (cons ,item ,lst))))))
(define (gc-procedural-macros n)
  (let ((tmp n) (other 0) (l '()) (cons list))
    (gc-er-swap! tmp other)
    (gc-sc-push tmp l)
    (list tmp other l)))
(check "procedural macros" '((0 7 (0)) (0 8 (0)))
       (list (gc-procedural-macros 7)
             (let-syntax ((m (er-macro-transformer
                              (lambda (f r c)
                                `(,(r 'gc-procedural-macros) ,(cadr f))))))
               (m 8))))

(define (gc-capture-fixed-arguments first second third)
  (lambda () (list first second third)))
(define (gc-capture-rest-arguments first . rest)
  (lambda () (cons first rest)))
(check "closures retain environment-backed argument order"
       '(("first" "second" "third") ("first" "second" "third") ("first"))
       (let ((fixed (gc-capture-fixed-arguments
                     (string-copy "first") (string-copy "second")
                     (string-copy "third")))
             (rest (gc-capture-rest-arguments
                    (string-copy "first") (string-copy "second")
                    (string-copy "third")))
             (empty-rest (gc-capture-rest-arguments (string-copy "first"))))
         (list (fixed) (rest) (empty-rest))))

(define (gc-capture-all-arguments . args)
  (lambda () args))
(check "rest-only closures retain fresh arguments across collection"
       '(("one" "two") ())
       (let ((capture (gc-capture-all-arguments
                       (string-copy "one") (string-copy "two")))
             (empty (gc-capture-all-arguments)))
         (list (capture) (empty))))

(define (gc-arity-target first second) (list first second))
(check "arity errors retain the called procedure name across collection"
       '(#t #t)
       (let ((message (gc-unassigned (lambda () (gc-arity-target (string-copy "first"))))))
         (list (and (string-search-forward " gc-arity-target] has been called with 1 argument;" message 0) #t)
               (and (string-search-forward "it requires exactly 2 arguments." message 0) #t))))

(check "inlined rest list keeps stack operands rooted"
       '("a" 10001000 "b" 20002000 "c")
       ((lambda args args) (string-copy "a") (+ 10000000 1000)
        (string-copy "b") (+ 20000000 2000) (string-copy "c")))

(check "first-class list builds from rooted arguments"
       '(() ("first" "second" 10000000 "last"))
       (let ((build list))
         (list (apply build '())
               (apply build (string-copy "first")
                      (list (string-copy "second") (+ 9999999 1)
                            (string-copy "last"))))))

(check "quasiquote retains nested forms when an unquote invokes a continuation"
       '(head (quasiquote #((unquote "value"))) tail)
       (let ((value (string-copy "value")))
         `(head `#(,,value)
                . ,(call/cc (lambda (return) (return (list 'tail)))))))

(check "direct and first-class vector calls keep operands rooted"
       '(#("left" 10000000 "right") #("left" 10000000 "right") #())
       (list (vector (string-copy "left") (+ 9999999 1)
                     (string-copy "right"))
             (apply vector (string-copy "left")
                    (list (+ 9999999 1) (string-copy "right")))
             (apply vector '())))

(check "vector append retains values between empty segments"
       '(#("left" "right") #())
       (list (vector-append #() (vector (string-copy "left")) #()
                            (vector (string-copy "right")) #() #())
             (vector-append #() #())))

(check "string conversions retain temporary multibyte views"
       '((#\λ #\雪) #(#\λ #\雪) ())
       (list (string->list (string-slice (string-copy "aλ雪z") 1 3))
             (string->vector (string-slice (string-copy "aλ雪z") 1 3))
             (string->list (string-slice (string-copy "aλ雪z") 1 3) 2 2)))

(check "case-insensitive comparison preserves folds across a mixed chain"
       '(#t #t #f)
       (list (string-ci=? (string-copy "Straße") (string-copy "STRASSE")
                          (string-copy "straẞe"))
             (string-ci<? (string-copy "ﬀ") "FG" (string-copy "Σ"))
             (string-ci<? (string-copy "ﬀ") "FF")))

(check "large vector literals survive collection across reader chunks"
       #t
       (let ((source (make-vector 140 "middle")))
         (vector-set! source 7 "inline end")
         (vector-set! source 8 "first chunk")
         (vector-set! source 72 "second chunk")
         (vector-set! source 139 "last element")
         (equal? source
                 (read (open-input-string
                        (call-with-output-string
                         (lambda (port) (write source port))))))))

(check "boxing a nested list leaves the enclosing stack operands intact"
       '("prefix" ("first" 10000000 "middle" -20000000 "last") "suffix")
       (list (string-copy "prefix")
             (list (string-copy "first") (+ 9999999 1) (string-copy "middle")
                   (- -19999999 1) (string-copy "last"))
             (string-copy "suffix")))

;; The callee is removed from the VM stack before rest arguments are packed.
;; Collection during that allocation must retain its captured environment.
(check "rest argument packing retains captured environment" '((41 42) 2 3)
       (let ((captured (list 41 42)))
         ((vector-ref (vector (lambda (x . rest) (cons captured rest))) 0)
          1 2 3)))

(check "string joiner retains pieces under collection" '(799 #t #t)
       (let* ((join (string-joiner* 'prefix "[" 'suffix "]" 'infix ","))
              (result (join (make-list 200 "λ"))))
         (list (string-length result)
               (string-prefix? "[λ],[λ]" result)
               (string-suffix? "[λ]" result))))

;; Grapheme-aware clipping returns a view whose backing string must survive.
(check "grapheme padding view survives collection"
       '("x👩\x200d;💻Z" "👩\x200d;💻Z")
       (let* ((source (string-copy "x👩\x200d;💻y"))
              (view (string-pad-left source 2)))
         (gc-flip)
         (string-set! view 3 #\Z)
         (list source view)))

;; Nested import modifiers may allocate while resolving inner names.
(check "nested import modifiers survive collection" '(5 8)
       (let* ((base (list 'only (list 'scheme 'base) '+ '-))
              (inner (list 'prefix base 'inner:))
              (outer (list 'prefix inner 'outer:))
              (spec (list 'rename outer (list 'outer:inner:+ 'sum)))
              (other (list 'only (list 'scheme 'base) 'list '*))
              (env (environment spec other)))
         (eval '(list (sum 2 3) (* 2 4)) env)))

;; Renamed exports and imports must keep a shared binding through collection.
(define-library (gc-stress live-binding)
  (export (rename gc-live-count gc-live-public) gc-live-step!)
  (begin (define gc-live-count 0)
         (define (gc-live-step!) (set! gc-live-count (+ gc-live-count 1)))))
(import (rename (gc-stress live-binding) (gc-live-public gc-live-imported)))
(check "renamed library bindings survive collection" '(0 1 2)
       (let ((before gc-live-imported))
         (gc-live-step!)
         (let ((after gc-live-imported))
           (gc-flip)
           (gc-live-step!)
           (list before after gc-live-imported))))

(check "renamed conditional survives collection in a restricted environment" 42
       (let ((env (environment '(rename (only (scheme base) if) (if choose)))))
         (gc-flip)
         (eval '(choose #t 42 (missing)) env)))

(check "nested environment renames survive collection" '(2 1 #t)
       (let ((env (environment
                   '(rename (prefix (only (scheme base) car cdr) p:)
                            (p:car p:cdr) (p:cdr p:car))
                   '(only (scheme base) quote))))
         (gc-flip)
         (list (eval '(p:car '(1 . 2)) env)
               (eval '(p:cdr '(1 . 2)) env)
               (guard (e (#t #t))
                 (environment
                  '(rename (prefix (only (scheme base) car cdr) p:)
                           (p:car p:cdr)))
                 #f))))

;; (command-line) is the script's own view of its invocation - its name and
;; arguments - without vesper's options. make test-gcstress runs this file as
;; `vesper [--interpreter] gc_stress_tests.scm`.
(check "dense Unicode search results survive collection" (iota 39)
       (string-search-all "λλ" (make-string 40 #\λ)))
(check "vector-map observes heap mutations during collection" '#("a" "z" "c")
       (let ((v (vector (string-copy "a") (string-copy "b")
                        (string-copy "c"))))
         (vector-map (lambda (x)
                       (if (string=? x "a")
                           (begin (vector-set! v 1 (string-copy "z")) (gc-flip)))
                       x)
                     v)))
(check "string-map observes Unicode mutations during collection" "a雪c"
       (let ((s (string-copy "abc")))
         (string-map (lambda (ch)
                       (if (char=? ch #\a)
                           (begin (string-set! s 1 #\雪) (gc-flip)))
                       ch)
                     s)))
(check "string predicates observe Unicode mutations during collection" '(#\雪 #f)
       (let ((a (string-copy "abc")) (b (string-copy "abc")))
         (list (string-any (lambda (ch)
                             (if (char=? ch #\a)
                                 (begin (string-set! a 1 #\雪) (gc-flip)))
                             (and (char=? ch #\雪) ch)) a)
               (string-every (lambda (ch)
                               (if (char=? ch #\a)
                                   (begin (string-set! b 1 #\雪) (gc-flip)))
                               (not (char=? ch #\雪))) b))))
(check "multi-vector mapping retains heap arguments under collection"
       '#("a1" "b2" "c3")
       (vector-map string-append
                   (vector (string-copy "a") (string-copy "b") (string-copy "c"))
                   (vector (string-copy "1") (string-copy "2") (string-copy "3"))))
(check "incremental character-set traversal survives collection" '(2 #\b)
       (let ((set (char-set #\a #\b #\c)))
         (list (char-set-count (lambda (ch) (gc-flip) (not (char=? ch #\b))) set)
               (char-set-any (lambda (ch) (gc-flip) (and (char=? ch #\b) ch)) set))))
(check "incremental character-set map and filter survive collection"
       '((#\A #\B #\C) (#\a #\c))
       (let ((set (char-set #\a #\b #\c)))
         (list (char-set->list
                (char-set-map (lambda (ch) (gc-flip) (char-upcase ch)) set))
               (char-set->list
                (char-set-filter (lambda (ch) (gc-flip) (not (char=? ch #\b)))
                                 set)))))
(check "character-set range comparisons survive collection" '(#t #f #t)
       (let ((left (char-set '(10 . 20) '(30 . 40)))
             (cover (char-set '(0 . 25) '(28 . 45)))
             (gap (char-set '(0 . 15) '(16 . 45))))
         (gc-flip)
         (list (char-set<= left cover) (char-set<= left gap)
               (char-set=? left (char-set-copy left)))))
(check "character-set range operations survive collection"
       '(((5 . 10) (12 . 20)) ((0 . 5) (10 . 12)))
       (let ((left (char-set '(0 . 20)))
             (right (char-set '(5 . 10) '(12 . 25))))
         (gc-flip)
         (list (char-set->code-points (char-set-intersection left right))
               (char-set->code-points (char-set-difference left right)))))
(check "finite character-set xor survives collection" '((0 . 5) (10 . 15))
       (let ((a (char-set '(0 . 10))) (b (char-set '(5 . 15))))
         (gc-flip)
         (char-set->code-points (char-set-xor a b))))
(check "long Unicode search results survive collection" '(0 1 2)
       (string-search-all (make-string 129 #\λ) (make-string 131 #\λ)))
(check "Unicode affixes of mutable views survive collection" '(#t #t #f #t)
       (let* ((parent (string-copy "xλ雪y"))
              (view (string-slice parent 1 3)))
         (gc-flip)
         (let ((before (list (string-prefix? "λ" view)
                             (string-suffix? "雪" view))))
           (string-set! parent 1 #\😀)
           (gc-flip)
           (append before (list (string-prefix? "λ" view)
                                (string-prefix? "😀" view))))))
(check "duplicate parameter bindings restore after collection" '("first" "old")
       (let ((p (make-parameter (string-copy "old"))))
         (let ((inside (parameterize ((p (string-copy "first"))
                                      (p (string-copy "second")))
                         (gc-flip)
                         (p))))
           (list inside (p)))))
(check "command-line holds the script, not interpreter options" #t
       (let* ((line (command-line))
              (name (car line))
              (suffix "gc_stress_tests.scm"))
         (and (not (member "--interpreter" line))
              (>= (string-length name) (string-length suffix))
              (string=? suffix
                        (substring name (- (string-length name)
                                           (string-length suffix))
                                   (string-length name))))))

(check "optional lambda rewrite survives collection and shadowing"
       '(outer 1 2 (3 4))
       (let ((%optargs 'outer) (pair? #f) (car #f) (cdr #f))
         ((lambda (#!optional a b #!rest rest)
            (gc-flip)
            (list %optargs a b rest))
          1 2 3 4)))

(check "repeated eval of optional formals survives collection"
       '(1 2 3)
       (let ((form '(lambda (#!optional x) x))
             (env (interaction-environment)))
         (let ((first ((eval form env) 1)))
           (gc-flip)
           (let ((second ((eval form env) 2)))
             (gc-flip)
             (list first second ((eval form env) 3))))))

(check "optional procedure arity survives collection"
       '((0 . 2) (1 . 2) (1 . #f))
       (let ((a (lambda (#!optional x y) x))
             (b (lambda (x #!optional y) x))
             (c (lambda (x #!optional y #!rest rest) rest)))
         (gc-flip)
         (map procedure-arity (list a b c))))

(check "default object and lambda markers keep their identity under collection"
       '(#t #t #t "(#!default #!optional #!rest)")
       (let* ((f (lambda (#!optional o) o))
              (held (list (f) '#!optional '#!rest)))
         (gc-flip)
         (list (default-object? (car held))
               (eq? (cadr held) #!optional)
               (default-object? (f))
               (write-to-string held))))

(check "exact zero keeps intermediate multiplication order under collection"
       '(#t #t #t)
       (let ((huge (expt 2 2000)))
         (list (eqv? (* 0 huge 1.0) 0)
               (eqv? (* huge 0 1.0) 0)
               (nan? (* huge 1.0 0)))))

(check "multi-factor imaginary products keep their shape under collection"
       '(#t #f)
       (let ((n (make-rectangular 0 +nan.0))
             (i (make-rectangular 0 1.0)))
         (list (real? (* 1 n i)) (real? (* 1 i n)))))

;; User code runs in a frame of its own in front of the stdlib's. Both
;; environments, and the frame index kept for the user frame, move with
;; every collection; lookups and assignments through the VM's caches have
;; to keep finding the right frame's binding.
(define gs-saved-any any)
(define (any x) (list 'user-any x))
(define gs-counter 0)
(check "user shadowing and assignment of stdlib names under collection"
       '((user-any 1) (b a) 200 sys)
       (begin
         (eval '(define gs-sys-only 'sys) system-global-environment)
         (do ((i 0 (+ i 1))) ((= i 200))
           (set! gs-counter (+ gs-counter 1))
           (set! char-ascii? char-ascii?)
           (list-copy '(1 2 3)))
         (list (any 1) (lset-union eq? '(a) '(b)) gs-counter gs-sys-only)))
(set! any gs-saved-any)

;; set! through the VM's inline cache writes the value cell it cached, and
;; that cell is not a collector root: every collection moves it and must
;; retire the entry. Each assignment boxes its value, so a stressed run
;; collects between the lookup and the write as well. Defining the stdlib
;; name in the user frame half way must redirect the same instruction.
(define gs-set-user 0)
(eval '(define gs-set-sys 0) system-global-environment)
(define (gs-set-loop n)
  (let ((local 0))
    (do ((i 0 (+ i 1))) ((= i n) local)
      (set! gs-set-user (+ gs-set-user 1))
      (set! gs-set-sys (+ gs-set-sys 2))
      (set! local (+ local 3))
      (list-copy '(1 2 3)))))
(define gs-set-first (gs-set-loop 50))
(define gs-set-sys 1000)
(define gs-set-second (gs-set-loop 50))
(check "set! in a loop assigns the moved binding under collection"
       '(150 150 100 1100 100)
       (list gs-set-first gs-set-second gs-set-user gs-set-sys
             (eval 'gs-set-sys system-global-environment)))

;; A user macro's alias of a stdlib name is moved, in place, onto the binding
;; a later top-level define gives the user frame. The alias is old by then
;; and the new binding young, so the move has to reach the collector's
;; remembered set, or the next minor collection loses the binding.
(define-syntax gs-xc (syntax-rules () ((_ a) (xcons a 'tail))))
(define (gs-use-xc) (gs-xc 1))
(define gs-xc-before (gs-use-xc))
(do ((i 0 (+ i 1))) ((= i 200)) (list-copy '(1 2 3 4 5 6 7 8)))
(define gs-saved-xcons xcons)
(define (xcons a b) (list 'user-xcons a b))
(check "a user macro's alias follows a shadowing define under collection"
       '((tail . 1) (user-xcons 1 tail) (user-xcons 2 tail))
       (begin
         (do ((i 0 (+ i 1))) ((= i 200)) (list-copy '(1 2 3 4 5 6 7 8)))
         (list gs-xc-before (gs-use-xc) (gs-xc 2))))
(set! xcons gs-saved-xcons)

;; The integrated primitives' original values live in an environment of their
;; own, which both collectors forward: under collection the library keeps
;; reaching car and cdr through it after a user set! of both.
(define gs-saved-car car)
(define gs-saved-cdr cdr)
(set! car (lambda (x) 'z))
(set! cdr (lambda (x) 'w))
(define gs-integrated
  (let loop ((i 0) (acc '()))
    (if (= i 50)
        acc
        (loop (+ i 1)
              (list (map (lambda (x) (* x 2)) (list-copy '(1 2 3 4)))
                    (length (list-copy '(1 2 3)))
                    (car '(1)) (cdr '(1)))))))
(set! car gs-saved-car)
(set! cdr gs-saved-cdr)
(check "the library keeps its car and cdr under collection after a user set!"
       '((2 4 6 8) 3 z w) gs-integrated)

(newline)
(display "GC stress tests: ")
(display (if (= failures 0) "all passed" "FAILURES"))
(newline)
(if (> failures 0) (exit 1))
