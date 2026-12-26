;;; Property-Based Tests for Scheme Interpreter
;;; Uses random generation to test invariants

;; Set random seed for reproducibility
(random-seed! 12345)

;; Configuration
(define *num-tests* 200)
(define *max-list-size* 30)
(define *max-int* 5000)

;; Test framework
(define *passed* 0)
(define *failed* 0)
(define *total-checks* 0)

(define (check name property-fn generator-fn)
  (let loop ((i 0) (failed-inputs '()))
    (if (>= i *num-tests*)
        (if (null? failed-inputs)
            (begin
              (set! *passed* (+ *passed* 1))
              (display "  PASS: ") (display name) 
              (display " (") (display *num-tests*) (display " tests)")
              (newline))
            (begin
              (set! *failed* (+ *failed* 1))
              (display "  FAIL: ") (display name)
              (display " - failed on: ") (display (car failed-inputs))
              (newline)))
        (let* ((input (generator-fn))
               (result (property-fn input)))
          (set! *total-checks* (+ *total-checks* 1))
          (if result
              (loop (+ i 1) failed-inputs)
              (loop (+ i 1) (cons input failed-inputs)))))))

;; Generators
(define (gen-int)
  (- (random-integer (* 2 *max-int*)) *max-int*))

(define (gen-nat)
  (random-integer *max-int*))

(define (gen-positive)
  (+ 1 (random-integer (- *max-int* 1))))

(define (gen-list gen-elem)
  (lambda ()
    (let ((len (random-integer *max-list-size*)))
      (let loop ((i 0) (acc '()))
        (if (>= i len)
            acc
            (loop (+ i 1) (cons (gen-elem) acc)))))))

(define (gen-nonempty-list gen-elem)
  (lambda ()
    (let ((len (+ 1 (random-integer (- *max-list-size* 1)))))
      (let loop ((i 0) (acc '()))
        (if (>= i len)
            acc
            (loop (+ i 1) (cons (gen-elem) acc)))))))

(define (gen-pair gen-a gen-b)
  (lambda ()
    (cons (gen-a) (gen-b))))

;; ============================================================================
;; Arithmetic Properties
;; ============================================================================

(display "=== Arithmetic Properties ===\n")

(check "addition is commutative"
  (lambda (p) (= (+ (car p) (cdr p)) (+ (cdr p) (car p))))
  (gen-pair gen-int gen-int))

(check "addition is associative"
  (lambda (t) 
    (let ((a (car t)) (b (cadr t)) (c (caddr t)))
      (= (+ (+ a b) c) (+ a (+ b c)))))
  (lambda () (list (gen-int) (gen-int) (gen-int))))

(check "multiplication is commutative"
  (lambda (p) (= (* (car p) (cdr p)) (* (cdr p) (car p))))
  (gen-pair gen-int gen-int))

(check "multiplication distributes over addition"
  (lambda (t)
    (let ((a (car t)) (b (cadr t)) (c (caddr t)))
      (= (* a (+ b c)) (+ (* a b) (* a c)))))
  (lambda () (list (gen-int) (gen-int) (gen-int))))

(check "x + 0 = x"
  (lambda (x) (= (+ x 0) x))
  gen-int)

(check "x * 1 = x"
  (lambda (x) (= (* x 1) x))
  gen-int)

(check "x * 0 = 0"
  (lambda (x) (= (* x 0) 0))
  gen-int)

(check "x - x = 0"
  (lambda (x) (= (- x x) 0))
  gen-int)

(check "negation: (- (- x)) = x"
  (lambda (x) (= (- (- x)) x))
  gen-int)

(check "abs is non-negative"
  (lambda (x) (>= (abs x) 0))
  gen-int)

(check "abs(x) = abs(-x)"
  (lambda (x) (= (abs x) (abs (- x))))
  gen-int)

;; ============================================================================
;; List Properties
;; ============================================================================

(display "\n=== List Properties ===\n")

(check "length is non-negative"
  (lambda (lst) (>= (length lst) 0))
  (gen-list gen-int))

(check "reverse preserves length"
  (lambda (lst) (= (length (reverse lst)) (length lst)))
  (gen-list gen-int))

(check "reverse(reverse(x)) = x"
  (lambda (lst) (equal? (reverse (reverse lst)) lst))
  (gen-list gen-int))

(check "append length is sum of lengths"
  (lambda (p)
    (let ((a (car p)) (b (cdr p)))
      (= (length (append a b)) (+ (length a) (length b)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "append '() x = x"
  (lambda (lst) (equal? (append '() lst) lst))
  (gen-list gen-int))

(check "append x '() = x"
  (lambda (lst) (equal? (append lst '()) lst))
  (gen-list gen-int))

(check "map preserves length"
  (lambda (lst) (= (length (map (lambda (x) (* x 2)) lst)) (length lst)))
  (gen-list gen-int))

(check "filter result <= original length"
  (lambda (lst) (<= (length (filter even? lst)) (length lst)))
  (gen-list gen-int))

(check "car of cons is first element"
  (lambda (p) (equal? (car (cons (car p) (cdr p))) (car p)))
  (gen-pair gen-int (gen-list gen-int)))

(check "cdr of cons is second element"
  (lambda (p) (equal? (cdr (cons (car p) (cdr p))) (cdr p)))
  (gen-pair gen-int (gen-list gen-int)))

;; ============================================================================
;; Comparison Properties
;; ============================================================================

(display "\n=== Comparison Properties ===\n")

(check "x = x (reflexive)"
  (lambda (x) (= x x))
  gen-int)

(check "if x < y then not y < x"
  (lambda (p)
    (let ((x (car p)) (y (cdr p)))
      (if (< x y) (not (< y x)) #t)))
  (gen-pair gen-int gen-int))

(check "exactly one of <, =, > holds"
  (lambda (p)
    (let ((x (car p)) (y (cdr p)))
      (= 1 (+ (if (< x y) 1 0)
              (if (= x y) 1 0)
              (if (> x y) 1 0)))))
  (gen-pair gen-int gen-int))

(check "min(x,y) <= x and min(x,y) <= y"
  (lambda (p)
    (let ((x (car p)) (y (cdr p)) (m (min (car p) (cdr p))))
      (and (<= m x) (<= m y))))
  (gen-pair gen-int gen-int))

(check "max(x,y) >= x and max(x,y) >= y"
  (lambda (p)
    (let ((x (car p)) (y (cdr p)) (m (max (car p) (cdr p))))
      (and (>= m x) (>= m y))))
  (gen-pair gen-int gen-int))

;; ============================================================================
;; Division Properties
;; ============================================================================

(display "\n=== Division Properties ===\n")

(check "quotient * divisor + remainder = dividend"
  (lambda (p)
    (let ((a (car p)) (b (cdr p)))
      (if (= b 0)
          #t  ; skip division by zero
          (= a (+ (* (quotient a b) b) (remainder a b))))))
  (gen-pair gen-int gen-int))

(check "modulo result has same sign as divisor"
  (lambda (p)
    (let ((a (car p)) (b (cdr p)))
      (if (= b 0)
          #t
          (let ((m (modulo a b)))
            (or (= m 0)
                (if (> b 0) (> m 0) (< m 0)))))))
  (gen-pair gen-int gen-int))

(check "gcd divides both arguments"
  (lambda (p)
    (let ((a (car p)) (b (cdr p)))
      (if (and (= a 0) (= b 0))
          #t
          (let ((g (gcd a b)))
            (and (= (modulo a g) 0)
                 (= (modulo b g) 0))))))
  (gen-pair gen-int gen-int))

;; ============================================================================
;; String Properties
;; ============================================================================

(display "\n=== String Properties ===\n")

(define (gen-string)
  (list->string 
    (let ((len (random-integer 20)))
      (let loop ((i 0) (acc '()))
        (if (>= i len)
            acc
            (loop (+ i 1) 
                  (cons (integer->char (+ 97 (random-integer 26))) acc)))))))

(check "string-length of string->list equals list length"
  (lambda (s) (= (string-length s) (length (string->list s))))
  gen-string)

(check "list->string(string->list(s)) = s"
  (lambda (s) (string=? (list->string (string->list s)) s))
  gen-string)

(check "string-append length is sum"
  (lambda (p)
    (let ((a (car p)) (b (cdr p)))
      (= (string-length (string-append a b))
         (+ (string-length a) (string-length b)))))
  (gen-pair gen-string gen-string))

(define (gen-search-case)
  (define (text-of-length n)
    (list->string
     (let loop ((n n) (chars '()))
       (if (= n 0) chars
           (loop (- n 1)
                 (cons (vector-ref '#(#\a #\b #\λ #\雪 #\𝄞)
                                   (random-integer 5))
                       chars))))))
  (let* ((text (text-of-length (random-integer 20)))
         (needle (text-of-length (+ 1 (random-integer 5))))
         (start (random-integer (+ 1 (string-length text))))
         (end (+ start (random-integer (+ 1 (- (string-length text) start))))))
    (list text needle start end)))

(define (search-agrees-with-oracle? input)
    (let* ((text (car input)) (needle (cadr input))
           (start (caddr input)) (end (cadddr input))
           (width (string-length needle)))
      (let loop ((i start) (first #f) (last #f) (matches '()))
        (if (> (+ i width) end)
            (and (equal? first (string-search-forward needle text start end))
                 (equal? last (string-search-backward needle text start end))
                 (equal? (reverse matches)
                         (string-search-all needle text start end)))
            (let ((matches? (string=? needle (substring text i (+ i width)))))
              (loop (+ i 1)
                    (if (and matches? (not first)) i first)
                    (if matches? i last)
                    (if matches? (cons i matches) matches)))))))

(check "bounded UTF-8 search agrees with a character-based oracle"
  search-agrees-with-oracle?
  gen-search-case)

(check "bounded character search agrees with a character-based oracle"
  (lambda (input)
    (let ((text (car input)) (char (string-ref (cadr input) 0))
          (start (caddr input)) (end (cadddr input)))
      (let loop ((i start) (first #f) (last #f))
        (if (= i end)
            (and (equal? first (string-find-next-char text char start end))
                 (equal? last (string-find-previous-char text char start end)))
            (let ((match? (char=? (string-ref text i) char)))
              (loop (+ i 1) (if (and match? (not first)) i first)
                    (if match? i last)))))))
  gen-search-case)

(define (gen-long-search-case)
  (let* ((text (list->string
                (let loop ((n 150) (chars '()))
                  (if (= n 0) chars
                      (loop (- n 1)
                            (cons (vector-ref '#(#\a #\a #\b #\λ)
                                              (random-integer 4))
                                  chars))))))
         (width (+ 65 (random-integer 16)))
         (offset (random-integer (+ 1 (- 150 width))))
         (needle (string-copy (substring text offset (+ offset width))))
         (start (random-integer 10)))
    (if (= (random-integer 2) 0)
        (string-set! needle (- width 1) #\雪))
    (list text needle start 150)))

(check "long bounded UTF-8 search agrees with a character-based oracle"
  search-agrees-with-oracle?
  gen-long-search-case)

(define (gen-slice-mutations)
  (list (random-integer 4) (random-integer 8)
        (vector-ref '#(#\a #\λ #\雪 #\𝄞) (random-integer 4))
        (vector-ref '#(#\b #\é #\中 #\😀) (random-integer 4))))

(check "mutable UTF-8 slices track changes through overlapping views"
  (lambda (inputs)
    (let* ((source (string-copy "aλ雪𝄞bcéx"))
           (model (string->vector source))
           (view (string-slice source 2 6))
           (sibling (string-slice source 1 7))
           (view-index (car inputs))
           (source-index (cadr inputs))
           (first (caddr inputs))
           (second (cadddr inputs)))
      (string-set! view view-index first)
      (vector-set! model (+ 2 view-index) first)
      (string-set! source source-index second)
      (vector-set! model source-index second)
      (and (string=? source (vector->string model))
           (string=? view (vector->string model 2 6))
           (string=? sibling (vector->string model 1 7)))))
  gen-slice-mutations)

;; Duplicate starts and nested intervals exercise both sides of the view tree.
;; A vector models the underlying characters independently of byte offsets.
(check "nested slices agree with the parent after repeated Unicode edits"
  (lambda (edits)
    (let* ((parent (make-string 32 #\a))
           (model (make-vector 32 #\a))
           (ranges '((0 32) (4 28) (4 7) (4 4) (0 9) (9 12) (7 28)
                     (7 21) (15 19) (0 2) (31 32) (5 9) (12 16)))
           (slices (map (lambda (r) (string-slice parent (car r) (cadr r)))
                        ranges))
           (nested (string-slice (cadr slices) 3 20)))
      (let loop ((rest edits))
        (if (null? rest)
            (and (string=? parent (vector->string model))
                 (string=? nested (vector->string model 7 24))
                 (every (lambda (s r)
                          (string=? s (vector->string model (car r) (cadr r))))
                        slices ranges))
            (let* ((edit (car rest))
                   (i (car edit))
                   (ch (cdr edit)))
              (if (and (<= 7 i) (< i 24))
                  (string-set! nested (- i 7) ch)
                  (string-set! parent i ch))
              (vector-set! model i ch)
              (loop (cdr rest)))))))
  (lambda ()
    (list-tabulate 24
      (lambda (i)
        (cons (random-integer 32)
              (vector-ref '#(#\λ #\雪 #\b #\𝄞) (random-integer 4)))))))

(define (gen-overlapping-string-copy)
  (let* ((count (random-integer 9))
         (limit (+ 1 (- 8 count))))
    (list (random-integer limit) (random-integer limit) count)))

(check "overlapping UTF-8 view copies agree with a character snapshot"
  (lambda (input)
    (let* ((from (car input))
           (to (cadr input))
           (count (caddr input))
           (source (string-copy "aλ雪𝄞bcéx"))
           (model (string->vector source))
           (snapshot (vector-copy model))
           (view (string-slice source from (+ from count)))
           (next (string-copy! source to view)))
      (vector-copy! model to snapshot from (+ from count))
      (and (= next (+ to count)) (string=? source (vector->string model)))))
  gen-overlapping-string-copy)

(check "mixed UTF-8 fills and copies preserve slice and index contents"
  (lambda (edits)
    (let* ((s (string-copy "aλ雪𝄞bcéx"))
           (slice (string-slice s 1 7))
           (model (string->vector s)))
      (let loop ((rest edits))
        (if (null? rest)
            #t
            (let* ((edit (car rest))
                   (from (car edit))
                   (to (cadr edit))
                   (n (caddr edit))
                   (fill (cadddr edit)))
              (if fill
                  (begin (string-fill! s fill to (+ to n))
                         (vector-fill! model fill to (+ to n)))
                  (begin (string-copy! s to s from (+ from n))
                         (vector-copy! model to (vector-copy model) from (+ from n))))
              (and (= (string-length s) 8)
                   (string=? s (vector->string model))
                   (string=? slice (vector->string model 1 7))
                   (char=? (string-ref s 5) (vector-ref model 5))
                   (loop (cdr rest))))))))
  (lambda ()
    (list-tabulate 16
      (lambda (i)
        (append (gen-overlapping-string-copy)
                (list (and (even? i)
                           (vector-ref '#(#\a #\λ #\雪 #\𝄞) (random-integer 4)))))))))

(define (gen-char-set-ranges)
  (let loop ((n 5) (ranges '()))
    (if (= n 0)
        (apply char-set ranges)
        (let ((a (random-integer 129)) (b (random-integer 129)))
          (loop (- n 1) (cons (cons (min a b) (max a b)) ranges))))))

(check "character-set range comparisons agree with member enumeration"
  (lambda (sets)
    (let* ((left (car sets)) (right (cdr sets))
           (left-in-right (every (lambda (ch) (char-set-contains? right ch))
                                 (char-set->list left)))
           (right-in-left (every (lambda (ch) (char-set-contains? left ch))
                                 (char-set->list right))))
      (and (eq? (char-set<= left right) left-in-right)
           (eq? (char-set=? left right) (and left-in-right right-in-left)))))
  (gen-pair gen-char-set-ranges gen-char-set-ranges))

(check "character-set range operations agree with membership"
  (lambda (sets)
    (let* ((left (car sets)) (right (cdr sets))
           (union (char-set-union left right))
           (intersection (char-set-intersection left right))
           (difference (char-set-difference left right)))
      (let loop ((code 0))
        (or (= code 129)
            (let ((a (code-point-in-set? code left))
                  (b (code-point-in-set? code right)))
              (and (eq? (code-point-in-set? code union) (or a b))
                   (eq? (code-point-in-set? code intersection) (and a b))
                   (eq? (code-point-in-set? code difference) (and a (not b)))
                   (loop (+ code 1))))))))
  (gen-pair gen-char-set-ranges gen-char-set-ranges))

(check "character-set insertion agrees with membership and preserves its input"
  (lambda (input)
    (let* ((set (car input)) (added (cdr input))
           (result (char-set-adjoin set (integer->char added))))
      (let loop ((code 0))
        (or (= code 129)
            (let ((original (code-point-in-set? code set)))
              (and (eq? (code-point-in-set? code result)
                        (or original (= code added)))
                   (loop (+ code 1))))))))
  (gen-pair gen-char-set-ranges (lambda () (random-integer 129))))

(check "batch character-set insertion agrees with membership"
  (lambda (input)
    (let* ((set (car input)) (codes (cdr input))
           (result (apply char-set-adjoin set (map integer->char codes))))
      (let loop ((code 0))
        (or (= code 129)
            (and (eq? (code-point-in-set? code result)
                      (or (code-point-in-set? code set)
                          (not (not (memv code codes)))))
                 (loop (+ code 1)))))))
  (gen-pair gen-char-set-ranges
            (lambda ()
              (let loop ((n 12) (codes '()))
                (if (= n 0) codes
                    (loop (- n 1) (cons (random-integer 129) codes)))))))

(check "mixed character-set operations agree with membership"
  (lambda (sets)
    (let* ((left (car sets)) (right (cdr sets))
           (intersection (char-set-intersection char-set:letter left right))
           (difference (char-set-difference left char-set:letter right))
           (xor (char-set-xor left char-set:letter)))
      (let loop ((code 0))
        (or (= code 129)
            (let ((a (code-point-in-set? code left))
                  (b (code-point-in-set? code right))
                  (p (code-point-in-set? code char-set:letter)))
              (and (eq? (code-point-in-set? code intersection) (and a b p))
                   (eq? (code-point-in-set? code difference)
                        (and a (not b) (not p)))
                   (eq? (code-point-in-set? code xor) (if a (not p) p))
                   (loop (+ code 1))))))))
  (gen-pair gen-char-set-ranges gen-char-set-ranges))

(check "finite character-set xor agrees with parity"
  (lambda (sets)
    (let* ((a (car sets)) (b (cadr sets)) (c (caddr sets))
           (result (char-set-xor a b c)))
      (let loop ((code 0))
        (or (= code 129)
            (let* ((x (code-point-in-set? code a))
                   (y (code-point-in-set? code b))
                   (z (code-point-in-set? code c))
                   (expected (if x (if y z (not z)) (if y (not z) z))))
              (and (eq? (code-point-in-set? code result) expected)
                   (loop (+ code 1))))))))
  (lambda () (list (gen-char-set-ranges) (gen-char-set-ranges)
                   (gen-char-set-ranges))))

;; ============================================================================
;; Vector Properties  
;; ============================================================================

(display "\n=== Vector Properties ===\n")

(define (gen-vector)
  (let ((len (random-integer 30)))
    (let ((v (make-vector len 0)))
      (let loop ((i 0))
        (if (>= i len)
            v
            (begin
              (vector-set! v i (gen-int))
              (loop (+ i 1))))))))

(check "vector-length of list->vector equals list length"
  (lambda (lst) (= (vector-length (list->vector lst)) (length lst)))
  (gen-list gen-int))

(check "vector->list(list->vector(x)) = x"
  (lambda (lst) (equal? (vector->list (list->vector lst)) lst))
  (gen-list gen-int))

(check "list->vector(vector->list(v)) equals v element-wise"
  (lambda (v)
    (let ((v2 (list->vector (vector->list v))))
      (let loop ((i 0))
        (if (>= i (vector-length v))
            #t
            (if (= (vector-ref v i) (vector-ref v2 i))
                (loop (+ i 1))
                #f)))))
  gen-vector)

;; ============================================================================
;; Higher-Order Function Properties
;; ============================================================================

(display "\n=== Higher-Order Function Properties ===\n")

(check "map id = id"
  (lambda (lst) (equal? (map (lambda (x) x) lst) lst))
  (gen-list gen-int))

(check "map(f, map(g, x)) = map(compose f g, x)"
  (lambda (lst)
    (let ((f (lambda (x) (* x 2)))
          (g (lambda (x) (+ x 1))))
      (equal? (map f (map g lst))
              (map (lambda (x) (f (g x))) lst))))
  (gen-list gen-int))

(check "filter true keeps all"
  (lambda (lst) (equal? (filter (lambda (x) #t) lst) lst))
  (gen-list gen-int))

(check "filter false keeps none"
  (lambda (lst) (null? (filter (lambda (x) #f) lst)))
  (gen-list gen-int))

(check "fold-right cons '() = identity"
  (lambda (lst) (equal? (fold-right cons '() lst) lst))
  (gen-list gen-int))

(check "fold + 0 = sum"
  (lambda (lst)
    (let ((sum (fold + 0 lst)))
      (= sum (apply + (cons 0 lst)))))
  (gen-list gen-int))

;; ============================================================================
;; Map Properties (comprehensive functor laws)
;; ============================================================================

(display "\n=== Map Properties ===\n")

;; Already tested above: map id = id, map composition

(check "map length preservation"
  (lambda (lst)
    (= (length (map (lambda (x) (* x 2)) lst)) (length lst)))
  (gen-list gen-int))

(check "map pointwise correctness"
  (lambda (lst)
    (let ((f (lambda (x) (+ x 10)))
          (result (map (lambda (x) (+ x 10)) lst)))
      (let loop ((i 0) (xs lst) (ys result))
        (cond ((null? xs) (null? ys))
              ((null? ys) #f)
              ((not (= (f (car xs)) (car ys))) #f)
              (else (loop (+ i 1) (cdr xs) (cdr ys)))))))
  (gen-list gen-int))

(check "map distributes over append"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p))
          (f (lambda (x) (* x 2))))
      (equal? (map f (append xs ys))
              (append (map f xs) (map f ys)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "map interaction with reverse"
  (lambda (lst)
    (let ((f (lambda (x) (* x 2))))
      (equal? (map f (reverse lst))
              (reverse (map f lst)))))
  (gen-list gen-int))

(check "map interaction with filter"
  (lambda (lst)
    (let ((f (lambda (x) (* x 2)))
          (p (lambda (x) (even? x))))
      (equal? (filter p (map f lst))
              (map f (filter (lambda (x) (p (f x))) lst)))))
  (gen-list gen-int))

;; Multi-list map
(check "map with two lists - length is minimum"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)))
      (= (length (map + xs ys))
         (min (length xs) (length ys)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "map with two lists - pointwise correctness"
  (lambda (p)
    (let* ((xs (car p)) (ys (cdr p))
           (result (map + xs ys))
           (minlen (min (length xs) (length ys))))
      (let loop ((i 0) (xs xs) (ys ys) (rs result))
        (if (>= i minlen)
            (null? rs)
            (and (not (null? rs))
                 (= (car rs) (+ (car xs) (car ys)))
                 (loop (+ i 1) (cdr xs) (cdr ys) (cdr rs)))))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

;; ============================================================================
;; Filter Properties
;; ============================================================================

(display "\n=== Filter Properties ===\n")

;; Already tested: filter true, filter false

(check "filter keeps only matching elements"
  (lambda (lst)
    (let ((result (filter even? lst)))
      (let loop ((xs result))
        (if (null? xs) #t
            (and (even? (car xs)) (loop (cdr xs)))))))
  (gen-list gen-int))

(check "filter preserves order (subsequence)"
  (lambda (lst)
    (let ((result (filter even? lst)))
      (let loop ((orig lst) (filt result))
        (cond ((null? filt) #t)
              ((null? orig) #f)
              ((= (car orig) (car filt)) (loop (cdr orig) (cdr filt)))
              (else (loop (cdr orig) filt))))))
  (gen-list gen-int))

(check "filter is idempotent"
  (lambda (lst)
    (equal? (filter even? (filter even? lst))
            (filter even? lst)))
  (gen-list gen-int))

(check "filter distributes over append"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)))
      (equal? (filter even? (append xs ys))
              (append (filter even? xs) (filter even? ys)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "filter + negated filter = full length"
  (lambda (lst)
    (= (+ (length (filter even? lst))
          (length (filter odd? lst)))
       (length lst)))
  (gen-list gen-int))

(check "filter matches spec"
  (lambda (lst)
    (letrec ((filter-spec (lambda (p xs)
               (if (null? xs) '()
                   (if (p (car xs))
                       (cons (car xs) (filter-spec p (cdr xs)))
                       (filter-spec p (cdr xs)))))))
      (equal? (filter even? lst)
              (filter-spec even? lst))))
  (gen-list gen-int))

;; ============================================================================
;; Append Properties
;; ============================================================================

(display "\n=== Append Properties ===\n")

;; Already tested above: append length is sum

(check "append '() x = x"
  (lambda (lst) (equal? (append '() lst) lst))
  (gen-list gen-int))

(check "append x '() = x"
  (lambda (lst) (equal? (append lst '()) lst))
  (gen-list gen-int))

(check "append is associative"
  (lambda (t)
    (let ((xs (car t)) (ys (cadr t)) (zs (caddr t)))
      (equal? (append (append xs ys) zs)
              (append xs (append ys zs)))))
  (lambda () (list ((gen-list gen-int)) ((gen-list gen-int)) ((gen-list gen-int)))))

(check "append head is first list's head"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)))
      (if (null? xs)
          #t
          (= (car (append xs ys)) (car xs)))))
  (gen-pair (gen-nonempty-list gen-int) (gen-list gen-int)))

(check "append tail recursion"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)))
      (if (null? xs)
          (equal? (append xs ys) ys)
          (equal? (cdr (append xs ys))
                  (append (cdr xs) ys)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "reverse(append xs ys) = append(reverse ys, reverse xs)"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)))
      (equal? (reverse (append xs ys))
              (append (reverse ys) (reverse xs)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

;; ============================================================================
;; GC Stress Properties (tests that GC preserves values)
;; ============================================================================

(display "\n=== GC Stress Properties ===\n")

(check "deeply nested list survives operations"
  (lambda (lst)
    (let* ((nested (map list (map list lst)))
           (len1 (length nested))
           (flattened (apply append (apply append nested)))
           (len2 (length flattened)))
      (= len2 (length lst))))
  (gen-list gen-int))

(check "closure captures survive allocation"
  (lambda (vals)
    (let ((closures (map (lambda (x) (lambda () x)) vals)))
      ;; Force allocation between closure creation and use
      (let ((filler (make-list 1000)))
        (equal? vals (map (lambda (f) (f)) closures)))))
  (gen-list gen-int))

(check "continuation values preserved across GC"
  (lambda (n)
    (let ((result 0))
      (call/cc
        (lambda (k)
          ;; Force allocation
          (let ((filler (make-list 500)))
            (set! result n)
            (k n))))
      (= result n)))
  gen-int)

;; ============================================================================
;; Append Spine/Sharing Properties
;; ============================================================================

(display "\n=== Append Spine/Sharing Properties ===\n")

(check "append preserves prefix"
  (lambda (p)
    (let ((xs (car p)) (ys (cdr p)) (zs (append (car p) (cdr p))))
      (let loop ((a xs) (b zs))
        (cond ((null? a) #t)
              ((null? b) #f)
              ((equal? (car a) (car b)) (loop (cdr a) (cdr b)))
              (else #f)))))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "append preserves suffix"
  (lambda (p)
    (let* ((xs (car p)) (ys (cdr p))
           (zs (append xs ys)))
      (equal? (list-tail zs (length xs)) ys)))
  (gen-pair (gen-list gen-int) (gen-list gen-int)))

(check "append copies first list spine (mutating xs doesn't affect result)"
  (lambda (p)
    (let* ((xs (car p)) (ys (cdr p)))
      (if (null? xs)
          #t
          (let* ((zs (append xs ys))
                 (old (car zs)))
            (set-car! xs (+ (car xs) 1))
            (= (car zs) old)))))
  (gen-pair (gen-nonempty-list gen-int) (gen-list gen-int)))

(check "append shares tail (mutating ys affects result tail)"
  (lambda (p)
    (let* ((xs (car p)) (ys (cdr p)))
      (if (null? ys)
          #t
          (let* ((zs (append xs ys))
                 (tail (list-tail zs (length xs)))
                 (old (car tail)))
            (set-car! ys (+ (car ys) 1))
            (not (= (car tail) old))))))
  (gen-pair (gen-list gen-int) (gen-nonempty-list gen-int)))

;; ============================================================================
;; Map/Filter Spine and Call-Count Properties
;; ============================================================================

(display "\n=== Map/Filter Spine Properties ===\n")

(check "map produces fresh spine (no sharing with input cells)"
  (lambda (lst)
    (if (null? lst) #t
        (let* ((ys (map (lambda (x) x) lst))
               (old (car ys)))
          (set-car! lst (+ (car lst) 1))
          (= (car ys) old))))
  (gen-nonempty-list gen-int))

(check "filter produces fresh spine (no sharing with input cells)"
  (lambda (lst)
    (let ((ys (filter even? lst)))
      (if (null? ys) #t
          (let ((old (car ys)))
            ;; find & mutate first even cell in lst (if any)
            (let loop ((xs lst))
              (cond ((null? xs) #t)
                    ((even? (car xs))
                     (set-car! xs (+ (car xs) 1))
                     (= (car ys) old))
                    (else (loop (cdr xs)))))))))
  (gen-list gen-int))

(check "map calls f exactly length(xs) times"
  (lambda (lst)
    (let ((count 0))
      (map (lambda (x) (set! count (+ count 1)) x) lst)
      (= count (length lst))))
  (gen-list gen-int))

(check "filter calls predicate exactly length(xs) times"
  (lambda (lst)
    (let ((count 0))
      (filter (lambda (x) (set! count (+ count 1)) (even? x)) lst)
      (= count (length lst))))
  (gen-list gen-int))

(check "filter composition"
  (lambda (lst)
    (let ((p even?) (q (lambda (x) (> x 0))))
      (equal? (filter p (filter q lst))
              (filter (lambda (x) (and (q x) (p x))) lst))))
  (gen-list gen-int))

(check "map exactly-once under allocation pressure"
  (lambda (lst)
    (let ((count 0))
      (map (lambda (x)
             (let ((junk (make-list 200))) ; allocate
               (set! count (+ count 1))
               (+ x 1)))
           lst)
      (= count (length lst))))
  (gen-list gen-int))

;; ============================================================================
;; Shared Structure and Multi-Shot Continuation Properties
;; ============================================================================

(display "\n=== Shared Structure Properties ===\n")

(check "shared substructure remains shared after allocation"
  (lambda (lst)
    (let* ((shared (cons lst lst))
           (a (car shared))
           (b (cdr shared))
           (junk (make-list 10000)))
      (eq? a b)))
  (gen-list gen-int))

(check "call/cc can be invoked multiple times"
  (lambda (n)
    (let ((k #f) (x 0))
      (let ((r (call/cc (lambda (kk) (set! k kk) 0))))
        (set! x (+ x 1))
        (if (< x 3) (k r) (= x 3)))))
  gen-int)

;; ============================================================================
;; Numeric and Type Properties
;; ============================================================================

(display "\n=== Numeric Properties ===\n")

(check "= implies not < and not >"
  (lambda (p)
    (let ((x (car p)) (y (cdr p)))
      (if (= x y) (and (not (< x y)) (not (> x y))) #t)))
  (gen-pair gen-int gen-int))

(check "apply + equals fold +"
  (lambda (lst)
    (= (apply + (cons 0 lst))
       (fold + 0 lst)))
  (gen-list gen-int))

(check "apply list equals identity"
  (lambda (lst) (equal? (apply list lst) lst))
  (gen-list gen-int))

;; ============================================================================
;; Vector Mutation Properties
;; ============================================================================

(display "\n=== Vector Mutation Properties ===\n")

(check "vector-set! then vector-ref gives same"
  (lambda (v)
    (if (= (vector-length v) 0) #t
        (let* ((i (random-integer (vector-length v)))
               (x (gen-int)))
          (vector-set! v i x)
          (= (vector-ref v i) x))))
  gen-vector)

(check "make-vector shares fill object (pairs)"
  (lambda (n)
    (let* ((p (cons 1 2))
           (v (make-vector 5 p)))
      (set-car! (vector-ref v 0) 99)
      (= (car (vector-ref v 4)) 99)))
  gen-int)

;; ============================================================================
;; Bignums and rationals
;; ============================================================================

;; Up to 20000 bits, either sign. Independent sizes give both balanced and
;; very unbalanced products, on both sides of the Karatsuba threshold.
(define (gen-big)
  (let ((n (random-integer (expt 2 (+ 1 (random-integer 20000))))))
    (if (= (random-integer 2) 0) n (- n))))

(define (gen-big-triple)
  (list (gen-big) (gen-big) (gen-big)))

(define (gen-wide-rational)
  (/ (+ 1 (random-integer (expt 2 (random-integer 300))))
     (+ 1 (random-integer (expt 2 (random-integer 300))))))

(check "bignum multiplication distributes over addition"
  (lambda (t)
    (let ((a (car t)) (b (cadr t)) (c (caddr t)))
      (= (* a (+ b c)) (+ (* a b) (* a c)))))
  gen-big-triple)

(check "bignum product divides back exactly"
  (lambda (t)
    (let ((a (car t)) (b (cadr t)))
      (or (zero? b) (= (quotient (* a b) b) a))))
  gen-big-triple)

(check "bignum number->string round trips in bases 2, 10 and 16"
  (lambda (n)
    (and (= (string->number (number->string n 2) 2) n)
         (= (string->number (number->string n 10) 10) n)
         (= (string->number (number->string n 16) 16) n)))
  gen-big)

;; Integers on both sides of 2^53, where doubles stop representing every
;; integer, against nearby doubles: comparing with the double must agree
;; with comparing with its exact value.
(define (gen-int-near-double)
  (let* ((n (- (random-integer (expt 2 55)) (expt 2 54)))
         (d (exact->inexact (+ n (- (random-integer 9) 4)))))
    (cons n d)))

(check "mixed exact/inexact comparison is exact"
  (lambda (p)
    (let* ((n (car p)) (d (cdr p)) (e (exact d)))
      (and (eq? (< n d) (< n e)) (eq? (= n d) (= n e)) (eq? (> n d) (> n e))
           (eq? (<= d n) (<= e n)) (eq? (>= d n) (>= e n)))))
  gen-int-near-double)

;; Where a rational fits in a double, its square root is that of the
;; correctly rounded double, as in MIT Scheme.
(check "sqrt of a rational is sqrt of its inexact value"
  (lambda (q)
    (let ((r (sqrt q)))
      (or (exact? r) (= r (sqrt (exact->inexact q))))))
  gen-wide-rational)

;; Scaling can switch between the rational approximation and the large
;; integer-root path. The first rounds its input before sqrt, so the two
;; valid approximations can differ by one final rounding step.
(define (nearby-inexact? a b)
  (or (= a b)
      (<= (abs (- a b))
          (* (expt 2.0 -52) (max (abs a) (abs b))))))

(check "sqrt of a rational beyond the double range scales within rounding"
  (lambda (q)
    (let ((r (sqrt q)))
      (or (exact? r) (integer? q)
          (and (nearby-inexact? (sqrt (* q (expt 4 800))) (* r (expt 2. 800)))
               (nearby-inexact? (sqrt (/ q (expt 4 800))) (/ r (expt 2. 800)))))))
  gen-wide-rational)

;; A separate indexed model checks updates, deletions, growth and copies
;; without depending on hash-table enumeration order.
(check "equal hash table operations agree with an indexed model"
  (lambda (operations)
    (let ((table (make-equal-hash-table 1)) (model (make-vector 16 -1)))
      (define (key index) (vector 'key index (number->string index)))
      (for-each
       (lambda (operation)
         (let* ((index (modulo operation 16)) (value (quotient operation 16)))
           (if (= value 0)
               (begin (hash-table-delete! table (key index))
                      (vector-set! model index -1))
               (begin (hash-table-set! table (key index) value)
                      (vector-set! model index value)))))
       operations)
      (let ((copy (hash-table-copy table)))
        (let loop ((i 0) (size 0))
          (if (= i 16)
              (and (= size (hash-table-size table))
                   (= size (hash-table-size copy)))
              (let ((expected (vector-ref model i)))
                (and (= expected (hash-table-ref table (key i) (lambda () -1)))
                     (= expected (hash-table-ref copy (key i) (lambda () -1)))
                     (loop (+ i 1) (if (= expected -1) size (+ size 1))))))))))
  (lambda ()
    (let loop ((n 80) (operations '()))
      (if (= n 0) operations
          (loop (- n 1) (cons (random-integer 64) operations))))))

(check "list shape and pair counts agree for finite and cyclic spines"
  (lambda (shape)
    (let* ((prefix-size (car shape)) (cycle-size (cadr shape))
           (finite-size (caddr shape))
           (cycle (make-circular-list cycle-size 'cycle))
           (cyclic (append (make-list prefix-size 'prefix) cycle))
           (proper (make-list finite-size 'element))
           (dotted (append (make-list finite-size 'element) 'terminal)))
      (and (circular-list? cyclic) (not (proper-list? cyclic))
           (not (dotted-list? cyclic)) (not (length+ cyclic))
           (= (count-pairs cyclic) (+ prefix-size cycle-size))
           (proper-list? proper) (not (circular-list? proper))
           (not (dotted-list? proper)) (= (length+ proper) finite-size)
           (= (count-pairs proper) finite-size)
           (dotted-list? dotted) (not (proper-list? dotted))
           (not (circular-list? dotted)) (= (count-pairs dotted) finite-size))))
  (lambda () (list (random-integer 30) (+ 1 (random-integer 30))
                   (random-integer 30))))

(check "character-set algebra agrees at Unicode range boundaries"
  (lambda (sets)
    (let* ((a (car sets)) (b (cdr sets))
           (union (char-set-union a b))
           (intersection (char-set-intersection a b))
           (difference (char-set-difference a b))
           (xor (char-set-xor a b)))
      (every
       (lambda (code)
         (let ((in-a (code-point-in-set? code a))
               (in-b (code-point-in-set? code b)))
           (and (eq? (code-point-in-set? code union) (or in-a in-b))
                (eq? (code-point-in-set? code intersection) (and in-a in-b))
                (eq? (code-point-in-set? code difference) (and in-a (not in-b)))
                (eq? (code-point-in-set? code xor) (if in-a (not in-b) in-b)))))
       '(0 1 15 #xD7EF #xD7FF #xD800 #xD801 #xDFFE #xDFFF
           #xE000 #xE001 #x10FFEE #x10FFFE #x10FFFF))))
  (lambda ()
    (define (make-boundary-set)
      (let loop ((n 8) (ranges '()))
        (if (= n 0)
            (apply char-set ranges)
            (let* ((base (vector-ref '#(0 #xD7F0 #xDFF0 #x10FFF0)
                                     (random-integer 4)))
                   (a (min #x110000 (+ base (random-integer 17))))
                   (b (min #x110000 (+ base (random-integer 17)))))
              (loop (- n 1) (cons (cons (min a b) (max a b)) ranges))))))
    (cons (make-boundary-set) (make-boundary-set))))

(check "symbol names round-trip through the writer and reader"
  (lambda (name)
    (let* ((symbol (string->symbol name)) (written (write-to-string symbol)))
      (guard (e (#t #f))
        (eq? symbol (read (open-input-string written))))))
  (lambda ()
    (let loop ((n (random-integer 13)) (chars '()))
      (if (= n 0)
          (list->string chars)
          (let ((code (if (= (random-integer 4) 0)
                          (vector-ref '#(#x85 #x9F #x3A3 #xDF #x130
                                         #x2028 #x1D11E #x4E2D)
                                      (random-integer 8))
                          (+ 1 (random-integer 127)))))
            (loop (- n 1) (cons (integer->char code) chars)))))))

(check "shared vector graphs round-trip with their identity relationships"
  (lambda (input)
    (let* ((n (car input)) (edges (cdr input)) (nodes (make-vector n)))
      (do ((i 0 (+ i 1))) ((= i n))
        (vector-set! nodes i (make-vector 2)))
      (let fill ((i 0) (rest edges))
        (if (< i n)
            (begin
              (vector-set! (vector-ref nodes i) 0 (vector-ref nodes (car rest)))
              (vector-set! (vector-ref nodes i) 1 (vector-ref nodes (cadr rest)))
              (fill (+ i 1) (cddr rest)))))
      (let* ((written (call-with-output-string (lambda (p) (write-shared nodes p))))
             (copy (read (open-input-string written)))
             (plain (read (open-input-string
                           (call-with-output-string (lambda (p) (write nodes p)))))))
        (and (vector? copy) (= (vector-length copy) n) (equal? nodes copy)
             (equal? nodes plain)
             (let verify ((i 0) (rest edges))
               (or (= i n)
                   (let ((node (vector-ref copy i)))
                     (and (vector? node) (= (vector-length node) 2)
                          (eq? (vector-ref node 0) (vector-ref copy (car rest)))
                          (eq? (vector-ref node 1) (vector-ref copy (cadr rest)))
                          (let distinct ((j (+ i 1)))
                            (or (= j n)
                                (and (not (eq? node (vector-ref copy j)))
                                     (distinct (+ j 1)))))
                          (verify (+ i 1) (cddr rest))))))))))
  (lambda ()
    (let ((n (+ 1 (random-integer 8))))
      (let loop ((remaining (* n 2)) (edges '()))
        (if (= remaining 0)
            (cons n edges)
            (loop (- remaining 1) (cons (random-integer n) edges)))))))

(check "mixed pair and vector graphs preserve sharing through write and read"
  (lambda (input)
    (let* ((n (car input)) (kinds (cadr input)) (edges (cddr input))
           (nodes (make-vector n)))
      (let initialize ((i 0) (remaining kinds))
        (if (< i n)
            (begin
              (vector-set! nodes i (if (car remaining) (cons #f #f)
                                       (make-vector 2)))
              (initialize (+ i 1) (cdr remaining)))))
      (let fill ((i 0) (rest edges))
        (if (< i n)
            (let ((node (vector-ref nodes i)))
              (if (pair? node)
                  (begin (set-car! node (vector-ref nodes (car rest)))
                         (set-cdr! node (vector-ref nodes (cadr rest))))
                  (begin (vector-set! node 0 (vector-ref nodes (car rest)))
                         (vector-set! node 1 (vector-ref nodes (cadr rest)))))
              (fill (+ i 1) (cddr rest)))))
      (let* ((written (call-with-output-string (lambda (p) (write-shared nodes p))))
             (copy (read (open-input-string written)))
             (plain (read (open-input-string
                           (call-with-output-string (lambda (p) (write nodes p)))))))
        (and (vector? copy) (= (vector-length copy) n) (equal? nodes copy)
             (equal? nodes plain)
             (let verify ((i 0) (rest edges) (types kinds))
               (or (= i n)
                   (let ((node (vector-ref copy i)))
                     (and (if (car types) (pair? node)
                              (and (vector? node) (= (vector-length node) 2)))
                          (eq? (if (pair? node) (car node) (vector-ref node 0))
                               (vector-ref copy (car rest)))
                          (eq? (if (pair? node) (cdr node) (vector-ref node 1))
                               (vector-ref copy (cadr rest)))
                          (let distinct ((j (+ i 1)))
                            (or (= j n)
                                (and (not (eq? node (vector-ref copy j)))
                                     (distinct (+ j 1)))))
                          (verify (+ i 1) (cddr rest) (cdr types))))))))))
  (lambda ()
    (let ((n (+ 1 (random-integer 8))))
      (let loop ((remaining n) (kinds '()) (edges '()))
        (if (= remaining 0)
            (cons n (cons kinds edges))
            (loop (- remaining 1) (cons (= 0 (random-integer 2)) kinds)
                  (cons (random-integer n) (cons (random-integer n) edges))))))))

(check "chained datum labels preserve every referenced alias"
  (lambda (input)
    (let* ((n (car input)) (refs (cdr input))
           (text
            (call-with-output-string
             (lambda (port)
               (define (label i suffix)
                 (display "#" port)
                 (write (if (even? i) i (+ 1000000 i)) port)
                 (display suffix port))
               (display "(" port)
               (do ((i 0 (+ i 1))) ((= i n)) (label i "="))
               (display "#(" port)
               (for-each (lambda (i) (label i "# ")) refs)
               (display ") " port)
               (do ((i 0 (+ i 1))) ((= i n)) (label i "# "))
               (display ")" port))))
           (items (read (open-input-string text)))
           (value (car items)))
      (and (vector? value) (= (vector-length value) (length refs))
           (let aliases ((rest (cdr items)) (i 0))
             (if (= i n)
                 (null? rest)
                 (and (pair? rest) (eq? (car rest) value)
                      (aliases (cdr rest) (+ i 1)))))
           (let contents ((i 0))
             (or (= i (vector-length value))
                 (and (eq? (vector-ref value i) value) (contents (+ i 1))))))))
  (lambda ()
    (let ((n (+ 1 (random-integer 8))))
      (let loop ((count (random-integer 12)) (refs '()))
        (if (= count 0)
            (cons n refs)
            (loop (- count 1) (cons (random-integer n) refs)))))))

(display "=== String Affix Properties ===\n")

(define (affix-list-prefix? prefix text)
  (or (null? prefix)
      (and (pair? text) (char=? (car prefix) (car text))
           (affix-list-prefix? (cdr prefix) (cdr text)))))

(define (gen-affix-string)
  (let ((alphabet '#(#\a #\b #\λ #\雪 #\é #\x301 #\😀)))
    (list->string ((gen-list (lambda ()
                               (vector-ref alphabet (random-integer
                                                     (vector-length alphabet)))))))))

(check "string affixes match character-list comparisons after view mutation"
  (lambda (input)
    (let* ((original (car input)) (candidate (cdr input))
           (parent (string-copy (string-append "x" original "y")))
           (view (string-slice parent 1 (+ 1 (string-length original)))))
      (if (positive? (string-length original))
          (string-set! parent (+ 1 (random-integer (string-length original))) #\雪))
      (let ((text (string->list view)) (prefix (string->list candidate)))
        (and (eq? (string-prefix? candidate view)
                  (affix-list-prefix? prefix text))
             (eq? (string-suffix? candidate view)
                  (affix-list-prefix? (reverse prefix) (reverse text)))))))
  (lambda ()
    (let* ((text (gen-affix-string))
           (length (string-length text))
           (cut (random-integer (+ 1 length))))
      (cons text (case (random-integer 3)
                   ((0) (gen-affix-string))
                   ((1) (substring text 0 cut))
                   (else (substring text cut length)))))))

;; ============================================================================
;; Summary
;; ============================================================================

(newline)
(display "========================================\n")
(display "Property Tests: ")
(display (+ *passed* *failed*))
(display ", Passed: ")
(display *passed*)
(display ", Failed: ")
(display *failed*)
(newline)
(display "Total individual checks: ")
(display *total-checks*)
(newline)

(if (= *failed* 0)
    (display "All property tests passed!\n")
    (begin
      (display "SOME TESTS FAILED!\n")
      (exit 1)))
