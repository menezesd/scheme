; Test Suite for Scheme Interpreter
; Run with: ./lisp < test.scm

(define test-count 0)
(define pass-count 0)
(define fail-count 0)

(define (test name expected actual)
  (set! test-count (+ test-count 1))
  (if (equal? expected actual)
      (begin
        (set! pass-count (+ pass-count 1))
        (display "  PASS: ")
        (display name)
        (newline))
      (begin
        (set! fail-count (+ fail-count 1))
        (display "  FAIL: ")
        (display name)
        (newline)
        (display "    expected: ")
        (write expected)
        (newline)
        (display "    got:      ")
        (write actual)
        (newline))))

(define (section name)
  (newline)
  (display "=== ")
  (display name)
  (display " ===")
  (newline))

;;; ============================================================================
;;; Arithmetic
;;; ============================================================================

(section "Arithmetic")

(test "addition" 6 (+ 1 2 3))
(test "subtraction" 5 (- 10 3 2))
(test "multiplication" 24 (* 2 3 4))
(test "division" 4 (/ 12 3))
; Note: (/ 1 2) returns the integer 0 in integer division, not 1/2
(test "division to rational" 1/3 (/ 1 3))
(test "modulo" 1 (modulo 10 3))
(test "remainder" 1 (remainder 10 3))
(test "quotient" 3 (quotient 10 3))
(test "min ignores NaN in either order; signed zeros keep operand order"
      '(#f #f #t #f)
      (list (nan? (min +nan.0 1.0))
            (nan? (min 1.0 +nan.0))
            (negative? (/ 1.0 (min -0.0 0.0)))
            (negative? (/ 1.0 (min 0.0 -0.0)))))
(test "abs positive" 5 (abs 5))
(test "abs negative" 5 (abs -5))
(test "gcd" 6 (gcd 12 18))
(test "lcm" 36 (lcm 12 18))

;;; ============================================================================
;;; Numeric predicates
;;; ============================================================================

(section "Numeric Predicates")

(test "zero? true" #t (zero? 0))
(test "zero? false" #f (zero? 1))
(test "positive? true" #t (positive? 5))
(test "positive? false" #f (positive? -5))
(test "negative? true" #t (negative? -5))
(test "negative? false" #f (negative? 5))
(test "odd? true" #t (odd? 3))
(test "odd? false" #f (odd? 4))
(test "even? true" #t (even? 4))
(test "even? false" #f (even? 3))

;;; ============================================================================
;;; Comparisons
;;; ============================================================================

(section "Comparisons")

(test "< true" #t (< 1 2 3))
(test "< false" #f (< 1 3 2))
(test "> true" #t (> 3 2 1))
(test "<= true" #t (<= 1 2 2 3))
(test ">= true" #t (>= 3 2 2 1))
(test "= true" #t (= 2 2 2))
(test "= false" #f (= 2 2 3))

;;; ============================================================================
;;; List operations
;;; ============================================================================

(section "List Operations")

(test "cons" '(1 . 2) (cons 1 2))
(test "car" 1 (car '(1 2 3)))
(test "cdr" '(2 3) (cdr '(1 2 3)))
(test "list" '(1 2 3) (list 1 2 3))
(test "length" 3 (length '(1 2 3)))
(test "append" '(1 2 3 4) (append '(1 2) '(3 4)))
(test "append copies its prefixes and shares its final tail"
      '(#t #t (1 2 . tail) (changed 2 . tail) (0 1 2 . tail))
      (let* ((prefix (list 0 1))
             (last (cons 2 'tail))
             (joined (append prefix '() last)))
        (set-car! prefix 'changed)
        (list (eq? (cddr joined) last)
              (eq? (append last) last)
              (cdr joined) (cons (car prefix) last) joined)))
(test "reverse" '(3 2 1) (reverse '(1 2 3)))
(test "list-ref" 'b (list-ref '(a b c) 1))
(test "list-tail" '(c d) (list-tail '(a b c d) 2))
(test "membership searches stop before improper tails"
      '((2 . tail) (2 . tail) (2 . tail) (2 . tail))
      (list (memq 2 '(1 2 . tail))
            (memv 2 '(1 2 . tail))
            (member 2 '(1 2 . tail))
            ((member-procedure =) 2 '(1 2 . tail))))
(test "membership searches reject an improper tail when reached"
      '(#t #t #t #t)
      (list (guard (e (#t #t)) (memq 2 '(1 . tail)) #f)
            (guard (e (#t #t)) (memv 2 '(1 . tail)) #f)
            (guard (e (#t #t)) (member 2 '(1 . tail)) #f)
            (guard (e (#t #t)) ((member-procedure =) 2 '(1 . tail)) #f)))
(test "member comparator stops at the first matching pair" '((2 . tail) 2)
      (let ((calls 0))
        (let ((result (member 2 '(1 2 . tail)
                        (lambda (a b) (set! calls (+ calls 1)) (= a b)))))
          (list result calls))))
(test "length and list? follow changes beyond the old fast-loop cutoff"
      '((#t 999) (#t 1000) (#t 1001) (#f error) (#f error) (#t 1002))
      (let* ((xs (iota 1001)) (last (list-tail xs 1000)))
        (define (probe x)
          (list (list? x) (guard (e (#t 'error)) (length x))))
        (let* ((a (probe (cddr xs))) (b (probe (cdr xs))) (c (probe xs)))
          (set-cdr! last 'tail)
          (let ((d (probe xs)))
            (set-cdr! last (list-tail xs 10))
            (let ((e (probe xs)))
              (set-cdr! last (list 1001))
              (list a b c d e (probe xs)))))))
(test "list-ref and list-tail traverse circular lists" '(c #t)
      (let ((cycle (circular-list 'a 'b 'c)))
        (list (list-ref cycle 8) (eq? (list-tail cycle 8) (cddr cycle)))))
(test "indexed list operations preserve dotted tails" '(b tail tail)
      (list (list-ref '(a b . tail) 1)
            (list-tail '(a b . tail) 2)
            (list-tail 'tail 0)))
(test "list-set! follows a bounded circular prefix" '(1 9 3)
      (let ((cycle (circular-list 1 2 3)))
        (list-set! cycle 7 9)
        (take cycle 3)))

;;; ============================================================================
;;; Predicates
;;; ============================================================================

(section "Type Predicates")

(test "null? true" #t (null? '()))
(test "null? false" #f (null? '(1)))
(test "pair? true" #t (pair? '(1 . 2)))
(test "pair? false" #f (pair? 5))
(test "list? true" #t (list? '(1 2 3)))
(test "list? false" #f (list? '(1 . 2)))
(test "list? handles proper, dotted, and offset cyclic chains"
      '(#t #f #f #f)
      (let* ((n (+ 1 2))
             (tail (cons 'tail '()))
             (cycle (list 'entry 'middle))
             (prefix (cons 'prefix cycle)))
        (set-cdr! (cdr cycle) cycle)
        (list (list? (cons n tail))
              (list? (cons 'head n))
              (list? prefix)
              (list? n))))
(test "symbol? true" #t (symbol? 'foo))
(test "symbol? false" #f (symbol? 5))
(test "number? true" #t (number? 42))
(test "string? true" #t (string? "hello"))
(test "char? true" #t (char? #\a))
(test "vector? true" #t (vector? #(1 2 3)))
(test "procedure? true" #t (procedure? +))
(test "boolean? true" #t (boolean? #t))
(test "boolean? false" #f (boolean? 0))
(test "#true boolean alias" #t #true)
(test "#false boolean alias" #f #false)

;;; ============================================================================
;;; Equality
;;; ============================================================================

(section "Equality")

(test "eq? same symbol" #t (eq? 'a 'a))
(test "eq? different" #f (eq? 'a 'b))
(test "eqv? numbers" #t (eqv? 42 42))
(test "equal? lists" #t (equal? '(1 2 3) '(1 2 3)))
(test "equal? nested" #t (equal? '(1 (2 3)) '(1 (2 3))))

;;; ============================================================================
;;; Membership and association
;;; ============================================================================

(section "Membership and Association")

(test "memq found" '(b c) (memq 'b '(a b c)))
(test "memq not found" #f (memq 'd '(a b c)))
(test "member found" '((2) 3) (member '(2) '(1 (2) 3)))
(test "member and assoc find equal strings and bytevectors among mixed keys"
      '(#t #t #f)
      (let* ((key (string-copy "λ"))
             (entry (cons (bytevector 0 255) 'found))
             (entries (list '(0 . other) entry))
             (tail (list (string-copy key) 'last))
             (items (cons 'λ tail)))
        (list (eq? (member key items) tail)
              (eq? (assoc #u8(0 255) entries) entry)
              (member key '(λ 955 #\λ)))))
(test "member-procedure" '((2) 3)
      ((member-procedure (lambda (a b) (equal? a b))) '(2) '(1 (2) 3)))
(test "assq found" '(b . 2) (assq 'b '((a . 1) (b . 2) (c . 3))))
(test "assq not found" #f (assq 'd '((a . 1) (b . 2))))
(test "assoc found" '((1) . a) (assoc '(1) '(((0) . z) ((1) . a))))
(test "association searches short-circuit dotted tails" '((1 . a) (1 . a))
      (list
       (assq 1 '((1 . a) . tail))
       (assoc 1 '((1 . a) . tail))))
(test "list comparator arguments short-circuit on empty lists"
      '(#f #f #t #t #t #f)
      (list
       (guard (e (#t #f)) (member 'x '() #f))
       (guard (e (#t #f)) (assoc 'x '() #f))
       (guard (e (#t #f)) (null? (delete 'x '() #f)))
       (guard (e (#t #f)) (null? (delete-duplicates '() #f)))
       (guard (e (#t #f)) (null? (lset-union #f)))
       (guard (e (#t #t)) (lset<= #f) #f)))
(test "list= skips validation with zero or one list" '(#t #t)
      (list (list= #f)
            (list= #f 42)))
(test "list= stops before unvisited improper tails" '(#f #f #f)
      (list (list= = '(2) '(1 . tail))
            (list= = '() '(1 . tail))
            (list= = '(2) '(1) 'tail)))
(test "list= still rejects an improper tail reached by comparison" #t
      (guard (e (#t #t)) (list= = '(1) '(1 . tail)) #f))
(test "list= recognizes identical dotted and circular lists" '(#t #t)
      (let ((dotted (cons 1 'tail)) (circular (circular-list 1 2)))
        (list (list= = dotted dotted) (list= = circular circular))))
(test "list= stops when a finite list ends before a circular companion" #f
      (list= = '(1 2) (circular-list 1 2)))
(test "list= avoids comparing a shared tail twice" 1
      (let ((tail (list 2 3)) (count 0))
        (list= (lambda (a b) (set! count (+ count 1)) (= a b))
               (cons 1 tail) (cons 1 tail))
        count))
(test "lset comparators are lazy on vacuous operations"
      '(#t #t () #f #t)
      (list (lset<= #f)
            (lset= #f)
            (lset-adjoin #f '())
            (lset<= #f '(1) '())
            (guard (e (#t #t)) (lset<= #f '(1) '(1)) #f)))
(test "alist? recognizes proper association lists" '(#t #t #f #f #f)
      (let ((cycle (cons (cons 'a 1) '())))
        (set-cdr! cycle cycle)
        (list (alist? '())
              (alist? '((a . 1) (b . 2)))
              (alist? '(a b))
              (alist? (cons '(a . 1) 'tail))
              (alist? cycle))))
(test "lset<= and lset=" '(#t #t)
      (list (lset<= eq? '(a) '(a b a) '(a b c c))
            (lset= eq? '(b e a) '(a e b) '(e e b a))))
(test "lset union/intersection/difference/xor"
      '((u o i a b c d e) (a e) (b c d) (u o i b c d))
      (list (lset-union eq? '(a b c d e) '(a e i o u))
            (lset-intersection eq? '(a b c d e) '(a e i o u))
            (lset-difference eq? '(a b c d e) '(a e i o u))
            (lset-xor eq? '(a b c d e) '(a e i o u))))
(test "lset-adjoin and diff+intersection"
      '((u o i a b c d c e) ((b c d) (a e)))
      (list (lset-adjoin eq? '(a b c d c e) 'a 'e 'i 'o 'u)
            (call-with-values
              (lambda ()
                (lset-diff+intersection eq?
                                           '(a b c d e) '(a e i o u)))
              list)))
(test "lset= counts distinct keys separately for each operand"
      '(#t #f #f #t #f)
      (let ((xs (list #f 'a 'a)))
        (list (lset= eq? xs '(a #f #f) xs xs)
              (lset= eq? xs '(a #f) '(a a))
              (lset= eq? xs '(a #f b))
              (lset= equal? (list (list 1)) '((1) (1)))
              (lset= eqv? '(1) '(1.0)))))
(test "lset copies spines and retains representatives and shared tails"
      '(#t #t #t #t #t #t #t #t)
      (let* ((x (list 1)) (y (list 1)) (xs (list x x))
             (u (lset-union equal? xs (list y) '(2 2)))
             (i (lset-intersection equal? xs (list y) (list y y))))
        (list (eq? xs (lset-adjoin equal? xs y y))
              (eq? xs (cdr (lset-adjoin equal? xs y 2 2)))
              (not (eq? xs (cdr u)))
              (eq? x (cadr u))
              (not (eq? xs i))
              (and (eq? x (car i)) (eq? x (cadr i)))
              (null? (lset-intersection eq? xs (list y)))
              (eq? xs (cdr (lset-xor eq? xs (list y)))))))
(test "lset preserves duplicate order across operands"
      '((4 3 2 1 1) (4 3 3 1 1) ((1 1) (2 3 2)))
      (list (lset-union eqv? '(1 1) '(2 3 2) '(3 4))
            (lset-xor eqv? '(1 2 1) '(2 3 3 4))
            (call-with-values
              (lambda () (lset-diff+intersection eqv? '(1 2 3 1 2) '(2) '(3)))
              list)))
(test "lset custom predicates preserve comparison sequence and short-circuiting"
      '(((1 2) (1 1) (2 2) (1 2) (2 2) (1 1))
        ((1 2) (2 1) (1 1) (2 3) (1 3))
        ((1 2) (2 2) (2 3) (2 2))
        ((2 3) (1 3) (1 2) (2 3) (2 2) (1 3) (1 2) (2 3) (2 2)))
      (map (lambda (op)
             (let ((calls '()))
               (op (lambda (a b)
                     (set! calls (cons (list a b) calls))
                     (= a b)))
               (reverse calls)))
           (list (lambda (cmp) (lset= cmp '(1 2) '(2 1)))
                 (lambda (cmp) (lset-union cmp '(1) '(2 1) '(3)))
                 (lambda (cmp) (lset-intersection cmp '(1 2) '(2) '(3 2)))
                 (lambda (cmp)
                   (call-with-values
                     (lambda () (lset-diff+intersection cmp '(1 2) '(2) '(3)))
                     list)))))
(test "lset operations reject non-finite operands" '(#t #t)
      (let ((cycle (circular-list 'a 'b)))
        (list
         (guard (e (#t #t)) (lset-union eq? '(a) cycle) #f)
         (guard (e (#t #t)) (lset-intersection eq? '(a) (cons 'a 'tail)) #f))))
(test "unzip procedures reject malformed list-of-lists" '(#t #t #t #t #t)
      (let ((cycle (list '(a b c d e) '(f g h i j))))
        (set-cdr! (cdr cycle) cycle)
        (list
         (guard (e (#t #t)) (unzip1 cycle) #f)
         (guard (e (#t #t)) (unzip2 cycle) #f)
         (guard (e (#t #t)) (unzip3 cycle) #f)
         (guard (e (#t #t)) (unzip4 cycle) #f)
         (guard (e (#t #t)) (unzip5 cycle) #f))))
(test "unzip reads only the required tuple fields"
      '((1 6) (2 7) (3 6) (4 7) (5 6))
      (call-with-values
        (lambda ()
          (unzip5 (list '(1 2 3 4 5 . tail) (circular-list 6 7)))) list))
(test "unzip accepts dotted tuple prefixes at every arity" '(1 2 3 4 5)
      (map (lambda (proc)
             (length (call-with-values
                       (lambda () (proc '((1 2 3 4 5 . tail)))) list)))
           (list unzip1 unzip2 unzip3 unzip4 unzip5)))
(test "unzip rejects a missing tuple field" #t
      (guard (e (#t #t)) (unzip2 '((1 . tail))) #f))
(test "concatenate preserves an arbitrary final tail" '(1 2 . tail)
      (concatenate '((1) (2 . tail))))
(test "concatenate accepts a sole atomic tail" 'tail (concatenate '(tail)))
(test "concatenate! accepts dotted prefixes and final tails" '(1 2 . end)
      (concatenate! (list (cons 1 'discarded) (cons 2 'end))))
(test "concatenate shares the final circular tail" #t
      (let ((tail (circular-list 'a 'b)))
        (eq? (cdr (concatenate (list '(prefix) tail))) tail)))
(test "concatenate copies prefixes and shares its final tail" '(#t #t #t)
      (let* ((prefix (list 'a 'b)) (tail (list 'c))
             (result (concatenate (list prefix '() tail))))
        (list (equal? result '(a b c))
              (not (eq? result prefix))
              (eq? (cddr result) tail))))
(test "concatenate rejects malformed prefixes" '(#t #t #t)
      (list (guard (e (#t #t)) (concatenate (list '(a . b) '())) #f)
            (guard (e (#t #t)) (concatenate (list (circular-list 'a) '())) #f)
            (guard (e (#t #t)) (concatenate '(a . b)) #f)))
(test "append-map rejects all-circular inputs" '(#t #t)
      (let ((cycle (circular-list 1 2)))
        (list
         (guard (e (#t #t)) (append-map list cycle) #f)
         (guard (e (#t #t)) (append-map! list cycle) #f))))

;;; ============================================================================
;;; Control flow
;;; ============================================================================

(section "Control Flow")

(test "if true" 1 (if #t 1 2))
(test "if false" 2 (if #f 1 2))
(test "cond" 'big (cond ((> 3 3) 'greater) ((< 3 3) 'less) (else 'big)))
(test "and true" 3 (and 1 2 3))
(test "and false" #f (and 1 #f 3))
(test "or true" 1 (or #f 1 2))
(test "or false" #f (or #f #f #f))
(test "not true" #t (not #f))
(test "not false" #f (not #t))

;;; ============================================================================
;;; Let forms
;;; ============================================================================

(section "Let Forms")

(test "let" 3 (let ((x 1) (y 2)) (+ x y)))
(test "let*" 3 (let* ((x 1) (y (+ x 1))) (+ x y)))
(test "letrec" 120 (letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1))))))) (fact 5)))
(test "named let" 55 (let loop ((n 10) (acc 0)) (if (= n 0) acc (loop (- n 1) (+ acc n)))))

;;; ============================================================================
;;; Lambda and closures
;;; ============================================================================

(section "Lambda and Closures")

(test "lambda" 5 ((lambda (x) (+ x 2)) 3))
(test "closure" 10 (let ((x 5)) ((lambda (y) (+ x y)) 5)))
(test "higher order" 9 ((lambda (f) (f 3)) (lambda (x) (* x x))))
(test "varargs" '(1 2 3) ((lambda args args) 1 2 3))
(test "rest args" '(2 3) ((lambda (x . rest) rest) 1 2 3))

;;; ============================================================================
;;; Strings
;;; ============================================================================

(section "Strings")

(test "string-length" 5 (string-length "hello"))
(test "string-ref" #\e (string-ref "hello" 1))
(test "string-append" "helloworld" (string-append "hello" "world"))
(test "substring" "ell" (substring "hello" 1 4))
(test "substring returns immutable string" #t
      (guard (e (#t #t))
        (let ((s (substring (string-copy "hello") 1 4)))
          (string-set! s 0 #\E)
          #f)))
(test "string-append returns immutable string" #t
      (guard (e (#t #t))
        (let ((s (string-append "a" "b")))
          (string-set! s 0 #\A)
          #f)))
(test "list->string returns immutable string" #t
      (guard (e (#t #t))
        (let ((s (list->string '(#\a #\b))))
          (string-set! s 0 #\A)
          #f)))
(test "string-copy of substring remains mutable" "Ell"
      (let ((s (string-copy (substring "hello" 1 4))))
        (string-set! s 0 #\E)
        s))
(test "utf8->string returns immutable string" #t
      (let ((s (utf8->string #u8(97))))
        (guard (e (#t #t))
          (string-set! s 0 #\x)
          #f)))
(test "standard string producers are immutable" '(#t #t #t)
      (list
       (guard (e (#t #t))
         (let ((s (symbol->string 'foo))) (string-set! s 0 #\x) #f))
       (guard (e (#t #t))
         (let ((s (number->string 12))) (string-set! s 0 #\x) #f))
       (guard (e (#t #t))
         (let ((s (write-to-string 12))) (string-set! s 0 #\x) #f))))
(test "string->list" '(#\a #\b #\c) (string->list "abc"))
(test "list->string" "abc" (list->string '(#\a #\b #\c)))
(test "list->string preserves ASCII control bytes and their order"
      #u8(1 65 10 127)
      (string->utf8 (list->string
                      (map integer->char '(1 65 10 127)))))
(test "string constructors agree at UTF-8 width boundaries"
      '#u8(127 194 128 223 191 224 160 128 239 191 191
           240 144 128 128 244 143 191 191)
      (let* ((chars (map integer->char '(127 128 2047 2048 65535 65536 1114111)))
             (s (apply string chars)))
        (and (string=? s (list->string chars)
                      (vector->string (list->vector chars)))
             (string->utf8 s))))
(test "make-string and string-fill! repeat UTF-8 scalars over odd lengths"
      '("" "ééééé" "雪雪雪雪雪雪雪" "𝄞𝄞𝄞𝄞𝄞𝄞𝄞𝄞𝄞" "xλλλλλx")
      (let ((s (make-string 7 #\x)))
        (string-fill! s #\λ 1 6)
        (list (make-string 0 #\𝄞) (make-string 5 #\é)
              (make-string 7 #\雪) (make-string 9 #\𝄞) s)))
(test "list->string validates list shape and element types before encoding"
      '("Aλ雪𝄞"
        "The object bad, passed as an argument to list->string, is not the correct type."
        "The object (#\\null . tail), passed as an argument to length, is not the correct type."
        "list->string: character cannot be stored in a string")
      (let ((nul (integer->char 0))
            (convert (lambda (xs)
                       (guard (e (else (error-object-message e)))
                         (list->string xs)))))
        (list (convert '(#\A #\λ #\雪 #\𝄞))
              (convert (list nul 'bad))
              (convert (cons nul 'tail))
              (convert (list nul)))))
(test "list->string gives shape errors priority over bad elements"
      '("list->string: circular list"
        "The object (bad . tail), passed as an argument to length, is not the correct type.")
      (let* ((cycle (list 'bad #\λ))
             (convert (lambda (xs)
                        (guard (e (else (error-object-message e)))
                          (list->string xs)))))
        (set-cdr! (cdr cycle) cycle)
        (list (convert (cons #\a cycle))
              (convert (cons 'bad 'tail)))))
(test "Unicode casing encodes short and long results with the same widths"
      '(#t #t #t)
      (list (string=? (string-foldcase (make-string 64 #\ß))
                      (make-string 128 #\s))
            (string=? (string-foldcase (make-string 65 #\ß))
                      (make-string 130 #\s))
            (string=? (string-upcase (make-string 128 #\𝄞))
                      (make-string 128 #\𝄞))))
(test "normalization and casing refresh cached ASCII lengths after mutation"
      '("abc" "AλC" "aλc" "axc" "AXC")
      (let* ((s (string-copy "AbC"))
             (ascii (string-foldcase s)))
        (string-set! s 1 #\λ)
        (let ((normalized (string-normalize-nfc s))
              (lower (string-downcase s)))
          (string-set! s 1 #\x)
          (list ascii normalized lower (string-foldcase s)
                (string-upcase s)))))
(test "string->symbol" 'hello (string->symbol "hello"))
(test "symbol names have stable identity and remain independent of mutable input"
      '(#t #t #f #t "name" "Name")
      (let* ((s (string-copy "name"))
             (a (string->symbol s))
             (b (string->uninterned-symbol s))
             (c (string->uninterned-symbol s))
             (fresh "fresh-immutable-input-8971")
             (d (string->symbol fresh)))
        (string-set! s 0 #\N)
        (list (eqv? (symbol->string a) (symbol->string 'name))
              (eq? (symbol->string b) (symbol->string b))
              (eq? (symbol->string b) (symbol->string c))
              (eq? (symbol->string d) fresh)
              (symbol->string a) s)))
(test "symbol name cache releases unobserved strings" 0
      (let ((h (make-datum-weak-eq-hash-table)))
        (hash-table-set! h 0 (symbol->string 'temporary-name-for-weak-test))
        (gc-flip)
        (hash-table-size h)))
(test "symbol->string" "hello" (symbol->string 'hello))
(test "gensym is distinct from an interned symbol of the same name" '(#t #f #t)
      (let* ((fresh (gensym))
             (ordinary (string->symbol (symbol->string fresh))))
        (list (symbol? fresh) (eq? fresh ordinary)
              (eq? ordinary (string->symbol (symbol->string fresh))))))
(test "string<? multiple" #t (string<? "a" "b" "c"))
(test "string-ci=? unicode foldcase" #t (string-ci=? "straße" "STRASSE"))
(test "case-insensitive comparisons honor cached widths after string mutation"
      '(3 #t #t #t)
      (let ((s (string-copy "AbC")))
        (list (string-length s)
              (string-ci=? s "abc")
              (begin (string-set! s 1 #\ẞ) (string-ci=? s "assc"))
              (begin (string-length s)
                     (string-set! s 1 #\B) (string-ci=? s "abc")))))
(test "repeated string operands preserve ordering and validation"
      '(#t #t #f #t)
      (let ((s (string-copy "Straße")))
        (list (string-ci=? s s "STRASSE" s s)
              (string<=? s s s)
              (string<? s s 'unreached)
              (guard (e (else #t)) (string=? 1 1) #f))))
(test "string comparisons validate arguments only as far as needed"
      '(#t #f #t #t)
      (let ((view (string-slice "λabc雪" 1 4)))
        (list (string<? "ab" view "abd")
              (string<? "z" view 'unreached)
              (guard (e (else #t)) (string<? "ab" view 'reached) #f)
              (string-ci=? "STRASSE" "Straße" "strasse"))))
(test "ASCII foldcase preserves punctuation and compares with Unicode folds"
      '("" "az[!9" #t #t #t)
      (list (string-foldcase "") (string-foldcase "AZ[!9")
            (string-ci=? (make-string 300 #\A) (make-string 300 #\a))
            (string-ci=? "STRASSE" "Straße")
            (string-ci<? "A!" "a[")))
(test "ASCII classification agrees across cached and uncached string operations"
      '(#t "a\x7f;" "A\x7f;" #t "é" "É")
      (let* ((ascii (string-copy "A\x7f;"))
             (unicode (string-copy "é"))
             (uncached (string-ci=? ascii "a\x7f;")))
        (string-length ascii)
        (string-length unicode)
        (list uncached (string-foldcase ascii) (string-normalize-nfc ascii)
              (string-ci=? unicode "É")
              (string-normalize-nfd unicode) (string-upcase unicode))))
(test "normalization and casing refresh ASCII classification for changed views"
      '(1 "A" "é" "É" 1 "B")
      (let* ((source (string-copy "λa雪"))
             (view (string-slice source 1 2))
             (ascii-length (string-length view))
             (ascii-upper (string-upcase view)))
        (string-set! source 1 #\é)
        (let ((decomposed (string-normalize-nfd view))
              (upper (string-upcase view))
              (unicode-length (string-length view)))
          (string-set! source 1 #\b)
          (list ascii-length ascii-upper decomposed upper unicode-length
                (string-upcase view)))))
(test "all Unicode normalization forms preserve ASCII and snapshot views"
      '("x!" ("A!" "A!" "A!" "A!") #t)
      (let* ((source (string-copy "λA!雪"))
             (view (string-slice source 1 3))
             (results (list (string-normalize-nfc view)
                            (string-normalize-nfd view)
                            (string-normalize-nfkc view)
                            (string-normalize-nfkd view))))
        (string-set! view 0 #\x)
        (list view results
              (guard (e (else #t)) (string-set! (car results) 0 #\q) #f))))
(test "search and byte I/O validate arguments"
      '(#t #t #t #t #t)
      (list
       (guard (e (#t #t)) (string-search-forward "a" "abc" -1) #f)
       (guard (e (#t #t)) (string-search-forward "a" "abc" 2 1) #f)
       (guard (e (#t #t)) (string-search-backward "a" "abc" -1) #f)
       (guard (e (#t #t)) (string-search-backward "a" "abc" 0 4) #f)
       (guard (e (#t #t)) (write-u8 256 (open-output-string)) #f)))
(test "string search bounds and result" '(2 7 #f)
      (list
       (string-search-forward "rat" "pirate rating")
       (string-search-backward "rat" "pirate rating")
       (string-search-forward "rat" "pirate rating" 9 13)))
(test "MIT string search additions" '(#t #t #t #t)
      (list
       (equal? '(0 1 2) (string-search-all "aa" "aaaa"))
       (substring? "" "abc")
       (string-prefix-ci? "ab" "ABc")
       (string-suffix-ci? "BC" "abc")))
(test "string match counts" '(2 3)
      (list (string-match-forward "mirror" "micro")
            (string-match-backward "bulbous" "fractious")))
(test "match lengths count complete characters at partial byte matches"
      '(2 2 0 0 3 3)
      (let ((s (string-slice "x雪😀λy" 1 4)))
        (list (string-match-forward "雪λ😀" "雪λ😁")
              (string-match-backward "é雪λ" "ĩ雪λ")
              (string-match-forward "" s) (string-match-backward s "")
              (string-match-forward s "雪😀λ!") (string-match-backward "!雪😀λ" s))))
(test "string-find-first-index validates every input before searching"
      '(#t #f 1)
      (let ((s (string-copy "abc")))
        (list (guard (e (#t #t)) (string-find-first-index char=? "" 4) #f)
              (string-find-first-index #f "" "abc")
              (string-find-first-index
               (lambda (ch)
                 (if (char=? ch #\a) (string-set! s 1 #\z))
                 (char=? ch #\z))
               s))))
(test "character search" '(1 3 1 1)
      (list
       (string-find-next-char "abcba" #\b)
       (string-find-previous-char "abcba" #\b)
       (string-find-next-char-ci "aBc" #\b)
       (string-find-previous-char-ci "aBc" #\b)))
(test "character search respects Unicode ranges and NUL"
      '(1 4 4 #f #f #f #f)
      (list (string-find-next-char "aλ雪𝄞λ" #\λ)
            (string-find-previous-char "aλ雪𝄞λ" #\λ)
            (string-find-next-char "aλ雪𝄞λ" #\λ 2 5)
            (string-find-previous-char "aλ雪𝄞λ" #\λ 2 4)
            (string-find-next-char "aλ雪𝄞λ" #\null)
            (string-find-previous-char "aλ雪𝄞λ" #\null)
            (string-find-next-char "aλ雪𝄞λ" #\λ 2 2)))
(test "case-insensitive search folds each scalar and keeps source indices"
      '(1 2 3 4 5 #f #f #f)
      (let ((s (string-slice "!😀ΣςKſẞß!" 1 8)))
        (list (string-find-next-char-ci s #\σ)
              (string-find-previous-char-ci s #\σ 0 3)
              (string-find-next-char-ci s #\k 1)
              (string-find-previous-char-ci s #\S)
              (string-find-next-char-ci s #\ß 2 6)
              (string-find-next-char-ci s #\s 5 7)
              (string-find-previous-char-ci s #\null)
              (string-find-previous-char-ci s #\ß 6 6))))
(test "character search validates bounds even for NUL"
      '(#t #t #t #t)
      (list (guard (e (#t #t)) (string-find-next-char-ci "x" #\null 2) #f)
            (guard (e (#t #t)) (string-find-previous-char "x" #\x 1 0) #f)
            (guard (e (#t #t)) (string-find-next-char "" #f) #f)
            (guard (e (#t #t)) (string-find-previous-char-ci "" #\x 0 0 0) #f)))
(test "character search handles long multibyte strings" '(#f 29999)
      (let ((s (make-string 30000 #\λ)))
        (string-set! s 29999 #\雪)
        (list (string-find-next-char s #\a)
              (string-find-previous-char s #\雪))))
(test "iota validates start and step even for an empty result"
      '(#t #t () ())
      (list (guard (e (#t #t)) (iota 0 'bad 1) #f)
            (guard (e (#t #t)) (iota 0 1 'bad) #f)
            (iota 0 1+2i 3+4i)
            (iota 0 +inf.0 +nan.0)))
(test "character-set search" '(1 2 2 #f)
      (let ((set (char-set #\a #\b)))
        (list
         (string-find-next-char-in-set "cba" set)
         (string-find-previous-char-in-set "cba" set)
         (string-find-next-char-in-set "xxab" set 1 4)
         (string-find-previous-char-in-set "xyz" set))))
(test "finite character-set search uses half-open Unicode ranges"
      '(1 6 3 4 #f #f #f #t)
      (let ((s "λβδ😀γδ界λ")
            (set (char-set (cons 946 948) #\😀 #\界)))
        (list (string-find-next-char-in-set s set)
              (string-find-previous-char-in-set s set)
              (string-find-next-char-in-set s set 2)
              (string-find-previous-char-in-set s set 1 6)
              (string-find-next-char-in-set s set 2 3)
              (string-find-previous-char-in-set s set 3 3)
              (string-find-next-char-in-set s (char-set))
              (char-in-set? #\β set))))
(test "character-set search reuses a populated range index"
      '(#t 2 3 #f)
      (let ((set (char-set "acegikmoqsuwy😀")))
        (list (char-in-set? #\😀 set)
              (string-find-next-char-in-set "λλ😀yλ" set)
              (string-find-previous-char-in-set "λλ😀yλ" set)
              (string-find-previous-char-in-set "λλ😀yλ" set 0 2))))
(test "predicate character-set search" '(1 3 #f)
      (let ((set (char-set 'alphabetic #\!)))
        (list (string-find-next-char-in-set "1!2λ3" set)
              (string-find-previous-char-in-set "1!2λ3" set)
              (string-find-previous-char-in-set "1!2λ3" set 2 3))))
(test "character-set search validates arguments" '(#t #t #t #t #t)
      (list
       (guard (e (#t #t))
         (string-find-previous-char-in-set "abc" (char-set) 0 3 4)
         #f)
       (guard (e (#t #t))
         (string-find-next-char-in-set "abc" (char-set) -1 0)
         #f)
       (guard (e (#t #t))
         (string-find-next-char-in-set "abc" #\a)
         #f)
       (guard (e (#t #t))
         (string-find-previous-char-in-set "abc" (char-set #\a) 2 1)
         #f)
       (guard (e (#t #t))
         (string-find-next-char-in-set "abc" (char-set #\a) 0 4)
         #f)))
(test "SRFI-140 predicate string search" '(2 4 2 4)
      (list
       (string-index "  abc " char-alphabetic?)
       (string-index-right "  abc " char-alphabetic?)
       (string-skip "  abc " char-whitespace?)
       (string-skip-right "  abc " char-whitespace?)))
(test "SRFI-140 predicate string search validates arguments" '(#t #t #t)
      (list
       (guard (e (#t #t)) (string-index "abc" #\a) #f)
       (guard (e (#t #t)) (string-skip "abc" char-alphabetic? 3 2) #f)
       (guard (e (#t #t)) (string-skip-right "abc" char-alphabetic? 0 4) #f)))
(test "SRFI-140 string slicing and contains" '("ab" "cdef" "ef" "abcd" 2 5)
      (list
       (string-take "abcdef" 2)
       (string-drop "abcdef" 2)
       (string-take-right "abcdef" 2)
       (string-drop-right "abcdef" 2)
       (string-contains "xxabcabc" "abc")
       (string-contains-right "xxabcabc" "abc")))
(test "SRFI-140 contains ranges and empty needle" '(5 2 1 3)
      (list
       (string-contains "xxabcabc" "abc" 3 8)
       (string-contains-right "xxabcabc" "abc" 0 7)
       (string-contains "abc" "" 1 3 0 0)
       (string-contains-right "abc" "" 1 3 0 0)))
(test "SRFI-140 contains respects character bounds on Unicode strings"
      '(2 3 #f 2)
      (list (string-contains "λa雪a雪z" "x雪ay" 2 6 1 3)
            (string-contains-right "λa雪a雪z" "a雪" 0 5)
            (string-contains "λa雪a雪z" "a雪" 0 2)
            (string-contains "λa雪a雪z" "雪" 2 4)))
(test "contains takes a complete slice as its pattern and handles empty ranges"
      '(1 3 2 4 #f)
      (let ((pattern (string-slice "x雪λy" 1 3)))
        (list (string-contains "a雪λ雪λ" pattern)
              (string-contains-right "a雪λ雪λ" pattern 1 5)
              (string-contains "a雪λ雪λ" "" 2 4)
              (string-contains-right "a雪λ雪λ" "" 2 4)
              (string-contains "a雪λ雪λ" pattern 2 2))))
(test "bounded string search handles overlapping matches and slices"
      '(1 3 #f 2 4)
      (let* ((text (string-copy "λaaaaa雪"))
             (view (string-slice text 1 6)))
        (list (string-search-forward "aaa" text 1 6)
              (string-search-backward "aaa" text 1 6)
              (string-search-forward "aaa" text 1 3)
              (string-search-forward "aa" view 2 5)
              (string-search-backward "a" view 0 5))))
(test "string-search-all preserves overlapping Unicode positions"
      '((1 2 3) (2 3) (0 1))
      (list (string-search-all "aa" "λaaaa雪")
            (string-search-all "aa" "λaaaa雪" 2 5)
            (string-search-all "λλ" "λλλ")))
(test "long repetitive searches cover the stack and heap paths"
      '(1 258 1 257 1 64 #t #f #f (1 2 3))
      (let* ((text (string-append "雪" (make-string 320 #\a) "b"))
             (short (make-string 63 #\a))
             (boundary (make-string 64 #\a))
             (long (make-string 257 #\a))
             (unicode (make-string 129 #\λ))
             (unicode-text (string-append "雪" (make-string 131 #\λ))))
        (list (string-search-forward short text)
              (string-search-backward short text)
              (string-search-forward boundary text)
              (string-search-backward boundary text)
              (string-search-forward long text)
              (string-search-backward long text)
              (equal? (string-search-all long text 1 321) (iota 64 1))
              (string-search-forward (string-append long "c") text)
              (string-search-backward (string-append long "c") text)
              (string-search-all unicode unicode-text))))
(test "backward search includes starts just before a window boundary"
      '(101 167 101 #f)
      (let* ((prefix (make-string 100 #\λ))
             (short "A雪")
             (long (string-append (make-string 32 #\λ) short))
             (s (string-append "!" prefix short (make-string 64 #\b) short))
             (t (string-append "!" prefix long (make-string 68 #\b) long)))
        (list (string-search-backward short s 1 167)
              (string-search-backward short s)
              (string-search-backward long t 1 203)
              (string-search-backward long t 102 203))))
(test "string search sees UTF-8 mutations through shared slices" '(1 3 #f)
      (let* ((text (string-copy "λa雪a雪z"))
             (view (string-slice text 1 5)))
        (string-set! text 2 #\é)
        (list (string-search-forward "é" view)
              (string-search-backward "雪" view)
              (string-search-forward "雪" view 0 3))))
(test "SRFI-140 slicing and contains validate arguments" '(#t #t #t #t)
      (list
       (guard (e (#t #t)) (string-take "abc" -1) #f)
       (guard (e (#t #t)) (string-drop "abc" 4) #f)
       (guard (e (#t #t)) (string-contains "abc" "b" 2 1) #f)
       (guard (e (#t #t)) (string-contains "abc" "b" 0 3 0 2) #f)))
(test "predicate string search" '(1 2)
      (list
       (string-find-first-index (lambda (c) (char=? c #\b)) "abcde")
       (string-find-last-index
        (lambda (a b) (char=? a b)) "abc" "xbc")))

;;; ============================================================================
;;; Characters
;;; ============================================================================

(section "Characters")

(test "char->integer" 97 (char->integer #\a))
(test "integer->char" #\a (integer->char 97))
(test "char<?" #t (char<? #\a #\b))
(test "char<? multiple" #t (char<? #\a #\b #\c))
(test "char-alphabetic?" #t (char-alphabetic? #\a))
(test "char-numeric?" #t (char-numeric? #\5))
(test "char-whitespace?" #t (char-whitespace? #\space))
(test "char-upcase" #\A (char-upcase #\a))
(test "char-downcase" #\a (char-downcase #\A))
(test "bit-set? validates bit positions" '(#t #t #t)
      (list
       (bit-set? 3 8)
       (guard (e (#t #t)) (bit-set? -1 1) #f)
       (guard (e (#t #t)) (bit-set? 1.0 1) #f)))
(test "MIT integer bit operations" '(8 28 10 7 10 1 #t 3 7 8)
      (list (bit 3)
            (bits 4 2)
            (set-bit 1 8)
            (clear-bit 3 15)
            (toggle-bit 1 8)
            (extract-bit 3 8)
            (bit-clear? 1 8)
            (first-set-bit 40)
            (integer-length 127)
            (integer-length -129)))
(test "MIT complemented bit operations" '(2 0 -1 -3 -2 -4 -3 -1 8 1 0 6)
      (list (bitwise-andc1 1 3)
            (bitwise-andc2 1 3)
            (bitwise-orc1 1 3)
            (bitwise-orc2 1 3)
            (bitwise-nand 1 3)
            (bitwise-nor 1 3)
            (bitwise-eqv 1 3)
            (bitwise-eqv)
            (shift-left 1 3)
            (shift-right 8 3)
            (bit-mask 0 4)
            (bit-mask 2 1)))
(test "MIT bit anti-mask" -7 (bit-antimask 2 1))
(test "MIT variadic bitwise identities" '(-1 0 0)
      (list (bitwise-and) (bitwise-ior) (bitwise-xor)))
(test "MIT bitwise operations accept large arity"
      '(-1 0 0)
      (list (apply bitwise-and (make-list 1000 -1))
            (apply bitwise-ior (make-list 1000 0))
            (apply bitwise-xor (make-list 1000 0))))
(test "MIT bitwise operations accept arbitrary-precision integers"
      (list 0 (+ (expt 2 70) 1) (- -1 (expt 2 70))
            (+ (expt 2 70) (expt 2 69))
            (expt 2 70) -1 -1 0 0)
      (list (bitwise-and (expt 2 70) 1)
            (bitwise-ior (expt 2 70) 1)
            (bitwise-not (expt 2 70))
            (bitwise-xor (expt 2 70) (expt 2 69))
            (bitwise-and -1 (expt 2 70))
            (bitwise-ior -1 0)
            (bitwise-xor -1 0)
            (bitwise-not -1)
            (bitwise-and (- 0 (expt 2 70)) 1)))
(test "MIT arithmetic-shift accepts arbitrary-precision integers"
      (list 1024 -1024 -1 (* (expt 2 70) 32))
      (list (arithmetic-shift (expt 2 100) -90)
            (arithmetic-shift (- 0 (expt 2 100)) -90)
            (arithmetic-shift -1 -100)
            (arithmetic-shift (expt 2 70) 5)))
(test "arithmetic-shift saturates huge negative counts"
      '(0 -1)
      (list (arithmetic-shift 123 (- (expt 2 70)))
            (arithmetic-shift -123 (- (expt 2 70)))))

;;; ============================================================================
;;; Vectors
;;; ============================================================================

(section "Vectors")

(test "make-vector" #(0 0 0) (make-vector 3 0))
(test "vector" #(1 2 3) (vector 1 2 3))
(test "vector-length" 3 (vector-length #(1 2 3)))
(test "vector-ref" 2 (vector-ref #(1 2 3) 1))
(test "vector->list" '(1 2 3) (vector->list #(1 2 3)))
(test "list->vector" #(1 2 3) (list->vector '(1 2 3)))

;;; ============================================================================
;;; Higher order functions
;;; ============================================================================

(section "Higher Order Functions")

(test "map" '(2 4 6) (map (lambda (x) (* x 2)) '(1 2 3)))
(test "map does not validate unused procedure on empty input" '()
      (map #f '()))
(test "map does not validate unused companion on empty input" '()
      (map #f '() 1))
(test "map-in-order" '(2 3 4)
      (map-in-order (lambda (x) (+ x 1)) '(1 2 3)))
(test "map reentry is independent of mutations to an earlier result"
      '((99 2 3) (1 20 3))
      (let ((saved #f) (first #f) (again? #f))
        (let ((result
               (map-in-order
                 (lambda (x)
                   (if (= x 2)
                       (call-with-current-continuation
                         (lambda (k) (set! saved k) x))
                       x))
                 '(1 2 3))))
          (if again?
              (list first result)
              (begin (set! first result) (set-car! first 99)
                     (set! again? #t) (saved 20))))))
(test "filter reentry preserves earlier results" '((1 2 3) (1 3))
      (let ((saved #f) (first #f) (again? #f))
        (let ((result
               (filter (lambda (x)
                         (if (= x 2)
                             (call-with-current-continuation
                               (lambda (k) (set! saved k) #t))
                             #t))
                       '(1 2 3))))
          (if again?
              (list first result)
              (begin (set! first result) (set! again? #t) (saved #f))))))
(test "map finite plus circular list"
      '((1 a) (2 b) (3 a) (4 b) (5 a))
      (let ((c (circular-list 'a 'b)))
        (map (lambda (x y) (list x y)) '(1 2 3 4 5) c)))
(test "map rejects all circular lists" #t
      (guard (e (#t #t))
        (map list (circular-list 1 2) (circular-list 3 4))
        #f))
(test "for-each finite plus circular list" 5
      (let ((c (circular-list 'a 'b)) (n 0))
        (for-each (lambda (x y) (set! n (+ n 1))) '(1 2 3 4 5) c)
        n))
(test "for-each does not validate unused companion on empty input" 'ok
      (begin (for-each #f '() 1) 'ok))
(test "any/every/count finite plus circular" '(#t #t 3)
      (let ((c (circular-list 'a 'b)))
        (list (any eq? '(x y a) c)
              (every < '(0 1 0) (circular-list 2 3))
              (count eq? '(a b a c) c))))
(test "any/every/count skip unused companions on empty input"
      '(#f #t 0)
      (list (any #f '() 1)
            (every #f '() 1)
            (count #f '() 1)))
(test "searches accept successful circular inputs" '(2 2 #f 2 (1 3))
      (let ((cycle (circular-list 1 3 2)))
        (list (find even? cycle)
              (any (lambda (x) (and (even? x) x)) cycle)
              (every odd? cycle)
              (list-index even? cycle)
              (take-while odd? cycle))))
(test "searches return the original circular tail" '(#t #t #t #t #t)
      (let* ((cycle (circular-list 1 3 2)) (tail (cddr cycle)))
        (list (eq? (find-tail even? cycle) tail)
              (eq? (drop-while odd? cycle) tail)
              (eq? (memq 2 cycle) tail)
              (eq? (memv 2 cycle) tail)
              (eq? (member 2 cycle) tail))))
(test "span and break split successful circular inputs" '((1 3) #t (1 3) #t)
      (let* ((cycle (circular-list 1 3 2)) (tail (cddr cycle)))
        (call-with-values (lambda () (span odd? cycle))
          (lambda (prefix rest)
            (call-with-values (lambda () (break even? cycle))
              (lambda (prefix2 rest2)
                (list prefix (eq? rest tail) prefix2 (eq? rest2 tail))))))))
(test "any and every allow all-circular companion lists" '(matched #f)
      (list (any (lambda (x y) (and (= x y) 'matched))
                 (circular-list 1 2) (circular-list 3 2 4))
            (every < (circular-list 1 2) (circular-list 3 2 4))))
(test "any and every call the final predicate once" '(last last 4)
      (let ((calls 0))
        (let ((a (any (lambda (x) (set! calls (+ calls 1))
                         (and (= x 2) 'last)) '(1 2)))
              (b (every (lambda (x) (set! calls (+ calls 1))
                           (if (= x 2) 'last 'first)) '(1 2))))
          (list a b calls))))
(test "any and every short-circuit before an unused dotted tail"
      '(found #f
        "The object tail, passed as an argument to any, is not the correct type."
        "The object tail, passed as an argument to every, is not the correct type."
        found #f #f "The object tail is not the correct type.")
      (list (any (lambda (x) 'found) '(1 . tail))
            (every (lambda (x) #f) '(1 . tail))
            (guard (e (else (error-object-message e)))
              (any (lambda (x) #f) '(1 . tail)))
            (guard (e (else (error-object-message e)))
              (every (lambda (x) x) '(1 . tail)))
            (any (lambda (x y) 'found) '(1 . tail) '(2))
            (every (lambda (x y) #f) '(1 . tail) '(2))
            (any (lambda (x y) #f) '(2) '(1 . tail))
            (guard (e (else (error-object-message e)))
              (any (lambda (x y) #f) '(1 . tail) '(2)))))
(test "any and every keep final predicate calls in tail position" '(done done)
      (let ((run (lambda (choose)
                   (let loop ((n 5000))
                     (if (= n 0) 'done
                         (choose (lambda (x) (loop (- n 1))) '(x)))))))
        (list (run any) (run every))))
(test "SRFI-1 traversals skip unused companions on empty input"
      '(() () () ok 9 9)
      (list (append-map #f '() 1)
            (append-map! #f '() 1)
            (filter-map #f '() 1)
            (begin (pair-for-each #f '() 1) 'ok)
            (pair-fold #f 9 '() 1)
            (pair-fold-right #f 9 '() 1)))
(test "fold finite plus circular" 46
      (fold + 0 '(1 2 3) (circular-list 10 20)))
(test "multi-list traversals ignore an unvisited dotted tail"
      '((5) (5) 1 (1 4) (5) (5))
      (list (map + '(1) '(4 . tail))
            (filter-map + '(1) '(4 . tail))
            (count < '(1) '(4 . tail))
            (append-map list '(1) '(4 . tail))
            (pair-fold (lambda (a b acc) (cons (+ (car a) (car b)) acc))
                       '() '(1) '(4 . tail))
            (pair-fold-right (lambda (a b acc) (cons (+ (car a) (car b)) acc))
                             '() '(1) '(4 . tail))))
(test "multi-list traversals skip arguments after an empty list"
      '(() 0 9 ())
      (list (map list '(1) '() 'unused)
            (count < '(1) '() 'unused)
            (pair-fold #f 9 '(1) '() 'unused)
            (zip '(1) '() 'unused)))
(test "folds stop before unvisited dotted tails" '(5 5)
      (list (fold + 0 '(1) '(4 5 . tail))
            (fold-right + 0 '(1) '(4 5 . tail))))
(test "folds validate all current tails at the stopping point" '(#t #t)
      (list (guard (e (#t #t)) (fold + 0 '(1) '(4 . tail)) #f)
            (guard (e (#t #t)) (fold-right + 0 '(1) '(4 . tail)) #f)))
(test "zip accepts a circular companion" '((1 a) (2 b) (3 a))
      (zip '(1 2 3) (circular-list 'a 'b)))
(test "pair-fold captures successors before pair mutation" '(3 2 1)
      (pair-fold (lambda (pair acc) (set-cdr! pair acc) pair)
                 '() (list 1 2 3)))
(test "apply" 6 (apply + '(1 2 3)))
(test "apply combines a prefix with empty and nonempty final lists"
      '((prefix) (prefix middle tail) (tail) ())
      (let ((collect (lambda args args))
            (tail (list 'tail)))
        (list (apply collect 'prefix '())
              (apply collect 'prefix 'middle tail)
              (apply collect tail)
              (apply collect '()))))
(test "apply preserves middle arguments when its stack grows"
      #t
      (let* ((middle (map number->string (iota 96)))
             (suffix (iota 2048 96))
             (expected (append middle suffix))
             (form (cons 'apply
                         (cons 'list
                               (append middle (list (list 'quote suffix)))))))
        (and (equal? (eval form (interaction-environment)) expected)
             (equal? (apply apply (cons list (append middle (list suffix))))
                     expected))))
(test "for-each" 6 (let ((sum 0)) (for-each (lambda (x) (set! sum (+ sum x))) '(1 2 3)) sum))
(test "for-each multiple stops at shortest" '(5 7)
      (let ((seen '()))
        (for-each (lambda (x y) (set! seen (cons (+ x y) seen)))
                  '(1 2 3)
                  '(4 5))
        (reverse seen)))
(test "for-each handles large lists" 20000
      (let ((count 0))
        (for-each (lambda (x) (set! count (+ count 1)))
                  (iota 20000))
        count))

;;; ============================================================================
;;; String ports
;;; ============================================================================

(section "String Ports")

(test "open-output-string" #t (output-port? (open-output-string)))
(test "get-output-string" "hello"
      (let ((p (open-output-string)))
        (display "hello" p)
        (get-output-string p)))
(test "get-output-string returns immutable string" #t
      (let ((p (open-output-string)))
        (display "a" p)
        (let ((s (get-output-string p)))
          (guard (e (#t #t))
            (string-set! s 0 #\x)
            #f))))
(test "open-input-string" #t (input-port? (open-input-string "test")))
(test "open-input-string range" "cd"
      (let ((p (open-input-string "abcdef" 2 4)))
        (list->string (list (read-char p) (read-char p)))))
(test "open-input-string Unicode range" #\x
      (read-char (open-input-string "λx" 1 2)))
(test "open-input-string observes source mutation" "zbc"
      (let ((source (string-copy "abc")))
        (let ((p (open-input-string source)))
          (string-set! source 0 #\z)
          (read-line p))))
(test "open-input-string retains source through allocation" "zbc"
      (let ((source (string-copy "abc")))
        (let ((p (open-input-string source)))
          (let loop ((n 20000))
            (if (= n 0)
                #f
                (begin
                  (cons n '())
                  (loop (- n 1)))))
          (string-set! source 0 #\z)
          (read-line p))))
(test "open-input-string tracks character position after re-encoding" #\b
      (let ((source (string-copy "ab")))
        (let ((p (open-input-string source)))
          (read-char p)
          (string-set! source 0 #\λ)
          (read-char p))))
(test "open-input-string tracks read-line position after re-encoding" #\d
      (let ((source (string-copy "abc\ndef")))
        (let ((p (open-input-string source)))
          (read-line p)
          (string-set! source 0 #\λ)
          (read-char p))))
(test "open-input-string validates range" #t
      (guard (e (#t #t))
        (open-input-string "abc" 3 2)
        #f))
(test "read-char from string" #\h
      (let ((p (open-input-string "hello")))
        (read-char p)))
(test "read-char-no-hang from string" #\h
      (read-char-no-hang (open-input-string "hello")))
(test "read-char-no-hang string eof" #t
      (eof-object? (read-char-no-hang (open-input-string ""))))
(test "read-char-no-hang special-file eof" #t
      (let ((port (open-input-file "/dev/null")))
        (eof-object? (read-char-no-hang port))))
(test "u8-ready? special-file eof" '(#t #t)
      (let ((port (open-binary-input-file "/dev/null")))
        (list (u8-ready? port)
              (eof-object? (read-u8 port)))))
(test "read/write-u8 binary file preserves bytes and port errors"
      '(0 195 169 255 "write-bytevector: not an output port")
      (let ((path (temporary-file-path)))
        (let ((out (open-binary-output-file path)))
          (write-u8 0 out)
          (write-u8 195 out)
          (write-u8 169 out)
          (write-u8 255 out)
          (close-output-port out))
        (let ((in (open-binary-input-file path)))
          (let ((result (list (read-u8 in) (read-u8 in)
                              (read-u8 in) (read-u8 in)
                              (guard (e (else (error-object-message e)))
                                (write-u8 0 in)))))
            (close-input-port in)
            (delete-file path)
            result))))
(test "read-u8 consumes a peeked byte and reports EOF on binary files"
      '((#t 0) 0 0 0 255 #t #t "read-bytevector: not an input port")
      (let ((path (temporary-file-path)) (wrong-direction #f))
        (call-with-binary-output-file path
          (lambda (p)
            (set! wrong-direction
                  (guard (e (else (error-object-message e))) (read-u8 p)))
            (write-bytevector #u8(0 255) p)))
        (let ((result
               (call-with-binary-input-file path
                 (lambda (p)
                   (list (parameterize ((current-input-port p))
                           (list (u8-ready?) (peek-u8)))
                         (peek-u8 p) (peek-u8 p) (read-u8 p) (read-u8 p)
                         (eof-object? (peek-u8 p)) (eof-object? (read-u8 p))
                         wrong-direction)))))
          (delete-file path)
          result)))
(test "call-with-binary-output-file writes and closes" '(#u8(0 255) #f)
      (let ((path (temporary-file-path))
            (port #f))
        (call-with-binary-output-file
          path
          (lambda (p)
            (set! port p)
            (write-bytevector #u8(0 255) p)))
        (let ((in (open-binary-input-file path)))
          (let ((bytes (read-bytevector 2 in)))
            (close-input-port in)
            (delete-file path)
            (list bytes (output-port-open? port))))))
(test "bytevector file I/O rejects textual ports" '(#t #t #t)
      (list
       (guard (e (#t #t))
         (call-with-input-file "/dev/null"
           (lambda (port) (read-bytevector 0 port)))
         #f)
       (guard (e (#t #t))
         (call-with-output-file "/dev/null"
           (lambda (port) (write-bytevector #u8() port)))
         #f)
       (guard (e (#t #t))
         (call-with-input-file "/dev/null"
           (lambda (port)
             (read-bytevector! (bytevector) port)))
         #f)))
(test "textual I/O rejects binary file ports" '(#t #t #t #t #t)
      (list
       (guard (e (#t #t))
         (let ((port (open-binary-output-file "/dev/null")))
           (guard (e (begin (close-output-port port) #t))
             (write-char #\A port)
             (close-output-port port)
             #f))
         #f)
       (guard (e (#t #t))
         (let ((port (open-binary-output-file "/dev/null")))
           (guard (e (begin (close-output-port port) #t))
             (write-string "A" port)
             (close-output-port port)
             #f))
         #f)
       (guard (e (#t #t))
         (let ((port (open-binary-output-file "/dev/null")))
           (guard (e (begin (close-output-port port) #t))
             (display "A" port)
             (close-output-port port)
             #f))
         #f)
       (guard (e (#t #t))
         (let ((port (open-binary-output-file "/dev/null")))
           (guard (e (begin (close-output-port port) #t))
             (newline port)
             (close-output-port port)
             #f))
         #f)
       (guard (e (#t #t))
         (let ((port (open-binary-input-file "/dev/null")))
           (guard (e (begin (close-input-port port) #t))
             (read-char port)
             (close-input-port port)
             #f))
         #f)))
(test "unread-char string port" '(#\h #\h #\h)
      (call-with-input-string "hello"
        (lambda (port)
          (let ((first (read-char port)))
            (list first
                  (unread-char first port)
                  (read-char port))))))
(test "unread-char unicode string port" '(#t #t)
      (call-with-input-string "λx"
        (lambda (port)
          (let ((char (read-char port)))
            (list (char=? char (integer->char 955))
                  (begin (unread-char char port)
                         (char=? (read-char port) char)))))))
(test "Unicode string-port peeks preserve position and unread history"
      '(#\λ #\λ #\λ #\𝄞 #\λ #\λ #\𝄞 #\雪 #t)
      (let ((p (open-input-string "zλ𝄞雪x" 1 4)))
        (let* ((first-peek (peek-char p))
               (second-peek (peek-char p))
               (first (read-char p))
               (next (peek-char p))
               (unread (unread-char first p)))
          (list first-peek second-peek first next unread
                (read-char p) (read-char p) (read-char p)
                (eof-object? (read-char p))))))
(test "unread-char follows a re-encoded source prefix" '(#\b #\c)
      (let* ((source (string-copy "abc"))
             (port (open-input-string source)))
        (read-char port)
        (let ((c (read-char port)))
          (string-set! source 0 #\𝄞)
          (unread-char c port)
          (list (read-char port) (read-char port)))))
(test "unread-char follows a shrinking sliced prefix" #\b
      (let* ((source (string-copy "z𝄞bc"))
             (slice (string-slice source 1 4))
             (port (open-input-string slice)))
        (read-char port)
        (let ((c (read-char port)))
          (string-set! source 1 #\a)
          (unread-char c port)
          (read-char port))))
(test "unread-char rejects a source character changed since reading" #t
      (let* ((source (string-copy "ab"))
             (port (open-input-string source))
             (c (read-char port)))
        (string-set! source 0 #\z)
        (guard (e (#t #t)) (unread-char c port) #f)))
(test "unread-char rejects intervening string reads" #t
      (let* ((port (open-input-string "aaa")) (c (read-char port)))
        (read-string 1 port)
        (guard (e (#t #t)) (unread-char c port) #f)))
(test "unread-char validates most recent character" #t
      (guard (e (#t #t))
        (call-with-input-string "ab"
          (lambda (port)
            (read-char port)
            (unread-char #\b port)))
        #f))
(test "failed file unread-char preserves UTF-8 input and supports NUL"
      '(#\λ "unread-char: character was not most recently read" #\X
        #\😀 "unread-char: character was not most recently read" #\Y
        #t #t #t)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (port) (write-string "λX😀Y" port) (write-char #\null port)))
        (let* ((port (open-input-file path))
               (first (read-char port))
               ; » shares λ's final UTF-8 byte; a failed pushback must not
               ; leave that byte in the input buffer.
               (bad-two (guard (e (else (error-object-message e)))
                          (unread-char #\» port)))
               (next (read-char port))
               (four-byte (read-char port))
               ; U+1E600 shares the final two bytes of U+1F600.
               (bad-four (guard (e (else (error-object-message e)))
                           (unread-char (integer->char #x1E600) port)))
               (after-four (read-char port))
               (zero (read-char port))
               (unread-zero (unread-char zero port))
               (zero-again (read-char port))
               (eof? (eof-object? (read-char port))))
          (close-input-port port)
          (delete-file path)
          (list first bad-two next four-byte bad-four after-four
                (char=? zero #\null) (char=? unread-zero zero)
                (and (char=? zero-again zero) eof?)))))
(test "file readiness preserves unread history and mixed reader state"
      '(#t #\λ #t #\λ #\λ 123 "" #t #\雪 #t #t)
      (let ((path (temporary-file-path)))
        (call-with-output-file path (lambda (p) (write-string "λ 123\n雪" p)))
        (let* ((port (open-input-file path))
               (ready1 (char-ready? port))
               (first (read-char port))
               (ready2 (char-ready? port))
               (unread (unread-char first port))
               (again (read-char port))
               (number (read port))
               (line (read-line port))
               (ready3 (char-ready? port))
               (last (read-char port))
               (ready4 (char-ready? port))
               (end (eof-object? (read-char port))))
          (close-input-port port)
          (delete-file path)
          (list ready1 first ready2 unread again number line ready3 last ready4 end))))
(test "call-with-output-string" "test"
      (call-with-output-string (lambda (p) (display "test" p))))
(test "string-port write-char handles ASCII and Unicode and still rejects NUL"
      '("Aλ" "write-char: null character cannot be stored in a string")
      (let ((p (open-output-string)))
        (write-char #\A p)
        (write-char #\λ p)
        (let ((message (guard (e (else (error-object-message e)))
                         (write-char (integer->char 0) p))))
          (list (get-output-string p) message))))
(test "large string-port writes preserve the existing prefix and later writes"
      '(20002 #\λ #\雪 #\𝄞)
      (let ((p (open-output-string)))
        (write-char #\λ p)
        (display (make-string 20000 #\雪) p)
        (write-char #\𝄞 p)
        (let ((s (get-output-string p)))
          (list (string-length s) (string-ref s 0)
                (string-ref s 20000) (string-ref s 20001)))))
(test "display uses the current byte width of a cached string"
      "abc|a𝄞c|azc"
      (let ((s (string-copy "abc")) (p (open-output-string)))
        (string-length s)
        (display s p)
        (display "|" p)
        (string-set! s 1 #\𝄞)
        (string-length s)
        (display s p)
        (display "|" p)
        (string-set! s 1 #\z)
        (display s p)
        (get-output-string p)))
(test "empty display leaves the output string intact and returns unspecific"
      '("" #!unspecific "λ!" #t)
      (let ((p (open-output-string)) (empty (string-copy "")))
        (display empty p)
        (let ((before (get-output-string p)))
          (display "λ" p)
          (let ((returned (display empty p)))
            (display "!" p)
            (list before returned (get-output-string p)
                  (eq? returned (if #f #f)))))))
(test "closed output string port retains text and rejects writes" '("λ𝄞" #f #t)
      (let ((p (open-output-string)))
        (display "λ𝄞" p)
        (close-output-port p)
        (close-output-port p)
        (let ((rejected (guard (e (#t #t)) (display "extra" p) #f)))
          (list (get-output-string p) (output-port-open? p) rejected))))
(test "empty closed output string port retains empty text" ""
      (let ((p (open-output-string)))
        (close-output-port p)
        (get-output-string p)))
(test "empty display validates bytevector output port state" '(#t #t)
      (let ((open (open-output-bytevector)) (closed (open-output-bytevector)))
        (display "" open)
        (close-output-port closed)
        (list (equal? (get-output-bytevector open) #u8())
              (guard (e (#t #t)) (display "" closed) #f))))
(test "call-with-port preserves string output for retrieval" "text"
      (let ((p (open-output-string)))
        (call-with-port p (lambda (port) (display "text" port)))
        (get-output-string p)))
(test "call-with-output-string permits closing its port in the callback" "text"
      (call-with-output-string
        (lambda (port) (display "text" port) (close-output-port port))))
(test "polar literals preserve exact zero angles" '(1/2 16 0)
      (list 1/2@0 #x10@0 0@1))
(test "polar conversion preserves huge exact radii" #t
      (let ((radius (expt 10 400)))
        (= (make-polar radius 0) radius)))
(test "polar conversion preserves signed inexact imaginary zero" '(#t #t)
      (let ((imaginary (imag-part (make-polar 2 -0.0))))
        (list (inexact? imaginary) (negative? (/ 1.0 imaginary)))))
(test "polar conversion handles an infinite radius at exact zero angle" #t
      (= (make-polar +inf.0 0) +inf.0))
(test "angle of nonnegative exact reals is exact zero"
      '(#t #t #t #t #t)
      (let ((n (expt 2 2000)))
        (list (eqv? (angle 0) 0) (eqv? (angle 1/2) 0)
              (eqv? (angle n) 0) (eqv? (angle (/ 1 n)) 0)
              (inexact? (angle (make-rectangular 3 0.0))))))
(test "two-argument atan preserves exact zero for nonnegative exact x"
      '(#t #t #t #t #t)
      (let ((n (expt 2 2000)))
        (list (eqv? (atan 0 0) 0) (eqv? (atan 0 1/2) 0)
              (eqv? (atan 0 n) 0) (eqv? (atan 0 (/ 1 n)) 0)
              (inexact? (atan 0 1.0)))))
(test "exact rational signs survive floating-point underflow"
      '(#t #t #t #t #t #t)
      (let* ((n (expt 2 2000)) (tiny (/ 1 n)) (negative (- tiny)))
        (list (not (zero? tiny)) (positive? tiny) (negative? negative)
              (eqv? (expt 0 tiny) 0)
              (> (angle negative) 3.0) (> (atan 0 negative) 3.0))))
(test "large integer square root rounds above an exact midpoint"
      '(#t #t #t)
      (let* ((base (expt 2 1000)) (ulp (expt 2 948))
             (mid (+ base (expt 2 947))) (square (* mid mid)))
        (list (= (sqrt (- square 1)) base)
              (= (sqrt (+ square 1)) (+ base ulp))
              (and (exact? (sqrt square)) (= (sqrt square) mid)))))
(test "large rational square root rounds across an exact midpoint"
      '(#t #t)
      (let* ((base (expt 2 1000)) (ulp (expt 2 948))
             (mid (+ base (expt 2 947))) (triple (* 3 mid mid)))
        (list (= (sqrt (/ (- triple 1) 3)) base)
              (= (sqrt (/ (+ triple 1) 3)) (+ base ulp)))))
(test "large square roots round across the overflow boundary"
      '(#f #t #f #t)
      (let* ((mid (- (expt 2 1024) (expt 2 970))) (square (* mid mid)))
        (list (infinite? (sqrt (- square 1)))
              (infinite? (sqrt (+ square 1)))
              (infinite? (sqrt (/ (- (* 3 square) 1) 3)))
              (infinite? (sqrt (/ (+ (* 3 square) 1) 3))))))
(test "tiny rational square root rounds across an exact midpoint"
      '(#t #t)
      (let* ((base (/ 1 (expt 2 600))) (ulp (/ 1 (expt 2 652)))
             (mid (+ base (/ ulp 2))) (square (* mid mid))
             (epsilon (/ (* ulp ulp) 3)))
        (list (= (sqrt (- square epsilon)) base)
              (= (sqrt (+ square epsilon)) (+ base ulp)))))
(test "exact->inexact converts mixed complex components"
      '(#t #t #t #t #t #t)
      (let* ((n (expt 2 2000))
             (a (exact->inexact (make-rectangular 3 1.0)))
             (b (exact->inexact (make-rectangular 1.0 3)))
             (c (exact->inexact (make-rectangular n 1.0)))
             (d (exact->inexact (make-rectangular 3 -0.0))))
        (list (inexact? (real-part a)) (inexact? (imag-part b))
              (infinite? (real-part c)) (inexact? (real-part d))
              (inexact? (imag-part d)) (negative? (/ 1.0 (imag-part d))))))
(test "complex conversion retains underflowed imaginary zero"
      '(#t #t #t #t)
      (let* ((n (expt 2 2000))
             (a (exact->inexact (make-rectangular 1 (/ 1 n))))
             (b (exact->inexact (make-rectangular 1 (- (/ 1 n))))))
        (list (inexact? (imag-part a)) (positive? (/ 1.0 (imag-part a)))
              (inexact? (imag-part b)) (negative? (/ 1.0 (imag-part b))))))
(test "polar numbers parse consistently through read and string->number" #t
      (let ((text "#x10@1"))
        (= (read (open-input-string text)) (string->number text))))
(test "call-with-input-string" #\a
      (call-with-input-string "abc" (lambda (p) (read-char p))))
(test "with-output-to-string" "test"
      (with-output-to-string (lambda () (display "test"))))
(test "with-input-from-string" #\a
      (with-input-from-string "abc" read-char))
(test "with-output-to-string restores on continuation escape" "after"
      (let ((old (current-output-port))
            (p (open-output-string))
            (escape #f))
        (set-current-output-port! p)
        (call/cc
          (lambda (k)
            (set! escape k)
            (with-output-to-string (lambda () (escape #t)))))
        (display "after")
        (set-current-output-port! old)
        (get-output-string p)))
(test "with-input-from-string restores on continuation escape" #\z
      (let ((old (current-input-port))
            (p (open-input-string "z"))
            (escape #f))
        (set-current-input-port! p)
        (let ((result
               (begin
                 (call/cc
                   (lambda (k)
                     (set! escape k)
                     (with-input-from-string "abc" (lambda () (escape #t)))))
                 (read-char))))
          (set-current-input-port! old)
          result)))
(test "string-port?" #t (string-port? (open-output-string)))
(test "string-port? file" #f (string-port? (current-output-port)))

;;; ============================================================================
;;; File Port Dynamic Extents
;;; ============================================================================

(section "File Port Dynamic Extents")

(test "call-with-output-file preserves port on continuation escape" #\x
      (let ((escaped-port #f)
            (path (temporary-file-path)))
        (call/cc
          (lambda (k)
            (call-with-output-file
              path
              (lambda (p)
                (set! escaped-port p)
                (display "x" p)
                (flush-output-port p)
                (k #t)))))
        (let ((result
               (call-with-input-file
                 path
                 (lambda (p) (read-char p)))))
          (close-output-port escaped-port)
          (delete-file path)
          result)))

(test "port wrappers forward zero, one and multiple values on normal return"
      '(() (x) (a b c) #f)
      (let* ((path (temporary-file-path))
             (port (open-input-string ""))
             (out (call-with-values
                    (lambda ()
                      (with-output-to-file path
                        (lambda () (write 'x) (values))))
                    list))
             (in (call-with-values
                   (lambda () (with-input-from-file path read))
                   list))
             (many (call-with-values
                     (lambda ()
                       (call-with-port port (lambda (p) (values 'a 'b 'c))))
                     list)))
        (delete-file path)
        (list out in many (input-port-open? port))))

(test "with-output-to-file restores on continuation escape" "after"
      (let ((old (current-output-port))
            (p (open-output-string))
            (escaped-port #f)
            (path (temporary-file-path)))
        (set-current-output-port! p)
        (call/cc
          (lambda (k)
            (with-output-to-file
              path
              (lambda ()
                (set! escaped-port (current-output-port))
                (k #t)))))
        (display "after")
        (set-current-output-port! old)
        (close-output-port escaped-port)
        (delete-file path)
        (get-output-string p)))

;;; ============================================================================
;;; Case and Do
;;; ============================================================================

(section "Case and Do")

(test "case match" 'composite
      (case (* 2 3) ((2 3 5 7) 'prime) ((1 4 6 8 9) 'composite)))
(test "case else" 'other
      (case 10 ((1 2) 'small) ((3 4) 'medium) (else 'other)))
(test "case evaluates key once" 1
      (let ((count 0))
        (case (begin (set! count (+ count 1)) 'c)
          ((a) 'a)
          ((b) 'b)
          ((c) count)
          (else 'other))))
(test "do loop" 15
      (do ((i 0 (+ i 1)) (sum 0 (+ sum i))) ((= i 5) (+ sum i))))

;;; ============================================================================
;;; Delay/Force
;;; ============================================================================

(section "Delay and Force")

(test "delay/force" 10 (force (delay (+ 5 5))))
(test "force memoizes" #t
      (let* ((count 0)
             (p (delay (begin (set! count (+ count 1)) count))))
        (force p)
        (force p)
        (= count 1)))
(test "promise? delay" #t (promise? (delay 1)))
(test "promise? non-promise" #f (promise? (lambda () 1)))
(test "make-promise" 42 (force (make-promise 42)))
(test "make-promise preserves promise" #t
      (let ((p (delay 3)))
        (eq? p (make-promise p))))
(test "delay-force" 9 (force (delay-force (delay (+ 4 5)))))
(test "eof-object" #t (eof-object? (eof-object)))

;;; ============================================================================
;;; Bignums
;;; ============================================================================

(section "Bignums")

(test "bignum add" 20000000000000000000 (+ 10000000000000000000 10000000000000000000))
(test "bignum mult" 100000000000000000000000000000000000000 (* 10000000000000000000 10000000000000000000))
(test "factorial 50" 30414093201713378043612608166064768844377641568960512000000000000
      (letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1))))))) (fact 50)))
(test "random-integer accepts bignum bound" #t
      (let* ((bound (expt 2 70))
             (value (random-integer bound)))
        (and (exact-integer? value)
             (>= value 0)
             (< value bound))))

;;; ============================================================================
;;; Multiple values
;;; ============================================================================

(section "Multiple Values")

(test "values/call-with-values" 3
      (call-with-values (lambda () (values 1 2)) +))
(test "call-with-values forwards a large ordered argument list"
      #t
      (let ((expected (iota 5000)))
        (equal? expected
                (call-with-values (lambda () (apply values expected)) list))))
(test "call/cc continuation accepts multiple values" '(1 2)
      (call-with-values
        (lambda () (call/cc (lambda (k) (k 1 2))))
        list))
(test "call/cc continuation accepts zero values" '()
      (call-with-values
        (lambda () (call/cc (lambda (k) (k))))
        list))
(test "direct escapes skip pending work and preserve all values"
      '(() (1) (1 2 3) (normal))
      (let ((run (lambda (n)
                   (call-with-values
                     (lambda ()
                       (call/cc
                         (lambda (k)
                           (if (= n 0) (k))
                           (if (= n 1) (+ 100 (k 1)))
                           (if (= n 2) (k 1 2 3))
                           'normal)))
                     list))))
        (run 3)
        (map run '(0 1 2 3))))

(test "reentering a direct escape restores its caller after collection"
      '(11 12 13)
      (let ((resume #f) (results '()))
        (define (run)
          (+ 10 (call/cc
                  (lambda (out)
                    (+ 100 (out (call/cc (lambda (k) (set! resume k) 1))))))))
        (run)
        (let ((value (run)))
          (set! results (cons value results))
          (if (< value 13)
              (begin (gc-flip) (resume (- value 9)))
              (reverse results)))))

(test "a receiver also used as an ordinary procedure keeps its argument"
      '(7 9 7 9)
      (let ((receive (lambda (k) (k 7) 9)))
        (list (call/cc receive) (receive list)
              (call/cc receive) (receive list))))

(test "indirect, assigned and captured continuations remain first class"
      '(#t 9 12)
      (list (call/cc (lambda (k) (continuation? k)))
            (call/cc (lambda (k) (set! k (lambda (x) (+ 2 x))) (k 7)))
            (call/cc (lambda (k) (map (lambda (v) (k v)) '(12 13))))))

(test "tail-position call/cc returns to the original caller"
      42
      (let ()
        (define (bounce n)
          (if (zero? n)
              32
              (call/cc (lambda (k) (bounce (- n 1))))))
        (+ 10 (bounce 2000))))

;; A direct-only receiver cannot reference k inside a dynamic-wind thunk.
;; Install a wind frame explicitly to exercise a change at the direct call.
(test "direct escape crosses a wind frame and forwards multiple values"
      '((a b) (a b) (after after))
      (let ((events '()))
        (define (enter)
          (set! *wind-stack*
            (cons (cons (lambda () #f)
                        (lambda () (gc-flip) (set! events (cons 'after events))))
                  *wind-stack*)))
        (define (receive k) (enter) (k 'a 'b) 'missed)
        (define (run) (call-with-values (lambda () (call/cc receive)) list))
        (let* ((first (run)) (second (run)))
          (list first second events))))

(test "dynamic-wind continuation forwards multiple values" '((a b) (before after))
      (let ((log '()))
        (list
          (call-with-values
            (lambda ()
              (dynamic-wind
                (lambda () (set! log (cons 'before log)))
                (lambda ()
                  (call/cc
                    (lambda (k)
                      (k 'a 'b))))
                (lambda () (set! log (cons 'after log)))))
            list)
          (reverse log))))

(test "saved wind stack survives collection and repeated reentry"
      '(in out in out in out)
      (let ((again #f) (events '()))
        (define (note tag) (set! events (cons tag events)))
        (let ((n (dynamic-wind
                   (lambda () (note 'in))
                   (lambda () (call/cc (lambda (k) (set! again k) 0)))
                   (lambda () (note 'out)))))
          (if (< n 2)
              (begin (gc-flip) (again (+ n 1)))
              (reverse events)))))

(test "dynamic-wind rejects circular wind stacks"
      #t
      (let ((cycle (cons (cons (lambda () #f) (lambda () #f)) '())))
        (set-cdr! cycle cycle)
        (guard (e (#t #t))
          (do-wind cycle '())
          #f)))

(define-values (defined-a defined-b) (values 7 8))
(test "define-values" 15 (+ defined-a defined-b))
(define define-values-prior 41)
(define-values (define-values-prior) (values (+ define-values-prior 1)))
(test "define-values producer sees prior top-level binding" 42 define-values-prior)
(test "define-values initializers see unassigned internal names" '(#t #t)
      (list (guard (e (#t #t))
              (let () (define-values (x) (values x)) x) #f)
            (guard (e (#t #t))
              (let () (define-values (x y) (values 1 x)) (list x y)) #f)))
(test "define-values keeps distinct producers and supports dotted formals"
      '(1 2 3 (4 5))
      (let ()
        (define-values (a) (values 1))
        (define-values (b c . rest) (values 2 3 4 5))
        (list a b c rest)))
(test "define-values keeps its cursor private and runs the producer once"
      '(1 11 12 13 14 15 16 (17 18))
      (let ((calls 0))
        (define-values (vals value a b c d . rest)
          (begin (set! calls (+ calls 1))
                 (values 11 12 13 14 15 16 17 18)))
        (list calls vals value a b c d rest)))
(test "wide define-values binds the entire sequence in order" #t
      (let* ((numbers (iota 128))
             (names (map (lambda (n)
                           (string->symbol
                            (string-append "bound-" (number->string n))))
                         numbers)))
        (equal? numbers
                (eval `(let ()
                         (define-values ,names (values ,@numbers))
                         (list ,@names))
                      user-initial-environment))))
(test "define-values enforces fixed-formal value count" '(#t #t #t)
      (list
       (guard (e (#t #t))
         (let () (define-values (a) (values 1 2)) a)
         #f)
       (guard (e (#t #t))
         (let () (define-values () (values 1)) #t)
         #f)
       (guard (e (#t #t))
         (let () (define-values (a b) (values 1)) a)
         #f)))
(test "let-values parallel"
      3
      (let ((x 1))
        (let-values (((x y) (values 2 x)))
          (+ x y))))
(test "let-values supports multiple parallel clauses"
      '(3 (1 10))
      (list
       (let-values (((a) (values 1))
                    ((b) (values 2)))
         (+ a b))
       (let ((x 10))
         (let-values (((x) (values 1))
                      ((y) (values x)))
           (list x y)))))
(test "parallel value producers use outer bindings despite list replacements"
      '(6 8 replacement)
      (let ((x 8))
        (fluid-let ((list (lambda args 'replacement)))
          (let-values (((x) (values 1)) ((y) (values x)) ((z) (values 5)))
            (cons (+ x z) (cons y (cons (list 1) '())))))))
(test "define-values isolates internal list access from user calls"
      '(1 2 (3 4) custom)
      (fluid-let ((car (lambda args 'custom)) (cdr (lambda args 'custom)))
        (let ()
          (define-values (x y . zs) (values 1 2 3 4))
          (list x y zs (car zs)))))
(test "let*-values sequential"
      5
      (let*-values (((x y) (values 2 1))
                    ((z) (+ x y)))
        (+ z x)))
(define arity-proc
  (case-lambda
    (() 'zero)
    ((x) x)
    ((x y) (+ x y))
    ((a b c d e) (+ a b c d e))))
(test "case-lambda zero" 'zero (arity-proc))
(test "case-lambda one" 4 (arity-proc 4))
(test "case-lambda two" 9 (arity-proc 4 5))
(test "case-lambda five" 15 (arity-proc 1 2 3 4 5))
(define rest-arity-proc
  (case-lambda
    ((x y . rest) rest)
    (args args)))
(test "case-lambda dotted rest" '(3 4) (rest-arity-proc 1 2 3 4))
(test "case-lambda rest formals" '(1) (rest-arity-proc 1))
(test "case-lambda preserves the first matching clause across repeated calls"
      '(two rest two one rest rest)
      (let ((f (case-lambda ((a b) 'two) ((a) 'one)
                            ((a b . xs) 'rest) ((a b c) 'three))))
        (list (f 1 2) (f 1 2 3) (f 3 4) (f 1) (f 1 2 3)
              (f 1 2 3 4 5 6 7 8 9))))
(test "case-lambda does not call the user's list or cons internally"
      '(5 user)
      (let ((f (fluid-let ((list (lambda args 'user)) (cons (lambda args 'user)))
                 (case-lambda ((x y) (+ x y)) ((x) (cons x '()))))))
        (fluid-let ((cons (lambda args 'user)))
          (list (f 2 3) (f 1)))))
(test "case-lambda clauses share their lexical bindings across calls" '(1 3 6 6)
      (let ((n 0))
        (let ((f (case-lambda (() n)
                              ((x) (set! n (+ n x)) n))))
          (let* ((a (f 1)) (b (f 2)) (c (f 3)))
            (list a b c (f))))))
(test "case-lambda retains lexical hygiene and recursive closures" '(outer 7)
      (let ((clauses 'outer))
        (list ((case-lambda (() clauses)))
              (letrec ((f (case-lambda (() (f 7)) ((x) x))))
                (f)))))
(test "dynamic-wind preserves multiple values" '((1 2) (before after))
      (let ((events '()))
        (list
         (call-with-values
           (lambda ()
             (dynamic-wind
               (lambda () (set! events (cons 'before events)))
               (lambda () (values 1 2))
               (lambda () (set! events (cons 'after events)))))
           list)
         (reverse events))))

;;; ============================================================================
;;; List Utilities
;;; ============================================================================

(section "List Utilities")

(test "filter" '(2 4 6) (filter even? '(1 2 3 4 5 6)))
(test "remove" '(1 3 5) (remove even? '(1 2 3 4 5 6)))
(test "list-deletor" '(1 3 5) ((list-deletor even?) '(1 2 3 4 5 6)))
(test "find" 4 (find even? '(1 3 4 5 6)))
(test "find not found" #f (find even? '(1 3 5 7)))
(test "any true" #t (any even? '(1 3 4 5)))
(test "any false" #f (any even? '(1 3 5 7)))
(test "every true" #t (every odd? '(1 3 5 7)))
(test "every false" #f (every odd? '(1 2 3 4)))
(test "count" 3 (count even? '(1 2 3 4 5 6)))
(test "count multiple lists" 3
      (count < '(1 2 4 8) '(2 4 6 8 10 12)))
(test "fold" 15 (fold + 0 '(1 2 3 4 5)))
(test "fold-right" '(1 2 3 4 5) (fold-right cons '() '(1 2 3 4 5)))
(test "fold-right reads earlier elements after later callbacks"
      '((9 2 3) ((9 a) (2 b) (3 c)))
      (list (let ((xs (list 1 2 3)))
              (fold-right (lambda (x acc)
                            (if (= x 3) (set-car! xs 9))
                            (cons x acc))
                          '() xs))
            (let ((xs (list 1 2 3)))
              (fold-right (lambda (x y acc)
                            (if (= x 3) (set-car! xs 9))
                            (cons (list x y) acc))
                          '() xs '(a b c)))))
(test "fold multiple lists" '(c 3 b 2 a 1)
      (fold cons* '() '(a b c) '(1 2 3 4 5)))
(test "fold-right multiple lists" '(a 1 b 2 c 3)
      (fold-right cons* '() '(a b c) '(1 2 3 4 5)))
(test "unfold preserves callback order and the supplied tail"
      '((0 1 . tail) (p f g p f g p t) #t)
      (let ((events '()) (tail (list 'tail)))
        (define (note event) (set! events (cons event events)))
        (let ((result (unfold (lambda (n) (note 'p) (= n 2))
                              (lambda (n) (note 'f) n)
                              (lambda (n) (note 'g) (+ n 1))
                              0 (lambda (n) (note 't) tail))))
          (list (cons (car result) (cons (cadr result) 'tail))
                (reverse events) (eq? (cddr result) tail)))))
(test "unfold accepts a dotted tail" '(0 1 . tail)
      (unfold (lambda (n) (= n 2)) (lambda (n) n)
              (lambda (n) (+ n 1)) 0 (lambda (n) 'tail)))
(test "unfold preserves earlier results across continuation re-entry"
      '((0 1 2) (0 9 2))
      (let ((resume #f) (step 0) (results '()))
        (let ((result (unfold (lambda (n) (= n 3))
                              (lambda (n)
                                (if (= n 1)
                                    (call/cc (lambda (k) (set! resume k) n))
                                    n))
                              (lambda (n) (+ n 1)) 0)))
          (set! results (cons result results))
          (if (= step 0)
              (begin (set! step 1) (resume 9))
              (reverse results)))))
(test "unfold handles a long result" 400000
      (length (unfold (lambda (n) (= n 400000))
                      (lambda (n) n) (lambda (n) (+ n 1)) 0)))
(test "unfold-right computes the value before advancing a mutable seed"
      '(2 1 0 tail)
      (let ((seed (list 0)))
        (unfold-right (lambda (s) (= (car s) 3))
                      car
                      (lambda (s) (set-car! s (+ (car s) 1)) s)
                      seed '(tail))))
(test "unfold-right calls its callbacks in seed order"
      '((1 0) (p f g p f g p))
      (let ((events '()))
        (define (note event) (set! events (cons event events)))
        (let ((result (unfold-right (lambda (s) (note 'p) (= s 2))
                                    (lambda (s) (note 'f) s)
                                    (lambda (s) (note 'g) (+ s 1)) 0)))
          (list result (reverse events)))))
(test "pair-fold multiple lists" '(c 3 b 2 a 1)
      (pair-fold (lambda (xs ys acc)
                   (cons* (car xs) (car ys) acc))
                 '() '(a b c) '(1 2 3 4 5)))
(test "pair-fold-right multiple lists" '(a 1 b 2 c 3)
      (pair-fold-right (lambda (xs ys acc)
                         (cons* (car xs) (car ys) acc))
                       '() '(a b c) '(1 2 3 4 5)))
(test "multi-list right folds visit from right to left" '((1 2 3) (3 2 1))
      (let ((seen '()))
        (let ((result (fold-right (lambda (x y acc)
                                    (set! seen (cons x seen))
                                    (cons (+ x y) acc))
                                  '() '(1 2 3) '(0 0 0))))
          (list result (reverse seen)))))
(test "multi-list right folds preserve captured pairs" '((99 2) ((a x) (b y)))
      (let ((xs (list 1 2)) (as (list 'a 'b)))
        (list (fold-right (lambda (x y acc)
                            (if (= x 2) (set-car! xs 99))
                            (cons x acc))
                          '() xs '(0 0))
              (pair-fold-right (lambda (a b acc)
                                 (set-cdr! a '())
                                 (cons (list (car a) (car b)) acc))
                               '() as '(x y)))))
(test "multi-list right folds allow continuation re-entry"
      '(((11 22 33) (11 99)) ((11 22 33) (11 99)))
      (let ((check
             (lambda (fold-it)
               (let ((saved #f) (reentered? #f) (results '()))
                 (let ((result
                        (fold-it (lambda (x y acc)
                                   (if (and (= x 2) (not reentered?))
                                       (call/cc
                                        (lambda (k)
                                          (set! saved k)
                                          (cons (+ x y) acc)))
                                       (cons (+ x y) acc))))))
                   (set! results (cons result results))
                   (if reentered?
                       (reverse results)
                       (begin (set! reentered? #t) (saved '(99)))))))))
        (list (check (lambda (f) (fold-right f '() '(1 2 3) '(10 20 30))))
              (check (lambda (f)
                       (pair-fold-right
                        (lambda (a b acc) (f (car a) (car b) acc))
                        '() '(1 2 3) '(10 20 30)))))))
(test "pair-for-each multiple lists and shortest termination"
      '((a 1) (b 2) (c 3))
      (let ((seen '()))
        (pair-for-each (lambda (xs ys)
                         (set! seen (cons (list (car xs) (car ys)) seen)))
                       '(a b c) '(1 2 3 4))
        (reverse seen)))
(test "pair-for-each finite plus circular list"
      '((a x) (b y) (c x))
      (let ((seen '())
            (cycle (circular-list 'x 'y)))
        (pair-for-each (lambda (xs ys)
                         (set! seen (cons (list (car xs) (car ys)) seen)))
                       '(a b c) cycle)
        (reverse seen)))
(test "pair-for-each snapshots successors before mutation"
      '(a b c)
      (let ((lst (list 'a 'b 'c))
            (seen '()))
        (pair-for-each (lambda (pair)
                         (set! seen (cons (car pair) seen))
                         (set-cdr! pair '()))
                       lst)
        (reverse seen)))
(test "filter-map multiple lists" '(3 18)
      (filter-map (lambda (a b) (if (< a b) (+ a b) #f))
                  '(1 4 8) '(2 3 10)))
(test "append-map!" '(1 2 3 4)
      (append-map! (lambda (x) (list x (+ x 1))) '(1 3)))
(test "partition! observes tail changes made by its predicate" '((1) ())
      (let ((xs (list 1 2 3)))
        (call-with-values
          (lambda ()
            (partition! (lambda (x)
                          (if (= x 1) (set-cdr! xs '()))
                          (odd? x))
                        xs))
          list)))
(test "partition retains the current successor across its predicate" '((1 3) (2))
      (let ((xs (list 1 2 3)))
        (call-with-values
          (lambda ()
            (partition (lambda (x)
                         (if (= x 1) (set-cdr! xs '()))
                         (odd? x))
                       xs))
          list)))
(test "append! replaces dotted prefix tail" '(1 2 4)
      (append! '(1 2 . 3) '(4)))
(test "map! rejects shorter companion before mutation"
      'ok
      (let ((lst (list 1 2 3)))
        (guard (e (#t (if (equal? lst '(1 2 3)) 'ok 'mutated)))
          (map! + lst '(10 20))
          'no-error)))
(test "map! skips unused companion on empty input" 'ok
      (begin (map! #f '() 1) 'ok))
(test "multi-list traversals preserve companion successors across callbacks"
      '((5 7 9) (5 7 9) 2 1 0)
      (list
       (let ((xs (list 1 2 3)) (ys (list 4 5 6)))
         (map! (lambda (x y) (if (= x 1) (set-cdr! ys '())) (+ x y)) xs ys))
       (let ((xs (list 1 2 3)) (ys (list 4 5 6)))
         (filter-map (lambda (x y) (if (= x 1) (set-cdr! xs '())) (+ x y)) xs ys))
       (let ((xs (list 1 2 3)) (ys (list 4 5 6)))
         (list-index (lambda (x y) (if (= x 1) (set-cdr! ys '())) (= (+ x y) 9)) xs ys))
       (let ((xs (list 1 2 3)) (ys (list 4 5 6)))
         (count (lambda (x y) (if (= x 1) (set-cdr! ys '())) (= (+ x y) 9)) xs ys))
       (let ((xs (list 1 2 3)) (ys (list 4 5 6)))
         (count (lambda (x y) (if (= x 1) (set-cdr! xs '())) (= (+ x y) 9)) xs ys))))
(test "map! accepts a long circular companion"
      '(11 22 13)
      (let ((lst (list 1 2 3)))
        (map! + lst (circular-list 10 20))
        lst))
(test "delete-duplicates preserves one false value" '(#f)
      (delete-duplicates '(#f #f)))
(test "delete-duplicates preserves first equal objects, including cycles" '(#t #t #t)
      (let* ((first (list 'a)) (same (list 'a))
             (one (circular-list 'x)) (two (circular-list 'x 'x))
             (input (list first same one two "λ" (string-copy "λ")))
             (result (delete-duplicates input)))
        (list (= (length result) 3)
              (and (eq? (car result) first) (eq? (cadr result) one))
              (equal? result
                      (delete-duplicates input (lambda (a b) (equal? a b)))))))
(test "identity duplicate removal retains the first distinct objects"
      '(#t #t)
      (map (lambda (cmp)
             (let* ((a (vector 1)) (b (vector 1)) (c (circular-list 1))
                    (input (list a #f b a c b #f c))
                    (kept (delete-duplicates input cmp)))
               (and (= (length input) 8)
                    (= (length kept) 4)
                    (every eq? kept (list a #f b c))
                    (every eq? (delete-duplicates! input cmp) kept))))
           (list eq? eqv?)))
(test "eqv? duplicate removal matches the predicate on mixed numbers" '(#t #t)
      (let* ((a (string->number "+nan.0")) (b (string->number "+nan.0"))
             (xs (list 0.0 -0.0 1 1.0 a b a (expt 2 100) (expt 2 100)
                       1/3 (/ 2 6) 0.0 -0.0 1 1.0))
             (expected (delete-duplicates xs (lambda (x y) (eqv? x y)))))
        (list (list= eqv? (delete-duplicates xs eqv?) expected)
              (list= eqv? (delete-duplicates! xs eqv?) expected))))
(test "destructive identity duplicate removal preserves links of discarded pairs"
      '(#t #t)
      (map (lambda (cmp)
             (let* ((a (list 'x)) (b (list 'x))
                    (xs (list a b b a)) (removed (cddr xs)))
               (and (eq? xs (delete-duplicates! xs cmp))
                    (null? (cdr removed)) (null? (cddr xs))
                    (eq? a (car xs)) (eq? b (cadr xs)))))
           (list eq? eqv?)))
(test "delete-duplicates! preserves pair sharing with atomic keys" '(#t #t #t #t)
      (let* ((xs (list 'a 'b 'a 'c 'b))
             (second (cdr xs)) (removed (cddr xs))
             (fourth (cdddr xs)) (result (delete-duplicates! xs)))
        (list (eq? result xs) (equal? result '(a b c))
              (eq? (cdr second) fourth) (eq? (cdr removed) fourth))))
(test "delete-duplicates! preserves links of pairs removed in later passes" #t
      (let* ((xs (list 'a 'b 'b 'a)) (removed (cddr xs)))
        (delete-duplicates! xs)
        (null? (cdr removed))))
(test "delete-duplicates! handles keys that reference its own pairs" #t
      (let ((run (lambda (cmp)
                   (let* ((xs (list #f #f #f)) (tail (cdr xs)))
                     (set-car! xs tail)
                     (set-car! tail tail)
                     (set-car! (cdr tail) 'end)
                     (let ((result (if cmp (delete-duplicates! xs cmp)
                                       (delete-duplicates! xs))))
                       (list (length result) (eq? result xs)
                             (eq? (car result) tail)))))))
        (equal? (run #f) (run (lambda (a b) (equal? a b))))))
(test "empty list searches skip unused comparators"
      '(#f #f () () () () () ())
      (list (member 1 '() #f)
            (assoc 1 '() #f)
            (delete 1 '() #f)
            (delete-duplicates '() #f)
            (delete! 1 '() #f)
            (delete-duplicates! '() #f)
            (alist-delete 1 '() #f)
            (alist-delete! 1 '() #f)))
(test "reduce-right uses final element as base" '(1 . 2)
      (reduce-right cons 'end '(1 2)))
(test "reduce-right singleton skips identity" 4
      (reduce-right + 99 '(4)))
(test "alist->hash-table last duplicate wins" 2
      (hash-table-ref (alist->hash-table '((a . 1) (a . 2))) 'a))
(test "take" '(1 2 3) (take '(1 2 3 4 5) 3))
(test "take creates a fresh spine and shares its elements" '(#t #t #t 1)
      (let* ((element (list 'value)) (source (list element 2 3))
             (prefix (take source 2)) (shared? (eq? (car prefix) element)))
        (set-car! prefix 1)
        (list (not (eq? prefix source)) shared? (eq? (car source) element)
              (car prefix))))
(test "take handles a long prefix" '(250000 0 249999)
      (let ((prefix (take (iota 250000) 250000)))
        (list (length prefix) (car prefix) (last prefix))))
(test "drop" '(4 5) (drop '(1 2 3 4 5) 3))
(test "take/drop dotted list" '((1 2) (3 . end))
      (let ((lst (cons 1 (cons 2 (cons 3 'end)))))
        (list (take lst 2) (drop lst 2))))
(test "take/drop reject counts beyond finite list" '(#t #t)
      (list
       (guard (e (#t #t)) (take '(1 2 3) 4) #f)
       (guard (e (#t #t)) (drop '(1 2 3) 4) #f)))
(test "list-copy preserves dotted tail" '(1 2 3 . end)
      (list-copy (cons 1 (cons 2 (cons 3 'end)))))
(test "list-copy creates fresh pairs and shares elements and the dotted tail"
      '(#f #f #t #t)
      (let* ((element (vector 'element))
             (tail (vector 'tail))
             (source (cons element (cons 'middle tail)))
             (copy (list-copy source)))
        (list (eq? copy source) (eq? (cdr copy) (cdr source))
              (eq? (car copy) element) (eq? (cddr copy) tail))))
(test "list-copy rejects a circular spine" #t
      (guard (e (#t #t)) (list-copy (circular-list 'a 'b)) #f))
(test "count-pairs handles proper, dotted, circular, prefixed, and atomic objects"
      '(3 3 3 4 0)
      (let ((cycle (circular-list 'a 'b 'c)))
        (list (count-pairs '(1 2 3))
              (count-pairs (cons 1 (cons 2 (cons 3 'end))))
              (count-pairs cycle)
              (count-pairs (cons 'prefix cycle))
              (count-pairs 42))))
(test "finite-list consumers accept zero-length dotted lists" '(42 42 ())
      (list (list-copy 42) (take-right 42 0) (drop-right 42 0)))
(test "take/drop circular list" '((a b a b) (b a b a))
      (let ((lst (circular-list 'a 'b)))
        (list (take lst 4) (take (drop lst 3) 4))))
(test "take-right rejects count beyond length" #t
      (guard (e (#t #t)) (take-right '(1 2 3) 5) #f))
(test "drop-right rejects count beyond length" #t
      (guard (e (#t #t)) (drop-right '(1 2 3) 5) #f))
(test "split-at rejects count beyond length" #t
      (guard (e (#t #t))
        (call-with-values
          (lambda () (split-at '(1 2 3) 5))
          list)
        #f))
(test "split-at! rejects count beyond length" #t
      (guard (e (#t #t))
        (let ((lst (list 1 2 3)))
          (call-with-values
            (lambda () (split-at! lst 5))
            list))
        #f))
(test "take! rejects count beyond length" #t
      (guard (e (#t #t))
        (let ((lst (list 1 2 3)))
          (take! lst 5))
        #f))
(test "destructive list bounds reject the first missing pair without mutation"
      '((1 2 3) (1 2 3) (1 2 3))
      (map (lambda (proc)
             (let ((lst (list 1 2 3)))
               (guard (e (#t lst)) (proc lst 4) 'no-error)))
           (list take! drop-right! split-at!)))
(test "destructive list bounds reject nonzero counts on empty lists"
      '(#t #t #t)
      (map (lambda (proc)
             (guard (e (#t #t)) (proc '() 1) #f))
           (list take! drop-right! split-at!)))
(test "destructive list prefixes support dotted inputs"
      '((1 2) (1 2) ((1 2) tail))
      (list (take! (cons 1 (cons 2 'tail)) 2)
            (drop-right! (cons 1 (cons 2 'tail)) 0)
            (call-with-values
              (lambda () (split-at! (cons 1 (cons 2 'tail)) 2)) list)))
(test "destructive zero-length prefixes accept atoms" '(() () (() tail))
      (list (take! 'tail 0) (drop-right! 'tail 0)
            (call-with-values (lambda () (split-at! 'tail 0)) list)))
(test "searches stop before an unvisited dotted tail" '(2 1 (1) (2 . tail))
      (list (find even? '(1 2 . tail))
            (list-index even? '(1 2 . tail))
            (take-while odd? '(1 2 . tail))
            (drop-while odd? '(1 2 . tail))))
(test "partition! classifies each element once" '(((1 3) (2)) 3)
      (let ((calls 0))
        (let ((result
               (call-with-values
                 (lambda ()
                   (partition! (lambda (x)
                                 (set! calls (+ calls 1)) (odd? calls))
                               (list 1 2 3))) list)))
          (list result calls))))
(test "take-while and span retain elements passed to their predicates"
      '((1 2) ((1 2) ()))
      (let ((run (lambda (proc)
                   (let ((xs (list 1 2)))
                     (proc (lambda (x)
                             (if (= x 1) (set-car! xs 9))
                             #t)
                           xs)))))
        (list (run take-while)
              (run (lambda (pred xs)
                     (call-with-values (lambda () (span pred xs)) list))))))
(test "take-while keeps its prefix across continuation re-entry"
      '((1 2 3 4 5) (1 2))
      (let ((resume #f) (step 0) (results '()))
        (let ((result (take-while (lambda (x)
                                    (if (= x 3)
                                        (call/cc (lambda (k) (set! resume k) #t))
                                        #t))
                                  '(1 2 3 4 5))))
          (set! results (cons result results))
          (if (= step 0)
              (begin (set! step 1) (resume #f))
              (reverse results)))))
(test "take-while handles a long matching prefix" 1000000
      (length (take-while (lambda (x) #t) (iota 1000000))))
(test "span classifies each visited element once" '(((a b) (c d)) 3)
      (let ((calls 0))
        (let ((result
               (call-with-values
                 (lambda ()
                   (span (lambda (x) (set! calls (+ calls 1)) (< calls 3))
                         '(a b c d))) list)))
          (list result calls))))
(test "break classifies each visited element once" '(((a b) (c d)) 3)
      (let ((calls 0))
        (let ((result
               (call-with-values
                 (lambda ()
                   (break (lambda (x) (set! calls (+ calls 1)) (>= calls 3))
                          '(a b c d))) list)))
          (list result calls))))
(test "partition! preserves dotted tails in both results"
      '((2 . tail) (1 3 . tail))
      (call-with-values
        (lambda () (partition! even? (cons 1 (cons 2 (cons 3 'tail))))) list))
(test "cut multiple slots" '(1 2 3 4 5)
      ((cut list 1 <> 3 <> 5) 2 4))
(test "cut rest slot" '(1 2 3 4 5)
      ((cut list 1 <> 3 <...>) 2 4 5))
(test "cute multiple slots" '(1 2 3 4 5)
      ((cute list 1 <> 3 <> 5) 2 4))
(test "cut and cute accept more than eight slots"
      '((1 2 3 4 5 6 7 8 9 10 11 12)
        (1 2 3 4 5 6 7 8 9 10 11 12)
        (1 2 3 4 5 6 7 8 9 10 11 12))
      (list ((cut list <> <> <> <> <> <> <> <> <> <> <> <>)
             1 2 3 4 5 6 7 8 9 10 11 12)
            ((cute list <> <> <> <> <> <> <> <> <> <> <> <>)
             1 2 3 4 5 6 7 8 9 10 11 12)
            ((cut list <> <> <> <> <> <> <> <> <> <...>)
             1 2 3 4 5 6 7 8 9 10 11 12)))
(test "cut and cute preserve wide arity and ignore rebound implementation helpers"
      '((9 . 9) (9 . #f) (1 2 3) (1 2 3 4 5 6 7 8 9 x 10) user)
      (let* ((slot 'x)
             (fixed (cut list <> <> <> <> <> <> <> <> <>))
             (open (cute list <> <> <> <> <> <> <> <> <> slot <...>)))
        (fluid-let ((apply (lambda args 'user)) (length (lambda (xs) 0)))
          (list (procedure-arity fixed) (procedure-arity open)
                ((cut list 1 <...>) 2 3)
                (open 1 2 3 4 5 6 7 8 9 10)
                ((cut apply list <>) '(1 2))))))
(test "cut and cute validate extra slots and evaluate expressions at the right time"
      '(1 2 3 #t #t)
      (let* ((n 0)
             (c (cute list <> <> <> <> <> <> <> <> <> (begin (set! n (+ n 1)) n)))
             (d (cut list <> <> <> <> <> <> <> <> <> (begin (set! n (+ n 1)) n)))
             (a (c 1 2 3 4 5 6 7 8 9))
             (b (d 1 2 3 4 5 6 7 8 9))
             (e (d 1 2 3 4 5 6 7 8 9)))
        (list (car (reverse a)) (car (reverse b)) (car (reverse e))
              (guard (err (#t #t)) (c 1 2 3 4 5 6 7 8) #f)
              (guard (err (#t #t)) (c 1 2 3 4 5 6 7 8 9 10) #f))))
(test "cut and cute preserve operator slots, rest arguments, and lexical names"
      '((1 2 3 4 5 6 7 8 extra) (1 2 3 4 5 6 7 8 9 extra 10 11) #t)
      (let ((extra 'extra))
        (list ((cut <> <> <> <> <> <> <> <> <> extra)
               list 1 2 3 4 5 6 7 8)
              ((cute list <> <> <> <> <> <> <> <> <> extra <...>)
               1 2 3 4 5 6 7 8 9 10 11)
              (guard (err (#t #t))
                ((cut list <> <> <> <> <> <> <> <> <> <...>)
                 1 2 3 4 5 6 7 8)
                #f))))
(test "partition" '((2 4 6) (1 3 5))
      (call-with-values
        (lambda () (partition even? '(1 2 3 4 5 6)))
        list))
(test "zip" '((1 a) (2 b) (3 c)) (zip '(1 2 3) '(a b c)))
(test "zip one list" '((1) (2) (3)) (zip '(1 2 3)))
(test "zip multiple lists" '((1 a x) (2 b y))
      (zip '(1 2 3) '(a b) '(x y z)))
(test "circular-list? and length+" '(#t #f 3 #f)
      (let ((c (circular-list 'a 'b 'c)))
        (list (circular-list? c)
              (circular-list? '(a b c))
              (length+ '(a b c))
              (length+ c))))
(test "make-circular-list" '(#t #t)
      (let ((c (make-circular-list 2 'x)))
        (list (circular-list? c)
              (eq? (cddr c) c))))
(test "make-circular-list handles empty, singleton and shared fill" '(#t #t #t #t)
      (let* ((value (list 'value))
             (one (make-circular-list 1 value))
             (two (make-circular-list 2 value)))
        (list (null? (make-circular-list 0))
              (eq? (cdr one) one)
              (and (eq? (car two) value) (eq? (cadr two) value))
              (eq? (cddr two) two))))
(test "flatten" '(1 2 3 4 5) (flatten '(1 (2 (3 4) 5))))
(test "flatten preserves shared sublists and atoms" '(a b a b c)
      (let ((shared (list 'a 'b)))
        (flatten (list shared shared '() 'c))))
(test "flatten handles long and deeply nested lists" '(10000 (leaf) (atom) ())
      (let ((deep (let loop ((n 3000) (x 'leaf))
                    (if (= n 0) x (loop (- n 1) (list x))))))
        (list (length (flatten (iota 10000))) (flatten deep)
              (flatten 'atom) (flatten '()))))
(test "flatten rejects dotted and circular structures"
      '("The object b, passed as an argument to flatten, is not the correct type." "The object #0=(a . #0#), passed as an argument to flatten, is not the correct type." "flatten: circular structure")
      (list (guard (e (else (error-object-message e))) (flatten '(a . b)))
            (guard (e (else (error-object-message e)))
              (flatten (list (circular-list 'a))))
            (guard (e (else (error-object-message e)))
              (let ((x (list #f))) (set-car! x x) (flatten x)))))
(test "last" 5 (last '(1 2 3 4 5)))
(test "last accepts a dotted list" 1 (last (cons 1 2)))
(test "last rejects empty, atomic, and circular inputs" '(#t #t #t)
      (list
       (guard (e (#t #t)) (last '()) #f)
       (guard (e (#t #t)) (last 42) #f)
       (guard (e (#t #t)) (last (circular-list 1 2)) #f)))
(test "iota" '(0 1 2 3 4) (iota 5))
(test "cons* preserves its final tail" '(a (a . b) (a b c d) #t)
      (let ((tail (list 'c 'd)))
        (let ((result (cons* 'a 'b tail)))
          (list (cons* 'a) (cons* 'a 'b) result (eq? (cddr result) tail)))))
(test "cons* handles many arguments" 50000
      (length (apply cons* (append (make-list 50000 'x) (list '())))))
(test "iota validates count and arity" '(#t #t)
      (list
       (guard (e (#t #t)) (iota -1) #f)
       (guard (e (#t #t)) (iota 3 0 1 2) #f)))
(test "list counts require exact integers" '(#t #t)
      (list
       (guard (e (#t #t)) (list-ref '(a) 0.0) #f)
       (guard (e (#t #t)) (make-list 1.0) #f)))
(test "list optional arguments validate arity" '(#t #t #t #t)
      (list
       (guard (e (#t #t)) (member 1 '(1) equal? eq?) #f)
       (guard (e (#t #t)) (assoc 'a '((a . 1)) equal? eq?) #f)
       (guard (e (#t #t)) (delete 1 '(1) equal? eq?) #f)
       (guard (e (#t #t)) (make-list 1 #f #f) #f)))
(test "range" '(2 3 4) (range 2 5))
(test "range supports negative endpoints" '(-2 -1 0 1)
      (range -2 2))
(test "range validates endpoints" '(#t #t)
      (list
       (guard (e (#t #t)) (range 1.5 3) #f)
       (guard (e (#t #t)) (range 1 'three) #f)))

;;; ============================================================================
;;; Continuations (call/cc)
;;; ============================================================================

(section "Continuations")

; Simple early exit
(test "call/cc early exit"
      10
      (+ 1 (call/cc (lambda (k) (+ 2 (k 9))))))

; Continuation captures the computation context
(test "call/cc captures context"
      15
      (+ 5 (call/cc (lambda (k) (k 10)))))

; Continuation ignores code after k is called
(test "call/cc aborts"
      10
      (call/cc (lambda (k)
                 (k 10)
                 (error "should not reach here"))))

; Escape from loop
(test "call/cc escape loop"
      5
      (call/cc
        (lambda (exit)
          (let loop ((n 0))
            (if (= n 5)
                (exit n)
                (loop (+ n 1)))))))

; Exception-like behavior
(define (safe-div a b)
  (call/cc
    (lambda (return)
      (if (= b 0)
          (return 'error)
          (/ a b)))))

(test "call/cc exception div ok" 5 (safe-div 10 2))
(test "call/cc exception div zero" 'error (safe-div 10 0))

; Simple amb-style backtracking (limited)
(define *fail* #f)

(define (choose lst)
  (if (null? lst)
      (*fail* 'fail)
      (call/cc
        (lambda (cc)
          (let ((old-fail *fail*))
            (set! *fail*
                  (lambda (x)
                    (set! *fail* old-fail)
                    (cc (choose (cdr lst)))))
            (car lst))))))

(define (require pred)
  (if (not pred) (*fail* 'fail)))

; Find a pair where a < b and a + b = 7
(define amb-result
  (call/cc
    (lambda (top-exit)
      (set! *fail* (lambda (x) (top-exit 'no-solution)))
      (let ((a (choose '(1 2 3 4 5)))
            (b (choose '(1 2 3 4 5))))
        (require (< a b))
        (require (= (+ a b) 7))
        (list a b)))))

; Verify result satisfies constraints
(test "amb-style choose valid"
      #t
      (and (pair? amb-result)
           (< (car amb-result) (cadr amb-result))
           (= 7 (+ (car amb-result) (cadr amb-result)))))

; Generator-style producer/consumer
(define (make-counter max)
  (let ((return #f)
        (count 0))
    (lambda ()
      (call/cc
        (lambda (k)
          (set! return k)
          (let loop ()
            (if (> count max)
                (return 'done)
                (call/cc
                  (lambda (next)
                    (set! return next)
                    (let ((c count))
                      (set! count (+ count 1))
                      (k c)))))
            (loop)))))))

(define gen (make-counter 3))
(test "generator 0" 0 (gen))
(test "generator 1" 1 (gen))
(test "generator 2" 2 (gen))
(test "generator 3" 3 (gen))
(test "generator done" 'done (gen))

;;; ============================================================================
;;; Continuation Stress Tests (GC + multi-shot continuations)
;;; ============================================================================

(section "Continuation Stress")

; Full amb implementation with heavy multi-shot reuse
(define fail-cont #f)

(define (fail)
  (if fail-cont
      (fail-cont 'fail)
      #f))

(define (amb . choices)
  (call/cc
   (lambda (return-choice)
     (let try ((remaining choices))
       (if (null? remaining)
           (fail)
           (call/cc
            (lambda (save-fail)
              (set! fail-cont (lambda (_) (save-fail 'next)))
              (return-choice (car remaining)))))))))

; Stress test: 100 amb iterations
(define amb-count 0)
(call/cc
 (lambda (escape)
   (set! fail-cont (lambda (_) (escape 'done)))
   (let loop ()
     (let ((x (amb 1 2 3 4 5)))
       (set! amb-count (+ amb-count 1))
       (if (>= amb-count 100)
           (escape 'done)
           (fail))))))

(test "amb stress 100 iterations" 100 amb-count)

; Generator implementation with multi-shot continuations
(define (make-generator proc)
  (let ((resume-point #f)
        (caller-cont #f))
    (lambda ()
      (call/cc
       (lambda (caller)
         (set! caller-cont caller)
         (if resume-point
             (resume-point 'continue)
             (begin
               (proc (lambda (value)
                       (call/cc
                        (lambda (k)
                          (set! resume-point k)
                          (caller-cont value)))))
               (caller-cont #f))))))))

(define (range-gen start end)
  (make-generator
   (lambda (yield)
     (let loop ((i start))
       (if (<= i end)
           (begin
             (yield i)
             (loop (+ i 1))))))))

; Stress test: generator with 50 iterations
(define gen-stress (range-gen 1 50))
(define gen-sum 0)
(let loop ()
  (let ((val (gen-stress)))
    (if val
        (begin
          (set! gen-sum (+ gen-sum val))
          (loop)))))

(test "generator stress sum 1-50" 1275 gen-sum)

;;; ============================================================================
;;; Edge Cases and New Predicates
;;; ============================================================================

(section "Numeric Predicates (R5RS)")

; finite?, infinite?, nan? predicates
(test "finite? integer" #t (finite? 42))
(test "finite? float" #t (finite? 3.14159))
(test "finite? rational" #t (finite? 22/7))
(test "finite? bignum" #t (finite? 99999999999999999999))
(test "finite? infinity" #f (finite? (exp 1000)))
(test "infinite? integer" #f (infinite? 0))
(test "infinite? overflow" #t (infinite? (exp 1000)))
(test "nan? normal" #f (nan? 42))
(test "log -1 is complex" #t (complex? (log -1)))
(test "log exact and inexact unit inputs preserve real-part exactness"
      '(#t #t #t #f #f #f #f)
      (map (lambda (z) (exact? (real-part (log z))))
           (list -1 +i -i -1.0 +1.0i 0.0+1i -1+0.0i)))
(test "acos real inputs above one have an exact zero real part"
      '(#t #t #t #f #f #f)
      (map (lambda (z) (exact? (real-part (acos z))))
           (list 2 2.0 3/2 -2 2+0.0i 2-0.0i)))

(test "sqrt preserves exact roots on the imaginary axis"
      '(1+i 1-i 1/2+1/2i 1/2-1/2i 2-2i #t #t)
      (list (sqrt +2i) (sqrt -2i) (sqrt +1/2i) (sqrt -1/2i)
            (sqrt -0.0-8i)
            (let ((n (expt 2 700)))
              (= (sqrt (make-rectangular 0 (* 2 n n))) (make-rectangular n n)))
            (let ((n (/ 1 (expt 2 700))))
              (= (sqrt (make-rectangular 0 (* -2 n n)))
                 (make-rectangular n (- n))))))
(test "complex operations retain signed zero components"
      '("2.0-0.0i" "0.0-1/2i" "0.0-0.0i" "1.0-0.0i" "0.0+0.0i")
      (map write-to-string
           (list (sqrt 4-0.0i) (sqrt -1/4-0.0i) (log 1-0.0i)
                 (exp 0-0.0i) (expm1 0+0.0i))))
(test "log1p and expm1 preserve exact zero"
      '(#t #t #t #t #t)
      (list (exact? (expm1 0)) (exact? (log1p 0))
            (exact? (real-part (log1p -2)))
            (exact? (real-part (log1p -1+i)))
            (exact? (real-part (log1p -1-i)))))

; complex number predicates
(test "finite? complex" #t (finite? (make-rectangular 3 4)))
(test "infinite? complex" #t (infinite? (make-rectangular (exp 1000) 0)))
(test "nan? complex" #f (nan? (make-rectangular 3 4)))

(section "String Edge Cases")

; Empty strings
(test "empty string length" 0 (string-length ""))
(test "empty string->list" '() (string->list ""))
(test "string->list validates empty multibyte ranges"
      '(() () () "The object 4, passed as an argument to string->list, is not in the correct range.")
      (let ((s "aλ雪"))
        (list (string->list s 0 0)
              (string->list s 2 2)
              (string->list s 3)
              (guard (e (else (error-object-message e)))
                (string->list s 4 4)))))
(test "empty list->string" "" (list->string '()))
(test "empty string append" "hello" (string-append "" "hello" ""))
(test "one-argument string-append takes an immutable snapshot"
      '("" "x𝄞" "λ𝄞" #f #t)
      (let* ((source (string-copy "aλ𝄞b"))
             (view (string-slice source 1 3))
             (snapshot (string-append view)))
        (string-set! view 0 #\x)
        (list (string-append) view snapshot (eq? snapshot view)
              (guard (e (else #t)) (string-set! snapshot 0 #\y) #f))))
(test "string-append uses current byte widths after a cached source changes"
      '(3 "[abc]" 3 "[a𝄞c]" "[azc]")
      (let ((source (string-copy "abc")))
        (let* ((before-length (string-length source))
               (before (string-append "[" source "]")))
          (string-set! source 1 #\𝄞)
          (let* ((after-length (string-length source))
                 (wide (string-append "[" source "]")))
            (string-set! source 1 #\z)
            (list before-length before after-length wide
                  (string-append "[" source "]"))))))
(test "string-append preserves order across many empty arguments"
      '("λ雪" "" #t)
      (let ((empty (make-list 70 "")))
        (list (apply string-append "λ" (append empty (list "雪" "")))
              (apply string-append empty)
              (guard (e (else #t))
                (apply string-append (append empty '(not-a-string))) #f))))
(test "empty substring" "" (substring "hello" 2 2))

; Long strings
(define long-str (make-string 1000 #\x))
(test "long string length" 1000 (string-length long-str))
(test "long string ref" #\x (string-ref long-str 999))

(section "Vector Edge Cases")

; Empty vectors
(test "empty vector length" 0 (vector-length '#()))
(test "empty vector constructors allocate fresh vectors"
      '((0 0 0) #f #f #f)
      (let ((a (make-vector 0 (list 'unused)))
            (b (vector))
            (c (vector-copy (vector 'source) 1 1)))
        (list (map vector-length (list a b c))
              (eq? a b) (eq? b c) (eq? a c))))
(test "empty vector->list" '() (vector->list '#()))
(test "vector->list accepts an empty range at any valid position"
      '(() () () ())
      (list (vector->list '#() 0 0)
            (vector->list '#(a b c) 0 0)
            (vector->list '#(a b c) 1 1)
            (vector->list '#(a b c) 3)))
(test "empty list->vector" '#() (list->vector '()))

; Vector modification
(define v (make-vector 3 0))
(vector-set! v 0 'a)
(vector-set! v 2 'c)
(test "vector-set!" '#(a 0 c) v)

(section "Complex Numbers")

; Complex arithmetic
(test "complex magnitude" 5 (magnitude (make-rectangular 3 4)))
(test "complex magnitude is exact when rational, like MIT" '(#t 5/4 #f 5.0 1.4142135623730951)
      (list (exact? (magnitude 3+4i)) (magnitude 3/4+1i) (exact? (magnitude 1+i))
            (magnitude 3.0+4i) (magnitude 1+i)))
(test "complex real-part" 3 (real-part (make-rectangular 3 4)))
(test "complex imag-part" 4 (imag-part (make-rectangular 3 4)))
(test "real imag-part" 0 (imag-part 5))
(test "real real-part" 5 (real-part 5))

; Complex predicates
(test "complex? true" #t (complex? (make-rectangular 1 2)))
(test "complex? real" #t (complex? 5))  ; all reals are complex
(test "rational? int" #t (rational? 5))
(test "rational? frac" #t (rational? 3/4))

(section "Rational Numbers")

; numerator/denominator
(test "numerator int" 5 (numerator 5))
(test "denominator int" 1 (denominator 5))
(test "numerator frac" 3 (numerator 3/4))
(test "denominator frac" 4 (denominator 3/4))

(section "Bignum Rationals")

; Reading bignum rationals
(define big-rat 99999999999999999999/7)
(test "bignum rational read" 99999999999999999999/7 big-rat)
(test "bignum reduces to int" 33333333333333333333 99999999999999999999/3)
(test "bignum/bignum reduces" 9/8 99999999999999999999/88888888888888888888)
(test "bignum rational numerator" 1 (numerator 1/99999999999999999999))
(test "bignum rational denom" 99999999999999999999 (denominator 1/99999999999999999999))

; Arithmetic with bignum rationals
(test "bignum + rational" 199999999999999999999/2 (+ 99999999999999999999 1/2))
(test "bignum * rational" 99999999999999999999/2 (* 99999999999999999999 1/2))

(section "Exactness")

; exact/inexact conversions
(test "exact? int" #t (exact? 42))
(test "inexact? float" #t (inexact? 3.14))
(test "exact->inexact" 5.0 (exact->inexact 5))
(test "inexact->exact" 5 (inexact->exact 5.0))

;;; ============================================================================
;;; R7RS/MIT Scheme Compatibility Additions
;;; ============================================================================

(section "Compatibility Additions")

; Parameters (only a settable parameter accepts a new value, as in MIT)
(define sample-parameter (make-settable-parameter 10))
(test "parameter initial value" 10 (sample-parameter))
(sample-parameter 12)
(test "parameter set value" 12 (sample-parameter))
(test "parameterize dynamic value"
      '(99 12)
      (list (parameterize ((sample-parameter 99)) (sample-parameter))
            (sample-parameter)))
(test "parameterize converts right to left and retains the first duplicate"
      '(1 (2 1) 0)
      (let ((seen '()))
        (let ((p (make-parameter 0 (lambda (x) (set! seen (cons x seen)) x))))
          (set! seen '())
          (let ((inside (parameterize ((p 1) (p 2)) (p))))
            (list inside (reverse seen) (p))))))
(test "duplicate parameter bindings survive continuation re-entry"
      '(((first 1) 0) ((again 1) 0))
      (let ((p (make-parameter 0)) (resume #f) (seen '()) (step 0))
        (let ((result (parameterize ((p 1) (p 2))
                        (let ((tag (call/cc (lambda (k) (set! resume k) 'first))))
                          (list tag (p))))))
          (set! seen (cons (list result (p)) seen))
          (if (= step 0)
              (begin (set! step 1) (resume 'again))
              (reverse seen)))))
(test "make-parameter rejects excess converters" #t
      (guard (e (#t #t))
        (make-parameter 1 (lambda (x) x) (lambda (x) x))
        #f))

; cond-expand and feature inquiry
(test "features contains srfi-1" #t (if (memq 'srfi-1 (features)) #t #f))
(test "cond-expand selects feature"
      'has-bytevectors
      (cond-expand
        (bytevectors 'has-bytevectors)
        (else 'missing)))
(test "cond-expand supports and/not"
      'ok
      (cond-expand
        ((and vesper (not imaginary-feature)) 'ok)
        (else 'bad)))

; Hash tables
(define ht (make-hash-table))
(test "hash-table? true" #t (hash-table? ht))
(test "hash-table? false" #f (hash-table? '()))
(hash-table-set! ht "answer" 42)
(hash-table-set! ht '(a b) 'list-key)
(test "hash-table-ref string key" 42 (hash-table-ref ht "answer"))
(test "equal? handles distinct pairs sharing both fields"
      '(#t #t #f)
      (let* ((tail (list 'cycle))
             (item (vector 'shared))
             (a (cons item tail))
             (b (cons item tail)))
        (set-cdr! tail tail)
        (let ((direct (equal? a b))
              (nested (equal? (vector a) (vector b))))
          (set-car! b 'different)
          (list direct nested (equal? a b)))))
(test "equal? compares independently constructed bignums by value"
      '(#t #t #f #f)
      (let ((a (expt 2 90))
            (b (string->number "1237940039285380274899124224")))
        (list (equal? a b) (equal? (vector a) (vector b))
              (equal? a (+ b 1)) (equal? a (- b)))))
(test "equal? scalar comparisons preserve type and value distinctions"
      '(#t #f #t #f #t #f #f)
      (list (equal? (integer->char 955) #\λ)
            (equal? #\λ 955)
            (equal? (string->symbol "alpha") 'alpha)
            (equal? 'alpha "alpha")
            (equal? (string->number "1.25") 1.25)
            (equal? 1.0 1)
            (equal? '() (vector))))
(test "equal? compares string views by their current contents"
      '(#t #t #f #f #t)
      (let* ((source (string-copy "aλ雪z"))
             (view (string-slice source 1 3))
             (copy (string-copy view)))
        (let ((direct (equal? view copy))
              (nested (equal? (vector view) (vector copy))))
          (string-set! source 1 #\x)
          (list direct nested (equal? view copy)
                (equal? view 'not-a-string) (equal? "x雪" view)))))
(test "hash-table-ref equal list key" 'list-key (hash-table-ref ht '(a b)))

(test "hash tables recognize equal cycles of different lengths"
      '(#t #t first 1 second #f)
      (let ((table (make-hash-table))
            (one (circular-list 'x))
            (two (circular-list 'x 'x)))
        (hash-table-set! table one 'first)
        (let ((before (hash-table-ref table two (lambda () 'missing))))
          (hash-table-set! table two 'second)
          (let ((size (hash-table-size table))
                (after (hash-table-ref table one)))
            (hash-table-delete! table two)
            (list (equal? one two) (= (hash one) (hash two))
                  before size after (hash-table-exists? table one))))))
(test "hash tables recognize equivalent vector cycles" '(#t #t found)
      (let ((table (make-hash-table))
            (one (make-vector 1))
            (two (make-vector 1))
            (other (make-vector 1)))
        (vector-set! one 0 one)
        (vector-set! two 0 other)
        (vector-set! other 0 two)
        (hash-table-set! table one 'found)
        (list (equal? one two) (= (hash one) (hash two))
              (hash-table-ref table two (lambda () 'missing)))))
(test "hashing shared acyclic graphs has bounded work" #t
      (let loop ((depth 40) (left 'leaf) (right 'leaf))
        (if (= depth 0)
            (= (hash left) (hash right))
            (loop (- depth 1) (vector left left)
                  (vector right right)))))
(test "hash tables find separately computed bignum keys after GC"
      '(#t positive negative)
      (let* ((a (+ (expt 2 1024) 3))
             (b (- (expt 2 1024) -3))
             (eqv-table (make-strong-eqv-hash-table))
             (equal-table (make-equal-hash-table)))
        (hash-table-set! eqv-table a 'positive)
        (hash-table-set! equal-table (list (- a)) 'negative)
        (gc-flip)
        (list (= (hash a) (hash b))
              (hash-table-ref eqv-table b)
              (hash-table-ref equal-table (list (- b))))))

;; scheme_hash had no BT_INEXACT case, so flonums hashed by cell index while
;; hash_key_equal compares them via deep_equal (by CELL_ID, the double's bit
;; pattern). Two equal? flonums therefore landed in different buckets and an
;; inexact key could never be found again - directly, or nested inside a list.
;; Verified against MIT Scheme. Kept in its own table: `ht` has a pinned size
;; assertion further down.
(define inexact-ht (make-hash-table))
(hash-table-set! inexact-ht 1.5 'flonum-key)
(hash-table-set! inexact-ht (list 2.5 'x) 'nested-flonum-key)
(test "hash-table-ref inexact key" 'flonum-key (hash-table-ref inexact-ht 1.5))
(test "hash-table-ref list containing inexact" 'nested-flonum-key
      (hash-table-ref inexact-ht (list 2.5 'x)))
(test "hash-table-ref inexact key computed at runtime" 'flonum-key
      (hash-table-ref inexact-ht (/ 3.0 2.0)))
(test "hash-table-ref distinguishes inexact from exact" 'missing
      (hash-table-ref inexact-ht 2 (lambda () 'missing)))
(test "hash-table-ref missing thunk" 'missing
      (hash-table-ref ht 'none (lambda () 'missing)))
(test "hash-table-ref invokes default thunk" 'thunk
      (hash-table-ref ht 'none (lambda () 'thunk)))
(test "hash-table-ref without callbacks distinguishes false from absence" '(#f #t)
      (let ((table (make-eq-hash-table)))
        (hash-table-set! table 'present #f)
        (list (hash-table-ref table 'present)
              (guard (e (#t #t)) (hash-table-ref table 'missing) #f))))
(test "hash-table-ref does not invoke default on hit" 42
      (hash-table-ref ht "answer" (lambda () 'wrong)))
(test "hash-table-ref requires default thunk" #t
      (guard (e (#t #t))
        (hash-table-ref ht 'none 'not-a-thunk)
        #f))
(test "guard catches malformed application" #t
      (guard (e (#t #t))
        ((quote not-a-procedure) . extra)
        #f))
(test "guard catches set! of unbound variable" #t
      (guard (e (#t #t))
        (set! definitely-unbound-variable 1)
        #f))
(test "hash-table-exists?" #t (hash-table-exists? ht "answer"))
(test "hash-table-size" 2 (hash-table-size ht))
(hash-table-delete! ht "answer")
(test "hash-table-delete!" #f (hash-table-exists? ht "answer"))
(define resize-ht (make-hash-table 1))
(let loop ((i 0))
  (if (< i 100)
      (begin
        (hash-table-set! resize-ht i (* i i))
        (loop (+ i 1)))))
(test "hash-table resizes" 9801 (hash-table-ref resize-ht 99))
(test "hash-table size after resize" 100 (hash-table-size resize-ht))
(test "hash-table constructors reject unrepresentable capacity hints"
      '("make-hash-table: hash table too large"
        "make-strong-eq-hash-table: hash table too large" 0)
      (list (guard (e (else (error-object-message e)))
              (make-hash-table 9223372036854775807))
            (guard (e (else (error-object-message e)))
              (make-strong-eq-hash-table 9223372036854775807))
            (hash-table-size (make-hash-table 17))))
(test "hash-table insertion and updates preserve structural keys across growth"
      '(40 100 39 missing #t)
      (let ((table (make-hash-table 1)))
        (do ((i 0 (+ i 1))) ((= i 40))
          (hash-table-set! table (vector 'key i) i))
        (hash-table-set! table (vector 'key 0) 100)
        (list (hash-table-size table)
              (hash-table-ref table (vector 'key 0))
              (hash-table-ref table (vector 'key 39))
              (hash-table-ref table (vector 'key 40) (lambda () 'missing))
              (let loop ((i 1))
                (or (= i 40)
                    (and (= (hash-table-ref table (vector 'key i)) i)
                         (loop (+ i 1))))))))
(test "hash-table growth updates a key rediscovered during rehash"
      '(12 updated #t)
      (let ((table (make-hash-table 1))
            (key (string-copy "a")))
        (hash-table-set! table key 'old)
        (do ((i 0 (+ i 1))) ((= i 11))
          (hash-table-set! table i i))
        (string-set! key 0 #\b)
        (hash-table-set! table (string-copy "b") 'updated)
        (list (hash-table-size table) (hash-table-ref table "b")
              (if (memq key (hash-table-keys table)) #t #f))))
(define equal-ht (make-equal-hash-table))
(hash-table-set! equal-ht '(x y) 17)
(test "make-equal-hash-table uses equal?" 17 (hash-table-ref equal-ht '(x y)))
(define eq-key (list 'x 'y))
(define eq-ht (make-strong-eq-hash-table))
(hash-table-set! eq-ht eq-key 23)
(test "make-strong-eq-hash-table same object" 23 (hash-table-ref eq-ht eq-key))
(test "make-strong-eq-hash-table not equal list" 'missing
      (hash-table-ref eq-ht '(x y) (lambda () 'missing)))
(test "hash-table-equivalence-function eq?" #f
      ((hash-table-equivalence-function eq-ht)
       eq-key
       (list 'x 'y)))
(define eq-copy (hash-table-copy eq-ht))
(test "hash-table-copy preserves eq?" 'missing
      (hash-table-ref eq-copy (list 'x 'y) (lambda () 'missing)))
(define eqv-ht (make-strong-eqv-hash-table))
(hash-table-set! eqv-ht 1000 'numeric)
(hash-table-set! eqv-ht "key" 'string-object)
(test "make-strong-eqv-hash-table numeric" 'numeric (hash-table-ref eqv-ht 1000))
(test "hash tables retain identity and numeric equivalence for bignum keys"
      '(found missing found found)
      (let ((eq-table (make-strong-eq-hash-table))
            (eqv-table (make-strong-eqv-hash-table))
            (key (expt 2 90))
            (copy (string->number "1237940039285380274899124224")))
        (hash-table-set! eq-table key 'found)
        (hash-table-set! eqv-table key 'found)
        (list (hash-table-ref eq-table key)
              (hash-table-ref eq-table copy (lambda () 'missing))
              (hash-table-ref eqv-table key)
              (hash-table-ref eqv-table copy))))
(test "make-strong-eqv-hash-table not string equal" 'missing
      (hash-table-ref eqv-ht (string-append "k" "ey") (lambda () 'missing)))
(test "eqv? tables distinguish separately allocated NaNs" '(one missing 2)
      (let ((a (string->number "+nan.0")) (b (string->number "+nan.0"))
            (table (make-strong-eqv-hash-table)))
        (hash-table-set! table a 'one)
        (let ((before (hash-table-ref/default table b 'missing)))
          (hash-table-set! table b 'two)
          (list (hash-table-ref table a) before (hash-table-size table)))))
(test "hash-table-equivalence-function eqv?" #t
      ((hash-table-equivalence-function eqv-ht) 1000 1000))
(test "hash-table-equivalence-function equal?" #t
      ((hash-table-equivalence-function equal-ht) '(x y) '(x y)))

;; Weak hash tables. Allocate disposable objects inside helpers so their
;; call frames are gone by the time gc-flip runs.
(define (weak-key-sizes make)
  (let ((h (make 2)) (live (list 1)))
    (hash-table-set! h live (list 10) (list 2) 20 3 (list 30))
    (gc-flip)
    (gc-flip)
    (list (hash-table-size h) (hash-table-ref h live) (hash-table-ref h 3))))
(test "weak and ephemeral keys survive relocation only when live"
      '((2 (10) (30)) (2 (10) (30)) (2 (10) (30)) (2 (10) (30)))
      (map weak-key-sizes
           (list make-key-weak-eq-hash-table make-key-weak-eqv-hash-table
                 make-key-ephemeral-eq-hash-table make-key-ephemeral-eqv-hash-table)))

(define (weak-back-reference make)
  (let ((h (make)))
    (let ((key (list 1)))
      (hash-table-set! h key (vector key)))
    h))
(test "only weak keys can be kept alive by their own datum"
      '(1 0)
      (let ((w (weak-back-reference make-key-weak-eq-hash-table))
            (e (weak-back-reference make-key-ephemeral-eq-hash-table)))
        (gc-flip)
        (list (hash-table-size w) (hash-table-size e))))

(define (weak-datum-sizes make)
  (let* ((h (make)) (live (vector 1)) (empty (hash-table-empty-copy h)))
    (hash-table-set! h 1 live 2 (vector 2) 3 #f)
    (hash-table-set! empty 4 (list 4))
    (let ((copy (hash-table-copy h)))
      (gc-flip)
      (list (hash-table-size h) (hash-table-size copy) (hash-table-size empty)
            (eq? live (hash-table-ref copy 1)) (hash-table-exists? h 2)))))
(test "weak datum tables and copies drop unreachable values"
      '((2 2 0 #t #f) (2 2 0 #t #f))
      (map weak-datum-sizes
           (list make-datum-weak-eq-hash-table make-datum-weak-eqv-hash-table)))

(define (link-ephemeral-tables a b start)
  (let ((middle (list 2)))
    (hash-table-set! a start (vector middle))
    (hash-table-set! b middle (list 3))))
(test "ephemeral values expose further live keys across tables" '(3)
      (let ((a (make-key-ephemeral-eq-hash-table))
            (b (make-key-ephemeral-eqv-hash-table))
            (start (list 1)))
        (link-ephemeral-tables a b start)
        (gc-flip)
        (hash-table-ref b (vector-ref (hash-table-ref a start) 0))))
;; End weak hash tables.

(define equal-hash (hash-table-hash-function equal-ht))
(test "hash-table-hash-function validates its table immediately" #t
      (guard (e (#t #t)) (hash-table-hash-function 42) #f))
(test "hash-table-hash-function equal keys" #t
      (= (equal-hash '(x y)) (equal-hash '(x y))))
(test "hash-table-hash-function bound" #t
      (let ((h (equal-hash '(x y) 17)))
        (and (>= h 0) (< h 17))))
(test "hash equal keys" #t
      (= (hash '(x y)) (hash '(x y))))
(test "hash bound" #t
      (let ((h (hash '(x y) 19)))
        (and (>= h 0) (< h 19))))
(test "hash-by-identity bound" #t
      (let ((h (hash-by-identity (list 'x 'y) 23)))
        (and (>= h 0) (< h 23))))
(test "hash validates bounds" '(#t #t #t #t)
      (list
       (guard (e (#t #t)) (hash 'x 0) #f)
       (guard (e (#t #t)) (hash 'x -1) #f)
       (guard (e (#t #t)) (hash 'x 1.5) #f)
       (guard (e (#t #t)) (hash 'x 10 20) #f)))
(define eqv-copy (hash-table-copy eqv-ht))
(test "hash-table-copy preserves eqv?" 'numeric
      (hash-table-ref eqv-copy 1000))
(test "hash-table-copy eqv rejects equal string object" 'missing
      (hash-table-ref eqv-copy (string-append "k" "ey") (lambda () 'missing)))
(test "hash-table-keys" #t (if (member '(a b) (hash-table-keys ht)) #t #f))
(test "hash-table-values" #t (if (memq 'list-key (hash-table-values ht)) #t #f))
(test "hash-table->alist" #t (if (assoc '(a b) (hash-table->alist ht)) #t #f))
(define alist-ht (alist->hash-table '((first . 1) (second . 2) (first . 9))))
(test "alist->hash-table last duplicate wins" 9
      (hash-table-ref alist-ht 'first))
(test "alist->hash-table preserves values" 2
      (hash-table-ref alist-ht 'second))
(test "alist->hash-table validates optional arguments" #t
      (guard (e (#t #t))
        (alist->hash-table '((a . 1)) 64)
        #f))
(test "alist->hash-table validates entries" #t
      (guard (e (#t #t))
        (alist->hash-table '((a . 1) b))
        #f))
(hash-table-update! ht '(a b) (lambda (x) (list x 'updated)))
(test "hash-table-update!" '(list-key updated) (hash-table-ref ht '(a b)))
(test "hash-table-update! validates arity" #t
      (guard (e (#t #t))
        (hash-table-update! ht 'missing values (lambda () 1) (lambda () 2))
        #f))
(test "hash-table-ref/default" 'fallback
      (hash-table-ref/default ht 'absent 'fallback))
(test "hash-table-ref/default distinguishes false from absence" '(#f #t #t)
      (let ((table (make-eq-hash-table)) (fallback (list 'fallback)))
        (hash-table-set! table 'present #f)
        (list (hash-table-ref/default table 'present fallback)
              (eq? (hash-table-ref/default table 'missing fallback) fallback)
              (guard (e (#t #t)) (hash-table-ref/default 42 'key fallback) #f))))
(hash-table-update!/default ht 'defaulted (lambda (x) (+ x 1)) 41)
(test "hash-table-update!/default" 42
      (hash-table-ref ht 'defaulted))
(define merge-target (make-hash-table))
(hash-table-set! merge-target 'old 1)
(define merge-source (make-hash-table))
(hash-table-set! merge-source 'old 2)
(hash-table-set! merge-source 'new 3)
(test "hash-table-merge! returns target" #t
      (eq? merge-target (hash-table-merge! merge-target merge-source)))
(test "hash-table-merge! overwrites" 2
      (hash-table-ref merge-target 'old))
(test "hash-table-merge! adds entries" 3
      (hash-table-ref merge-target 'new))
(define walk-sum 0)
(hash-table-walk resize-ht (lambda (k v) (set! walk-sum (+ walk-sum 1))))
(test "hash-table-walk" 100 walk-sum)
(test "hash-table-fold" 100
      (hash-table-fold resize-ht (lambda (k v acc) (+ acc 1)) 0))
(test "hash-table-map" #t
      (if (member 9801 (hash-table-map (lambda (k v) v) resize-ht)) #t #f))
(test "hash-table-map validates callback on empty table" #t
      (guard (e (#t #t))
        (hash-table-map #f (make-hash-table))
        #f))
(define resize-ht-copy (hash-table-copy resize-ht))
(test "hash-table-copy size" 100 (hash-table-size resize-ht-copy))
(test "copying an empty pre-sized table preserves its equivalence"
      '(0 1 found missing)
      (let* ((source (make-strong-eq-hash-table 4096))
             (copy (hash-table-copy source))
             (key (vector 'key)))
        (hash-table-set! copy key 'found)
        (list (hash-table-size source) (hash-table-size copy)
              (hash-table-ref copy key)
              (hash-table-ref copy (vector 'key) (lambda () 'missing)))))
(test "hash-table-copy value" 9801 (hash-table-ref resize-ht-copy 99))
(hash-table-clear! resize-ht)
(test "hash-table-clear!" 0 (hash-table-size resize-ht))

; Sorting helpers
(test "list-sort" '(1 2 3 4) (list-sort < '(4 2 3 1)))
(test "sorting validates procedures on empty sequences" '(#t #t #t)
      (list (guard (e (#t #t)) (list-sort #f '()) #f)
            (guard (e (#t #t)) (list-sort < '() #f) #f)
            (guard (e (#t #t)) (sort! (list) #f) #f)))
(test "list-sort key" '((1 a) (2 b) (3 c))
      (list-sort < '((2 b) (1 a) (3 c)) car))
(test "merge-sort alias" '(1 2 3) (merge-sort '(3 1 2) <))
(test "quick-sort alias" '(1 2 3) (quick-sort '(3 1 2) <))
(test "stable-sort list" '((1 a) (1 c) (2 b))
      (stable-sort '((1 a) (2 b) (1 c))
                   (lambda (a b) (< (car a) (car b)))))
(test "stable-sort key" '((1 a) (1 c) (2 b))
      (stable-sort '((1 a) (2 b) (1 c)) < car))
(test "sort vector" '#(1 2 3) (sort '#(3 1 2) <))
(test "vector-sort key" '#((1 a) (2 b))
      (vector-sort < '#((2 b) (1 a)) car))
(define vector-sort-target '#(3 1 2))
(vector-sort! < vector-sort-target)
(test "vector-sort!" '#(1 2 3) vector-sort-target)
(test "vector sorts validate arguments even on empty vectors" '(#t #t #t #t)
      (list (guard (e (#t #t)) (vector-sort #f '#()) #f)
            (guard (e (#t #t)) (stable-sort '#() < #f) #f)
            (guard (e (#t #t)) (vector-sort! < '#() car car) #f)
            (guard (e (#t #t)) (vector-sort < '()) #f)))
(test "vector sorts return fresh copies or the original target" '(#f #f #t #t)
      (let ((empty (vector)) (one (vector 1)))
        (list (eq? empty (sort empty <))
              (eq? one (vector-sort (lambda (a b) #f) one))
              (eq? empty (vector-sort! > empty))
              (eq? one (sort! one <)))))
(test "stable vector sort and keyed vector-sort! preserve ties"
      '(#((0 x) (0 y) (1 a) (1 b) (1 c)) #t #t)
      (let* ((v (vector '(1 a) '(0 x) '(1 b) '(0 y) '(1 c)))
             (r (stable-sort v (lambda (a b) (< (car a) (car b)))))
             (unchanged (equal? v '#((1 a) (0 x) (1 b) (0 y) (1 c)))))
        (list r unchanged (and (eq? v (vector-sort! < v car)) (equal? r v)))))
(test "vector-sort snapshots input before callbacks" '#(1 2 3 4)
      (let ((v (vector 4 2 3 1)))
        (vector-sort (lambda (a b) (vector-set! v 3 99) (< a b)) v)))
(test "vector-sort! does not publish partial merges on failure" '#(4 2 3 1)
      (let ((v (vector 4 2 3 1)))
        (guard (e (#t v))
          (vector-sort! (lambda (a b) (if (= a 1) (error "stop") (< a b))) v))))
; Resume the first comparison after both halves and the final merge have
; finished. The resumed sort must not read or overwrite an earlier result.
(test "vector-sort comparator re-entry preserves independent results"
      '(#(99 2 3 4) #(1 3 4 2) #(1 2 3 4))
      (let ((saved #f) (first #f) (second #f))
        (let ((result
               (vector-sort
                (lambda (a b)
                  (if saved (< a b) (call/cc (lambda (k) (set! saved k) #t))))
                (vector 4 2 3 1))))
          (cond ((not first)
                 (set! first result) (vector-set! first 0 99) (saved #f))
                ((not second) (set! second result) (saved #t))
                (else (list first second result))))))
(test "vector-sort! comparator re-entry reuses the target and original input"
      '(#t #(1 2 3 4) #(1 3 4 2))
      (let ((saved #f) (first #f) (v (vector 4 2 3 1)))
        (let ((result
               (vector-sort!
                (lambda (a b)
                  (if saved (< a b) (call/cc (lambda (k) (set! saved k) #t))))
                v)))
          (if first
              (list (eq? result v) first v)
              (begin (set! first (vector-copy result)) (vector-fill! v 0) (saved #f))))))
(test "vector fixnum sort matches list order across signed byte boundaries"
      '(#t #t #t)
      (let* ((xs (append '(1073741823 -1073741824 0 -1 0)
                         (map (lambda (i) (- (* i 4000001) 700000000)) (iota 400))))
             (v (list->vector xs))
             (up (sort v <)))
        (list (equal? up (list->vector (list-sort < xs)))
              (equal? v (list->vector xs))
              (equal? (vector-sort! > v) (list->vector (list-sort > xs))))))
(test "vector numeric fallback handles mixed and large numbers"
      '#(-3 1.5 2 1099511627776) (vector-sort < (vector 2 (expt 2 40) 1.5 -3)))
(test "native vector string sorts preserve identity across ties"
      '(#("a" "x" "x" "z") #("z" "x" "x" "a") #t #t #t #t)
      (let* ((a (string-copy "x")) (b (string-copy "x"))
             (v (vector a "z" "a" b))
             (up (vector-sort string<? v))
             (down (vector-sort! string>? v)))
        (list up down (eq? a (vector-ref up 1)) (eq? b (vector-ref up 2))
              (eq? a (vector-ref down 1)) (eq? b (vector-ref down 2)))))
(test "vector string sort handles shared prefixes and UTF-8"
      '#("" "a" "abcd" "abcda" "abcdz" "λ" "𝄞")
      (vector-sort string<? '#("abcdz" "𝄞" "λ" "a" "abcda" "" "abcd")))
(test "keyed vector sort preserves comparison and key call order" #t
      (let ((trace (lambda (seq)
                     (let ((calls '()))
                       (sort seq
                             (lambda (x y)
                               (set! calls (cons (cons x y) calls)) (< x y))
                             (lambda (x) (set! calls (cons x calls)) (modulo x 3)))
                       calls))))
        (equal? (trace '#(6 2 4 5 1 7 3)) (trace '(6 2 4 5 1 7 3)))))
(define merge-sort-vector-target '#(3 1 2))
(merge-sort! merge-sort-vector-target <)
(test "merge-sort! alias" '#(1 2 3) merge-sort-vector-target)

(test "append-reverse copies its input and shares a dotted tail"
      '((3 2 1 4 . end) (1 2 3) #t #t)
      (let* ((xs (list 1 2 3)) (tail (cons 4 'end))
             (result (append-reverse xs tail)))
        (list result xs (eq? (cdddr result) tail)
              (eq? (append-reverse '() tail) tail))))

;; merge was rewritten from (cons x (loop ...)) to an accumulate-and-unwind
;; loop so it runs in constant stack depth (see stress_tests.scm for the
;; 100000-deep case). Stability depends on taking from the right list only
;; when it is strictly less, so pin that precisely: with equal keys the
;; original relative order must survive, across more than two runs.
(test "merge preserves order of equal elements" '(x y a b c)
      (map cdr (merge (lambda (p q) (< (car p) (car q)))
                      '((0 . x) (1 . a) (1 . b))
                      '((0 . y) (1 . c)))))
(test "sort is stable across interleaved equal keys" '(x y a b c)
      (map cdr (sort '((1 . a) (0 . x) (1 . b) (0 . y) (1 . c)) < car)))
(test "sort handles duplicates" '(1 1 2 3 3) (sort '(3 1 3 1 2) <))
(test "sort of empty and singleton" '(() (1))
      (list (sort '() <) (sort '(1) <)))
(test "merge with an empty side" '((1 2 3) (1 2 3))
      (list (merge < '() '(1 2 3)) (merge < '(1 2 3) '())))
(test "sort leaves its input list unmodified" '(3 1 2)
      (let ((original (list 3 1 2)))
        (sort original <)
        original))
(test "merge" '(1 2 3 4 5 6) (merge < '(1 3 5) '(2 4 6)))

; I/O helpers and port predicates
(define out-str-port (open-output-string))
(write-string "abc" out-str-port)
(test "write-string" "abc" (get-output-string out-str-port))
(define out-str-port2 (open-output-string))
(write-string "abcdef" out-str-port2 2 5)
(test "write-string range" "cde" (get-output-string out-str-port2))
(define in-str-port (open-input-string "abcdef"))
(test "read-string" "abc" (read-string 3 in-str-port))
(define unicode-in-str-port (open-input-string "λx"))
(test "peek-char unicode" #\λ (peek-char unicode-in-str-port))
(test "read-char unicode" #\λ (read-char unicode-in-str-port))
(test "read-string unicode character count" "x"
      (read-string 1 unicode-in-str-port))
(test "string-port character reads keep byte and character positions in sync"
      '(#\a #\a #\λ #\λ #\z #t)
      (let* ((source (string-copy "x aλby"))
             (port (open-input-string source 2 5)))
        (list (peek-char port)
              (read-char port)
              (peek-char port)
              (read-char port)
              (begin (string-set! source 4 #\z) (read-char port))
              (eof-object? (peek-char port)))))
(test "read-string advances source-backed port once" #\c
      (let* ((source (string-copy "abcd"))
             (port (open-input-string source 1 3)))
        (read-string 1 port)
        (string-set! source 1 #\B)
        (read-char port)))
(test "read-string copies a Unicode slice and keeps the source position"
      '("" "λ雪" #\x "x" #t "")
      (let* ((source (string-copy "aλ𝄞bz"))
             (port (open-input-string source 1 4))
             (empty (read-string 0 port))
             (first (read-string 2 port)))
        (string-set! source 2 #\A)
        (string-set! source 3 #\x)
        (string-set! first 1 #\雪)
        (list empty first (peek-char port) (read-string 20 port)
              (eof-object? (read-string 1 port)) (read-string 0 port))))
(test "file character reads and peeks preserve ASCII and NUL"
      '(0 0 65 65 955 #t)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (p)
            (write-char (integer->char 0) p)
            (write-string "Aλ" p)))
        (let ((result
               (call-with-input-file path
                 (lambda (p)
                   (list (char->integer (peek-char p))
                         (char->integer (read-char p))
                         (char->integer (peek-char p))
                         (char->integer (read-char p))
                         (char->integer (read-char p))
                         (eof-object? (read-char p)))))))
          (delete-file path)
          result)))
(test "file read-string preserves scalars across buffer growth"
      '(257 #\𝄞 #\雪 #\!)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (port)
            (write-string (make-string 126 #\a) port)
            (write-char #\𝄞 port)
            (write-string (make-string 130 #\雪) port)
            (write-char #\! port)))
        (let ((result
               (call-with-input-file path
                 (lambda (port)
                   (let ((s (read-string 257 port)))
                     (list (string-length s) (string-ref s 126)
                           (string-ref s 256) (read-char port)))))))
          (delete-file path)
          result)))
(test "read-string crosses a long ASCII run at an exact character boundary"
      '(65536 #\𝄞 "𝄞a" #t)
      (let* ((s (string-append (make-string 65536 #\a) "𝄞a"))
             (p (open-input-string s))
             (prefix (read-string 65536 p)))
        (list (string-length prefix) (peek-char p) (read-string 2 p)
              (eof-object? (read-string 1 p)))))
(test "repeated width changes preserve port position and string boundaries"
      '(#\a #\λ "λ雪𝄞" #\a #t #t)
      (let* ((s (make-string 1024 #\a))
             (p (open-input-string s 509 514))
             (first (read-char p)))
        (do ((i 0 (+ i 1))) ((= i 513))
          (string-set! s i #\λ))
        (let ((next (peek-char p)))
          (string-set! s 511 #\雪)
          (string-set! s 512 #\𝄞)
          (let ((middle (read-string 3 p)))
            (do ((i 512 (- i 1))) ((< i 0))
              (string-set! s i #\a))
            (list first next middle (read-char p) (eof-object? (read-char p))
                  (string=? (string-upcase s) (make-string 1024 #\A)))))))
(test "read-string refreshes ASCII slice status after width changes"
      '("ab" "𝄞" "de" #t)
      (let* ((source (string-copy "λabcde雪"))
             (port (open-input-string source 1 6))
             (first (read-string 2 port)))
        (string-set! source 3 #\𝄞)
        (let ((middle (read-string 1 port)))
          (string-set! source 3 #\c)
          (list first middle (read-string 20 port)
                (eof-object? (read-string 1 port))))))
(test "read-line returns immutable string" #t
      (let ((s (read-line (open-input-string "a\n"))))
        (guard (e (#t #t))
          (string-set! s 0 #\x)
          #f)))
(test "read-line handles file buffer boundaries and errors"
      '("" 127 (128 #\é) 257 "read-line: null character in string"
        "after" #t #t)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (p)
            (newline p)
            (write-string (make-string 127 #\a) p)
            (newline p)
            (write-string (make-string 127 #\b) p)
            (write-string "é\n" p)
            (write-string (make-string 257 #\c) p)
            (write-string "\nbefore" p)
            (write-char (integer->char 0) p)
            (write-string "after" p)))
        (let ((result
               (call-with-input-file path
                 (lambda (p)
                   (let* ((empty (read-line p))
                          (small (read-line p))
                          (grown (read-line p))
                          (large (read-line p))
                          (failure (guard (e (else (error-object-message e)))
                                     (read-line p))))
                     (list empty (string-length small)
                           (list (string-length grown) (string-ref grown 127))
                           (string-length large) failure (read-line p)
                           (eof-object? (read-line p))
                           (eof-object? (read-line p))))))))
          (delete-file path)
          result)))
(test "read-string grows its file buffer without splitting UTF-8 characters"
      '("z" 128 #\𝄞 260 "end" #t "")
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (p)
            (write-string "z" p)
            (write-string (make-string 127 #\a) p)
            (write-string "𝄞" p)
            (write-string (make-string 260 #\b) p)
            (write-string "end" p)))
        (let ((result (call-with-input-file path
                        (lambda (p)
                          (let* ((short (read-string 1 p))
                                 (mixed (read-string 128 p))
                                 (long (read-string 260 p)))
                            (list short (string-length mixed) (string-ref mixed 127)
                                  (string-length long) (read-string 10 p)
                                  (eof-object? (read-string 1 p))
                                  (read-string 0 p)))))))
          (delete-file path)
          result)))
(test "read-line keeps Unicode slice position after source mutation"
      '("λ𝄞\r" "" "雪x" #t)
      (let* ((source (string-copy "pλ𝄞\r\n\n雪yz"))
             (port (open-input-string source 1 8))
             (first (read-line port)))
        (string-set! source 2 #\a)
        (string-set! source 7 #\x)
        (list first (read-line port) (read-line port)
              (eof-object? (read-line port)))))
(test "read-line tracks ASCII slices across mixed-width source edits"
      '("a\r" "𝄞" "c" #t)
      (let* ((s (string-copy "λa\r\nb\nc雪"))
             (p (open-input-string s 1 7))
             (first (read-line p)))
        (string-set! s 1 #\雪)
        (string-set! s 4 #\𝄞)
        (let ((second (read-line p)))
          (string-set! s 1 #\a)
          (string-set! s 4 #\b)
          (list first second (read-line p) (eof-object? (read-line p))))))
(test "read preserves a string slice's delimiter after source re-encoding"
      '(123 #\) λbc #t)
      (let* ((s (string-copy "雪123)abc雪"))
             (p (open-input-string s 1 8))
             (first (read p)))
        (string-set! s 1 #\𝄞)
        (string-set! s 5 #\λ)
        (let ((delimiter (read-char p))
              (second (read p)))
          (list first delimiter second (eof-object? (read p))))))
(define unicode-out-str-port (open-output-string))
(write-char #\λ unicode-out-str-port)
(test "write-char unicode" "λ" (get-output-string unicode-out-str-port))
(define unicode-range-out-str-port (open-output-string))
(write-string "λx" unicode-range-out-str-port 1 2)
(test "write-string unicode range" "x"
      (get-output-string unicode-range-out-str-port))
(test "write-string handles full and end-aligned Unicode ranges"
      '("aλ雪𝄞" "aλ雪𝄞" "λ雪𝄞" "" "λ雪")
      (let ((s "aλ雪𝄞"))
        (list (call-with-output-string
                (lambda (port)
                  (parameterize ((current-output-port port))
                    (write-string s))))
              (call-with-output-string (lambda (port) (write-string s port)))
              (call-with-output-string (lambda (port) (write-string s port 1)))
              (call-with-output-string (lambda (port) (write-string s port 4 4)))
              (call-with-output-string (lambda (port) (write-string s port 1 3))))))
(test "write-string skips empty ranges and still validates the port"
      '("aλ" #t)
      (let ((port (open-output-string)))
        (write-string "aλ雪" port 2 2)
        (write-string "aλ雪" port 0 2)
        (let ((text (get-output-string port)))
          (close-output-port port)
          (list text (guard (e (else #t))
                       (write-string "aλ雪" port 2 2) #f)))))
(test "text output wrappers honor the current output port"
      "λ(a)#(b)(c)!\n"
      (call-with-output-string
        (lambda (port)
          (parameterize ((current-output-port port))
            (display "λ")
            (write '(a))
            (write-shared '#(b))
            (write-simple '(c))
            (write-char #\!)
            (newline)))))
(test "input-port-open?" #t (input-port-open? in-str-port))
(close-input-port in-str-port)
(test "input-port-open? closed" #f (input-port-open? in-str-port))
(define crlf-port (open-input-string "alpha\r\nbeta\rgamma\n"))
(test "read-line preserves carriage return before lf"
      "alpha\r" (read-line crlf-port))
(test "read-line treats carriage return as ordinary text"
      "beta\rgamma" (read-line crlf-port))
(test "read-line lf after carriage return text" (eof-object)
      (read-line crlf-port))
(define peek-u8-port (open-input-string "AZ"))
(test "binary I/O rejects textual ports" '(#t #t #t #t)
      (list (guard (e (#t #t)) (write-u8 65 (open-output-string)) #f)
            (guard (e (#t #t)) (read-u8 peek-u8-port) #f)
            (guard (e (#t #t)) (peek-u8 peek-u8-port) #f)
            (guard (e (#t #t)) (u8-ready? peek-u8-port) #f)))
(close-input-port peek-u8-port)
(test "current-error-port output" #t (output-port? (current-error-port)))
(test "string port textual" #t (textual-port? (open-input-string "abc")))
(define compat-bvin (open-input-bytevector #u8(1 2 3)))
(test "bytevector input port?" #t (input-port? compat-bvin))
(test "bytevector input binary" #t (binary-port? compat-bvin))
(test "bytevector input not textual" #f (textual-port? compat-bvin))
(test "bytevector input open" #t (input-port-open? compat-bvin))
(test "bytevector input read-u8" 1 (read-u8 compat-bvin))
(close-input-port compat-bvin)
(test "bytevector input closed" #f (input-port-open? compat-bvin))
(test "open-input-bytevector range" '(20 30)
      (let ((p (open-input-bytevector #u8(10 20 30 40) 1 3)))
        (list (read-u8 p) (read-u8 p))))
(test "open-input-bytevector observes source mutation" #u8(9 2)
      (let ((source (bytevector 1 2 3)))
        (let ((p (open-input-bytevector source 0 2)))
          (bytevector-u8-set! source 0 9)
          (read-bytevector 2 p))))
(test "open-input-bytevector validates range" '(#t #t #t)
      (list
       (guard (e (#t #t)) (open-input-bytevector #u8(1) -1) #f)
       (guard (e (#t #t)) (open-input-bytevector #u8(1) 1 0) #f)
       (guard (e (#t #t)) (open-input-bytevector #u8(1) 0 2) #f)))
(test "closing already closed ports is idempotent" '(#t #t #t #t)
      (list
       (let ((p (open-input-string "x")))
         (close-input-port p)
         (guard (e (#t #f)) (close-input-port p) #t))
       (let ((p (open-output-string)))
         (close-output-port p)
         (guard (e (#t #f)) (close-output-port p) #t))
       (let ((p (open-input-bytevector #u8(1))))
         (close-input-port p)
         (guard (e (#t #f)) (close-input-port p) #t))
       (let ((p (open-output-bytevector)))
         (close-output-port p)
         (guard (e (#t #f)) (close-output-port p) #t))))
(test "malformed bytevector port vectors are rejected" '(#f #f)
      (list (bytevector-input-port? (vector 'bvin))
            (bytevector-output-port? (vector 'bvout))))
; Bytevector ports are records, not vectors: no vector operation can reach
; their state, and port? and vector? are disjoint.
(test "bytevector ports are not vectors"
      '(#f #f error error #t #t #t #t #t #t #f #f)
      (let ((in (open-input-bytevector (bytevector 1)))
            (out (open-output-bytevector)))
        (list (vector? in)
              (vector? out)
              (guard (e (#t 'error)) (vector-set! in 2 99))
              (guard (e (#t 'error)) (vector-ref out 1))
              (port? in)
              (port? out)
              (input-port? in)
              (output-port? out)
              (binary-port? in)
              (binary-port? out)
              (textual-port? in)
              (textual-port? out))))
(test "bytevector ports still work after a vector-set! attempt" '(1 eof #u8(65))
      (let ((in (open-input-bytevector (bytevector 1)))
            (out (open-output-bytevector)))
        (guard (e (#t #f)) (vector-set! in 2 99))
        (guard (e (#t #f)) (vector-set! out 1 7))
        (write-u8 65 out)
        (let* ((first (read-u8 in))
               (second (read-u8 in)))
          (list first
                (if (eof-object? second) 'eof second)
                (get-output-bytevector out)))))
(test "bytevector ports print like MIT's" '(#t #t)
      (list (string-prefix? "#[binary-input-port "
                            (write-to-string (open-input-bytevector (bytevector))))
            (string-prefix? "#[binary-output-port "
                            (write-to-string (open-output-bytevector)))))
(test "open-input-bytevector validates its argument" #t
      (guard (e (#t #t))
        (open-input-bytevector "not a bytevector")
        #f))
(test "read-bytevector validates count on bytevector ports" #t
      (let ((p (open-input-bytevector (bytevector 1))))
        (guard (e (#t #t))
          (read-bytevector -1 p)
          #f)))
(test "read-bytevector zero at bytevector EOF returns empty" #u8()
      (let ((p (open-input-bytevector (bytevector 1))))
        (read-bytevector 1 p)
        (read-bytevector 0 p)))
(test "zero-byte reads preserve the position of an in-memory bytevector port"
      '(#u8() 0 10 #u8(20) #t #u8(0))
      (let ((port (open-input-bytevector #u8(10 20)))
            (target (bytevector 0)))
        (list (read-bytevector 0 port)
              (read-bytevector! target port 1 1)
              (read-u8 port)
              (read-bytevector (expt 2 40) port)
              (eof-object? (read-bytevector 1 port))
              target)))
; MIT checks the count as an index fixnum, so a bignum is the wrong type.
(test "read-bytevector rejects a bignum count as the wrong type"
      "The object 1267650600228229401496703205376, passed as an argument to read-bytevector, is not the correct type."
      (guard (e (#t (condition/report-string e)))
        (read-bytevector (expt 2 100) (open-input-bytevector #u8(10 20)))))
(test "read-bytevector! bytevector input port" '(2 #u8(0 10 20 0))
      (let ((p (open-input-bytevector (bytevector 10 20 30)))
            (target (bytevector 0 0 0 0)))
        (list (read-bytevector! target p 1 3) target)))
(test "read-bytevector! handles overlap with the input port's source"
      '(3 #u8(1 1 2 3) 3)
      (let* ((source (bytevector 1 2 3 4))
             (port (open-input-bytevector source))
             (count (read-bytevector! source port 1 4)))
        (list count source (read-u8 port))))
(test "read-bytevector! honors empty target range and EOF"
      '(0 10 #t)
      (let ((p (open-input-bytevector (bytevector 10 20))))
        (list (read-bytevector! (make-bytevector 3) p 1 1)
              (read-u8 p)
              (eof-object?
               (read-bytevector! (make-bytevector 3)
                                 (open-input-bytevector (bytevector)))))))
(test "bytevector input port wrappers validate arity" '(#t #t)
      (let ((p (open-input-bytevector (bytevector 7))))
        (list (guard (e (#t #t)) (peek-u8 p p) #f)
              (guard (e (#t #t)) (u8-ready? p p) #f))))
(define compat-bvout (open-output-bytevector))
(test "bytevector output port?" #t (output-port? compat-bvout))
(test "equal? compares bytevector contents directly and within vectors"
      '(#t #t #t #f #f #f)
      (let ((a (bytevector 0 255)) (b (bytevector 0 255)))
        (let ((direct (equal? a b))
              (nested (equal? (vector a) (vector b))))
          (bytevector-u8-set! b 1 254)
          (list (equal? (bytevector) (bytevector)) direct nested
                (equal? a b) (equal? a #u8(0)) (equal? a '#(0 255))))))
(test "empty bytevector copies preserve bounds checks"
      '(#u8() #u8() #u8(1 2) #t #t)
      (let ((dst (bytevector 1 2)))
        (bytevector-copy! dst 2 #u8() 0 0)
        (bytevector-copy! (bytevector) 0 dst 2 2)
        (list (bytevector-copy #u8())
              (bytevector-copy dst 2 2)
              dst
              (guard (e (else #t)) (bytevector-copy! dst 3 #u8()) #f)
              (guard (e (else #t)) (bytevector-copy dst 3 3) #f))))
(test "bytevector concatenation and snapshots skip empty chunks"
      '(#u8() #u8(1 2) #u8() #u8(3 4))
      (let ((p (open-output-bytevector)))
        (write-bytevector #u8() p)
        (let ((empty (get-output-bytevector p)))
          (write-bytevector #u8(3) p)
          (write-bytevector #u8() p)
          (write-bytevector #u8(4) p)
          (list (bytevector-append #u8() #u8())
                (bytevector-append #u8() #u8(1) #u8() #u8(2) #u8())
                empty (get-output-bytevector p)))))
(test "bytevector output binary" #t (binary-port? compat-bvout))
(test "bytevector output not textual" #f (textual-port? compat-bvout))
(test "bytevector output open" #t (output-port-open? compat-bvout))
(write-bytevector #u8(65 66 67) compat-bvout 1 3)
(test "bytevector output result" #u8(66 67) (get-output-bytevector compat-bvout))
(test "get-output-bytevector works after close" #u8(66 67)
      (begin
        (close-output-port compat-bvout)
        (get-output-bytevector compat-bvout)))
(test "bytevector output snapshots preserve chunk order and independence"
      '(#u8() #u8(99 2 3) #u8(1 2 3 4 0))
      (let ((p (open-output-bytevector))
            (source (bytevector 0 2 3 0)))
        (let ((empty (get-output-bytevector p)))
          (write-u8 1 p)
          (write-bytevector source p 1 3)
          (write-bytevector #u8() p)
          (let ((first (get-output-bytevector p)))
            (bytevector-u8-set! first 0 99)
            (bytevector-u8-set! source 1 100)
            (write-bytevector #u8(4 0) p)
            (close-output-port p)
            (list empty first (get-output-bytevector p))))))
(test "newline adds one chunk to a bytevector port"
      '(#t #u8(1 10) "write-u8: port is closed")
      (let* ((port (open-output-bytevector))
             (previous (begin (write-u8 1 port) (%bvout-chunks port)))
             (chunks (begin (newline port) (%bvout-chunks port))))
        (close-output-port port)
        (list (eq? (cdr chunks) previous) (get-output-bytevector port)
              (guard (e (else (error-object-message e))) (newline port)))))
(test "write-char to a bytevector port preserves bytes and return values"
      '(#!unspecific #!unspecific #u8(65 206 187 33)
        (#u8(33) #u8(187) #u8(206) #u8(65)) #t)
      (let ((port (open-output-bytevector)))
        (let* ((ascii (write-char #\A port))
               (unicode (write-char #\λ port))
               (chunks (begin (write-u8 33 port) (%bvout-chunks port))))
          (list ascii unicode (get-output-bytevector port) chunks
                (guard (e (else #t))
                  (write-char (integer->char 0) port) #f)))))
(test "display to a bytevector port keeps UTF-8 bytes and chunk boundaries"
      '(#u8(195 169 65 10) (#u8(10) #u8(65) #u8(169) #u8(195))
        "write-u8: port is closed" "write-u8: port is closed")
      (let ((p (open-output-bytevector)))
        (display "é" p)
        (display (string-slice "λ" 1 1) p)
        (display #\A p)
        (let ((chunks (begin (write-u8 10 p) (%bvout-chunks p))))
          (close-output-port p)
          (list (get-output-bytevector p) chunks
                (guard (e (else (error-object-message e)))
                  (display "" p))
                (guard (e (else (error-object-message e)))
                  (display "x" p))))))
(test "bytevector snapshot validates a mutated chunk list"
      '("reverse: improper list" "reverse: circular list"
        "bytevector-append: not a bytevector" #u8(42))
      (let* ((p (open-output-bytevector))
             (chunks (begin (write-u8 42 p) (%bvout-chunks p)))
             (chunk (car chunks))
             (snapshot (lambda ()
                         (guard (e (else (error-object-message e)))
                           (get-output-bytevector p)))))
        (set-cdr! chunks 'dotted)
        (let ((improper (snapshot)))
          (set-cdr! chunks chunks)
          (let ((circular (snapshot)))
            (set-cdr! chunks '())
            (set-car! chunks 'invalid)
            (let ((invalid (snapshot)))
              (set-car! chunks chunk)
              (list improper circular invalid (snapshot)))))))
(test "call-with-output-bytevector" #u8(65 255)
      (call-with-output-bytevector
        (lambda (p) (write-bytevector #u8(65 255) p))))
(test "bytevector port can be current output" #u8(65 10 51 53)
      (let ((old (current-output-port))
            (p (open-output-bytevector)))
        (set-current-output-port! p)
        (if (not (bytevector-output-port? (current-output-port)))
            (error "current bytevector output lost"))
        (display "A")
        (newline)
        (write 35)
        (set-current-output-port! old)
        (get-output-bytevector p)))
(test "bytevector port can be current input" '(7 8)
      (let ((old (current-input-port))
            (p (open-input-bytevector #u8(7 8))))
        (set-current-input-port! p)
        (let ((result (list (read-u8) (read-u8))))
          (set-current-input-port! old)
          result)))
(test "flush-output-port supports bytevector output ports" '(#t #t)
      (list
       (let ((p (open-output-bytevector)))
         (guard (e (#t #f)) (flush-output-port p) #t))
       (let ((p (open-output-bytevector)))
         (close-output-port p)
         (guard (e (#t #t)) (flush-output-port p) #f))))
(test "bytevector I/O validates arity"
      '(#t #t)
      (list
       (guard (e (#t #t))
         (write-bytevector #u8(1) compat-bvout 0 1 99)
         #f)
       (guard (e (#t #t))
         (read-bytevector 1 compat-bvin compat-bvin)
         #f)))
(close-output-port compat-bvout)
(test "bytevector output closed" #f (output-port-open? compat-bvout))
(test "string-split rejects excess arguments" #t
      (guard (e (#t #t))
        (string-split "a" #\space #\tab)
        #f))
(test "string-split validates an explicit delimiter on empty input" '(#t #t)
      (list (guard (e (#t #t)) (string-split "" 42) #f)
            (guard (e (#t #t)) (string-split "" #f) #f)))
(test "string-join rejects excess arguments" #t
      (guard (e (#t #t))
        (string-join '("a") " " "[" "]" "extra")
        #f))
(test "string-join validates finite string lists" '(#t #t)
      (let ((cycle (list "a" "b")))
        (set-cdr! (cdr cycle) cycle)
        (list
         (guard (e (#t #t))
           (string-join cycle)
           #f)
         (guard (e (#t #t))
           (string-join '("a" 2))
           #f))))

; File/OS helpers. Each run owns its files so VM and interpreter suites
; can execute concurrently without overwriting or deleting each other's data.
(define compat-file (temporary-file-path))
(define compat-out (open-binary-output-file compat-file))
(test "binary output port predicate" #t (binary-port? compat-out))
(test "binary output not textual" #f (textual-port? compat-out))
(write-bytevector (bytevector 65 66 67) compat-out)
(close-output-port compat-out)
(test "file-exists? compat file" #t (file-exists? compat-file))
(test "file-regular? compat file" #t (file-regular? compat-file))
(test "file-directory? compat file" #f (file-directory? compat-file))
(define compat-in (open-binary-input-file compat-file))
(test "binary input port predicate" #t (binary-port? compat-in))
(test "read-bytevector file" #u8(65 66 67) (read-bytevector 3 compat-in))
(close-input-port compat-in)
(define compat-in-slice (open-binary-input-file compat-file))
(define compat-target (bytevector 0 0 0 0 0))
(test "read-bytevector! range" 2 (read-bytevector! compat-target compat-in-slice 1 3))
(test "read-bytevector! range target" #u8(0 65 66 0 0) compat-target)
(close-input-port compat-in-slice)
(test "read-bytevector! uses the current binary input port by default"
      '(3 #u8(65 66 67 0))
      (call-with-binary-input-file compat-file
        (lambda (port)
          (let ((target (make-bytevector 4 0)))
            (parameterize ((current-input-port port))
              (list (read-bytevector! target) target))))))
(delete-file compat-file)
(test "delete-file compat file" #f (file-exists? compat-file))
(test "read-bytevector grows through a short binary file read"
      '(9001 65 90 #t)
      (let ((path (temporary-file-path)))
        (call-with-binary-output-file path
          (lambda (port)
            (write-bytevector (make-bytevector 9000 65) port)
            (write-bytevector #u8(88 90 89) port 1 2)))
        (let ((result
               (call-with-binary-input-file path
                 (lambda (port)
                   (let ((bytes (read-bytevector 100000 port)))
                     (list (bytevector-length bytes)
                           (bytevector-u8-ref bytes 8191)
                           (bytevector-u8-ref bytes 9000)
                           (eof-object? (read-bytevector 1 port))))))))
          (delete-file path)
          result)))
(test "read-bytevector handles EOF at an exact growth boundary"
      '(16384 65 90 #t #u8() #t)
      (let ((path (temporary-file-path)))
        (call-with-binary-output-file path
          (lambda (port)
            (write-bytevector (make-bytevector 16383 65) port)
            (write-u8 90 port)))
        (let ((result
               (call-with-binary-input-file path
                 (lambda (port)
                   (let ((bytes (read-bytevector 100000 port)))
                     (list (bytevector-length bytes)
                           (bytevector-u8-ref bytes 8192)
                           (bytevector-u8-ref bytes 16383)
                           (eof-object? (read-bytevector 100000 port))
                           (read-bytevector 0 port)
                           (eof-object? (read-u8 port))))))))
          (delete-file path)
          result)))
(define compat-transcript-file (temporary-file-path))
(transcript-on compat-transcript-file)
(display "transcript text")
(write #t)
(write-char #\!)
(write-string " more")
(newline)
(transcript-off)
(define compat-transcript-in (open-input-file compat-transcript-file))
(test "transcript captures output" "transcript text#t! more"
      (read-line compat-transcript-in))
(close-input-port compat-transcript-in)
(delete-file compat-transcript-file)
(define compat-text-file (temporary-file-path))
(define compat-text-out (open-output-file compat-text-file))
(test "text output port predicate" #t (textual-port? compat-text-out))
(test "text output not binary" #f (binary-port? compat-text-out))
(close-output-port compat-text-out)
(delete-file compat-text-file)
(test "current-directory returns string" #t (string? (current-directory)))
(test "directory-files returns list" #t (list? (directory-files ".")))
(define compat-dir (temporary-file-path))
(make-directory compat-dir)
(test "make-directory/file-directory?" #t (file-directory? compat-dir))
(delete-directory compat-dir)
(test "delete-directory" #f (file-exists? compat-dir))
(test "temporary-file-path"
      #t
      (let ((path (temporary-file-path)))
        (and (string? path) (not (file-exists? path)))))
(test "path-join" "/tmp/vesper/file.txt" (path-join "/tmp/" "vesper" "file.txt"))
(test "path-join root" "/vesper" (path-join "/" "vesper"))
(test "path-join repeated root" "/vesper" (path-join "/" "/" "vesper"))
(test "path-basename" "file.txt" (path-basename "/tmp/vesper/file.txt"))
(test "path-directory" "/tmp/vesper" (path-directory "/tmp/vesper/file.txt"))
(test "path-directory relative filename" "." (path-directory "file.txt"))
(test "path-extension" "txt" (path-extension "/tmp/vesper/file.txt"))
(test "path-with-extension" "/tmp/vesper/file.scm"
      (path-with-extension "/tmp/vesper/file.txt" "scm"))
(test "path-with-extension root" "/file.scm"
      (path-with-extension "/file.txt" "scm"))
(test "current-second inexact" #t (inexact? (current-second)))
(test "current-jiffy integer" #t (integer? (current-jiffy)))
(test "jiffies-per-second" 1000000000 (jiffies-per-second))
(test "get-environment-variables returns alist"
      #t
      (let ((envs (get-environment-variables)))
        (or (null? envs)
            (and (pair? (car envs))
                 (string? (caar envs))
                 (string? (cdar envs))))))
(test "character sets" '(#t #t #f #t #t #t)
      (let ((set (char-set #\a "bc" (cons 100 103))))
        (list (char-set? set)
              (char-in-set? #\a set)
              (char-in-set? #\z set)
              (code-point-in-set? 101 set)
              ((char-set-predicate set) #\c)
              (8-bit-char-set? set))))
(test "character set operations" '(#t #t #t #t)
      (let* ((letters (char-set #\a #\b))
             (digits (char-set #\1 #\2))
             (both (char-set-union letters digits))
             (only-a (char-set-difference letters (char-set #\b))))
        (list (char-in-set? #\1 both)
              (not (char-in-set? #\c both))
              (char-in-set? #\a only-a)
              (not (char-in-set? #\b only-a)))))
(test "character set algebra identities" '(#t #t #t #t)
      (list
       (not (char-in-set? #\a (char-set-union)))
       (char-in-set? #\a (char-set-intersection))
       (not (char-in-set? #\a (char-set-union* '())))
       (char-in-set? #\a (char-set-intersection* '()))))
(test "8-bit character set boundary" '(#t #f)
      (list
       (8-bit-char-set? (char-set (cons 0 256)))
       (8-bit-char-set? (char-set (cons 256 257)))))
(test "8-bit character set checks stop at the first out-of-range member"
      '(#t #f #f #f 257)
      (let* ((calls 0)
             (set (%make-char-set
                   'predicate
                   (lambda (code)
                     (set! calls (+ calls 1))
                     (if (> code 256) (error "unexpected extra scan"))
                     #t)))
             (result (8-bit-char-set? set)))
        (list (8-bit-char-set? (char-set))
              (8-bit-char-set? (char-set #xD800))
              (8-bit-char-set? char-set:full)
              result calls)))
(test "char-set validates elements alongside predicate-backed sets"
      '(#t #t #t #t #t #t #t)
      (list (guard (e (#t #t)) (char-set 'alphabetic #f) #f)
            (guard (e (#t #t)) (char-set #f 'alphabetic) #f)
            (guard (e (#t #t)) (char-set 'alphabetic -1) #f)
            (guard (e (#t #t)) (char-set 'alphabetic (cons 2 1)) #f)
            (guard (e (#t #t)) (char-set 'alphabetic (vector 1)) #f)
            (guard (e (#t #t)) (char-set 'alphabetic (lambda (x) #t)) #f)
            (char-set-contains? (char-set 'alphabetic (cons 48 58)) #\5)))
(test "mixed character sets snapshot mutable constructor inputs"
      '(#t #f #t #f #t)
      (let* ((text (string-copy "1")) (range (cons 48 49))
             (from-text (char-set 'alphabetic text))
             (from-range (char-set 'alphabetic range)))
        (string-set! text 0 #\2)
        (set-car! range 49)
        (set-cdr! range 50)
        (list (char-in-set? #\1 from-text) (char-in-set? #\2 from-text)
              (char-in-set? #\0 from-range) (char-in-set? #\1 from-range)
              (char-in-set? #\a from-text))))
(test "SRFI-14 character set conversions" '(#t #t #t #t)
      (let ((set (list->char-set (list #\a #\b #\a))))
        (list
         (char-set= set (string->char-set "ab"))
         (equal? (char-set->list set) (list #\a #\b))
         (equal? (char-set->string set) "ab")
         (char-set? (->char-set #\a)))))
; Char-sets are records, but equal? compares them by contents, as MIT does:
; finite sets by their (sorted, coalesced) ranges, predicate-based sets by
; identity. member, assoc and equal hash tables follow.
(test "equal? on character sets" '(#t #t #t #f #f #t #t #f)
      (let ((inverted (char-set-invert (char-set #\a))))
        (list (equal? (char-set #\a #\b) (char-set #\b #\a))
              (equal? (char-set "abc") (char-set #\c (cons 97 99)))
              (equal? (char-set-union (char-set #\a) (char-set #\b))
                      (char-set #\a #\b))
              (equal? (char-set #\a #\b) (char-set #\a #\c))
              (equal? (char-set #\a) (char-set))
              (equal? inverted inverted)
              (equal? (list (char-set #\x)) (list (char-set #\x)))
              (equal? inverted (char-set-invert (char-set #\a))))))
(test "member, assoc and equal hash tables find equal character sets"
      '((#t) found ab none)
      (let ((table (make-equal-hash-table)))
        (hash-table-set! table (char-set #\a #\b) 'ab)
        (list (map char-set?
                   (member (char-set #\y #\x) (list 1 (char-set #\x #\y))))
              (cdr (assoc (char-set "xy")
                          (list (cons (char-set #\y #\x) 'found))))
              (hash-table-ref/default table (char-set #\b #\a) 'none)
              (hash-table-ref/default table (char-set #\a) 'none))))
(test "sparse character set lookup respects half-open ranges and gaps"
      '(#t #t #f #t #t #f #t #f #t #f #t)
      (let ((set (char-set* (append (iota 128 0 4)
                                    '((513 . 516) #xD800 #x10FFFF)))))
        (map (lambda (code) (code-point-in-set? code set))
             '(515 0 1 508 513 516 #xD800 #xD801 #x10FFFF #x10FFFE 256))))
(test "sparse membership preserves snapshots, equality and hash keys across GC"
      '(#t #f #t #t found #t #f #t)
      (let* ((range (cons 500 504))
             (codes (iota 64 0 4))
             (set (char-set* (cons range codes)))
             (other (char-set* (cons '(500 . 504) (reverse codes))))
             (table (make-equal-hash-table)))
        (hash-table-set! table set 'found)
        (gc-flip)
        (code-point-in-set? 503 set)
        (set-car! range 502)
        (set-cdr! (car (reverse (char-set->code-points set))) 501)
        (gc-flip)
        (list (code-point-in-set? 501 set)
              (code-point-in-set? 504 set)
              (equal? set other)
              (= (char-set-hash set) (char-set-hash other))
              (hash-table-ref/default table other 'missing)
              (char-in-set? #\a (char-set-adjoin! set #\a))
              (char-in-set? #\a set)
              (code-point-in-set? 503 (char-set-copy set)))))
(test "other records are equal? only to themselves" '(#f #t)
      (let ()
        (define-record-type cell (make-cell v) cell? (v cell-v))
        (let ((c (make-cell 1)))
          (list (equal? (make-cell 1) (make-cell 1)) (equal? c c)))))
(test "SRFI-14 character set updates" '(#t #f #t #t)
      (let* ((base (char-set #\a))
             (added (char-set-adjoin base #\b))
             (deleted (char-set-delete added #\a))
             (xor (char-set-xor added (char-set #\b))))
        (list (char-set-contains? added #\b)
              (char-set-contains? deleted #\a)
              (char-set-contains? deleted #\b)
              (char-set-contains? xor #\a))))
(test "SRFI-14 linear-update constructor wrappers" '(#t #t #t #t #t)
      (let ((base (char-set #\a)))
        (list (let ((set (list->char-set! '(#\b) base)))
                (and (char-set-contains? set #\a)
                     (char-set-contains? set #\b)))
              (let ((set (string->char-set! "c" base)))
                (and (char-set-contains? set #\a)
                     (char-set-contains? set #\c)))
              (let ((set (char-set-filter! char-alphabetic?
                                           (char-set #\a #\1) base)))
                (and (char-set-contains? set #\a)
                     (not (char-set-contains? set #\1))))
              (let ((set (char-set-unfold! (lambda (n) (> n 2))
                                           (lambda (n)
                                             (integer->char (+ 97 n)))
                                           1+ 0 base)))
                (and (char-set-contains? set #\a)
                     (char-set-contains? set #\b)
                     (char-set-contains? set #\c)))
              (let ((set (ucs-range->char-set! 120 123 #f base)))
                (and (char-set-contains? set #\a)
                     (char-set-contains? set #\x)
                     (char-set-contains? set #\z))))))
(test "SRFI-14 linear-update algebra wrappers" '(#t #t #t)
      (call-with-values
          (lambda ()
            (char-set-diff+intersection!
             (char-set #\a #\b) (char-set #\b #\c)))
        (lambda (difference intersection)
          (list (and (char-set-contains? difference #\a)
                     (not (char-set-contains? difference #\b)))
                (let ((set (char-set-difference!
                            (char-set #\a #\b) (char-set #\b))))
                  (and (char-set-contains? set #\a)
                       (not (char-set-contains? set #\b))))
                (let ((set (char-set-xor!
                            (char-set #\a) (char-set #\b))))
                  (and (char-set-contains? set #\a)
                       (char-set-contains? set #\b)))))))
(test "SRFI-14 character set queries" '(3 3 #t #\b #f #t)
      (let ((set (char-set #\a #\b #\c)))
        (list (char-set-size set)
              (char-set-count char-alphabetic? set)
              (char-set-every char-alphabetic? set)
              (char-set-any (lambda (char) (and (char=? char #\b) char)) set)
              (char-set<= set (char-set #\a #\b))
              (char-set= (char-set) (char-set)))))
(test "char-set-unfold maps each seed before advancing it"
      '((#\a #\b #\c) (p f g p f g p f g p))
      (let ((seed (list 0)) (events '()))
        (define (note event) (set! events (cons event events)))
        (let ((result
               (char-set-unfold
                (lambda (s) (note 'p) (= (car s) 3))
                (lambda (s) (note 'f) (integer->char (+ 97 (car s))))
                (lambda (s) (note 'g) (set-car! s (+ (car s) 1)) s)
                seed)))
          (list (char-set->list result) (reverse events)))))
(test "char-set-unfold preserves results across continuation re-entry"
      '((#\a #\b #\c #\z) (#\a #\c #\x #\z))
      (let ((resume #f) (step 0) (results '()) (base (char-set #\z)))
        (let ((result
               (char-set-unfold
                (lambda (n) (= n 3))
                (lambda (n)
                  (if (= n 1)
                      (call/cc (lambda (k) (set! resume k) #\b))
                      (integer->char (+ 97 n))))
                (lambda (n) (+ n 1)) 0 base)))
          (set! results (cons (char-set->list result) results))
          (if (= step 0)
              (begin (set! step 1) (resume #\x))
              (reverse results)))))
(test "char-set-unfold validates mapper results before advancing"
      '(#t 0)
      (let ((advances 0))
        (list (guard (e (#t #t))
                (char-set-unfold (lambda (n) #f) (lambda (n) 'bad)
                                 (lambda (n) (set! advances (+ advances 1)) n)
                                 0)
                #f)
              advances)))
(test "char-set-unfold handles many sparse characters" 3000
      (char-set-size
       (char-set-unfold (lambda (n) (= n 3000))
                        (lambda (n) (integer->char (+ #xE000 (* 2 n))))
                        (lambda (n) (+ n 1)) 0)))
(test "character-set range comparisons handle gaps and boundaries"
      '(#t #f #f #t #t #t)
      (let ((left (char-set '(10 . 20) '(30 . 40)))
            (cover (char-set '(0 . 25) '(28 . 45)))
            (gap (char-set '(0 . 15) '(16 . 45)))
            (short (char-set '(0 . 25) '(28 . 39)))
            (large (ucs-range->char-set 0 #x110000)))
        (list (char-set<= left cover)
              (char-set<= left gap)
              (char-set<= left short)
              (char-set<= (char-set) cover)
              (char-set<= large (char-set-copy large))
              (char-set=? large (char-set-copy large)))))
(test "character-set range intersection and difference preserve boundaries"
      '(((5 . 10) (12 . 20) (30 . 35) (40 . 50))
        ((0 . 5) (10 . 12) (35 . 40))
        ((256 . 4096))
        ((0 . 256) (4096 . 55296) (57344 . 1114112)))
      (let ((left (char-set '(0 . 20) '(30 . 50)))
            (right (char-set '(5 . 10) '(12 . 35) '(40 . 60)))
            (large (ucs-range->char-set 0 #x110000))
            (cut (ucs-range->char-set #x100 #x1000)))
        (list (char-set->code-points (char-set-intersection left right))
              (char-set->code-points (char-set-difference left right))
              (char-set->code-points (char-set-intersection large cut))
              (char-set->code-points (char-set-difference large cut)))))
(test "mixed character-set operations narrow finite ranges first" '(0 0)
      (let ((low (ucs-range->char-set 0 500000))
            (high (ucs-range->char-set 500000 1000000)))
        (list (char-set-size (char-set-intersection char-set:letter low high))
              (char-set-size (char-set-difference low char-set:letter low)))))
(test "finite character-set xor preserves canonical ranges"
      '(ranges ((0 . 5) (10 . 15)) ((0 . 3) (7 . 10)) 0)
      (let* ((a (char-set '(0 . 10)))
             (b (char-set '(5 . 15)))
             (xor (char-set-xor a b))
             (large (ucs-range->char-set 0 #x110000)))
        (list (%char-set-kind xor)
              (char-set->code-points xor)
              (char-set->code-points (char-set-xor a (char-set '(3 . 7))))
              (char-set-size (char-set-xor large large)))))
(test "character-set xor retains code-point behavior for surrogate inputs"
      '(predicate #t)
      (let ((set (char-set-xor (char-set #xD800))))
        (list (%char-set-kind set) (code-point-in-set? #xD800 set))))
(test "SRFI-14 character set constructors" '(#t #t #t #t #t)
      (let* ((base (char-set #\a))
             (filtered (char-set-filter char-alphabetic?
                                        (char-set #\1 #\b) base))
             (range (ucs-range->char-set 98 100))
             (unfolded (char-set-unfold (lambda (n) (> n 2))
                                        (lambda (n) (integer->char (+ 97 n)))
                                        (lambda (n) (+ n 1))
                                        0)))
        (list (char-set-contains? filtered #\a)
              (char-set-contains? filtered #\b)
              (char-set= range (char-set #\b #\c))
              (char-set? (char-set-copy range))
              (char-set-contains? unfolded #\c))))
(test "character-set constructors coalesce and deduplicate Unicode characters"
      '((0 (97 . 100) 955) ((97 . 100) 955) (97 120 955) #t)
      (list (char-set->code-points
             (list->char-set (list #\λ #\b #\a #\null #\c #\a)))
            (char-set->code-points (string->char-set "λbacλ"))
            (char-set->code-points (string->char-set "λaλ" (char-set #\x)))
            (guard (e (#t #t)) (list->char-set (list #\a 'bad)) #f)))
(test "string->char-set handles supplementary characters"
      '(66376 (128512 . 128514))
      (char-set->code-points (string->char-set "😀𐍈😁😀")))
(test "character-set constructors handle many sparse characters" '(5000 #t #t 1)
      (let* ((chars (list-tabulate 5000
                                  (lambda (i) (integer->char (+ 1000 (* i 2))))))
             (from-list (list->char-set chars))
             (string (list->string chars))
             (from-string (string->char-set string))
             (generic (char-set string)))
        (list (char-set-size from-list) (char-set=? from-list from-string)
              (char-set=? from-list generic)
              (char-set-size (string->char-set (make-string 400000 #\a))))))
(test "generic character-set ranges are sorted and merged"
      '(((2 . 23) (97 . 100)) ((2 . 23) (97 . 100)))
      (let ((a (char-set (cons 10 20) (cons 2 5) (cons 4 4) "cabba"))
            (b (char-set (cons 5 10) (cons 18 23))))
        (list (char-set->code-points
               (char-set (cons 10 20) (cons 2 5) (cons 5 10)
                         (cons 18 23) (cons 4 4) "cabba"))
              (char-set->code-points (char-set-union a b)))))
(test "character-set code-point ranges do not expose internal pairs"
      '(((98 . 99) 120) ((97 . 100) 120) 4 #t #t)
      (let* ((input (cons 97 100))
             (set (char-set input #\x))
             (returned (char-set->code-points set)))
        (set-car! input 0)
        (set-car! (car returned) 98)
        (set-cdr! (car returned) 99)
        (list returned (char-set->code-points set) (char-set-size set)
              (char-set-contains? set #\a) (char-set-contains? set #\c))))
(test "char-set-filter skips unused predicate on empty set" '(#t #t)
      (let ((empty (char-set-filter #f (char-set)))
            (with-base (char-set-filter #f (char-set)
                                        (char-set #\a))))
        (list (and (char-set? empty)
                   (not (char-in-set? #\a empty)))
              (and (char-in-set? #\a with-base)
                   (not (char-in-set? #\b with-base))))))
(test "character-set map and filter visit members and retain their results"
      '((#\A #\B #\C) (#\a #\c) (#\a #\b #\c))
      (let ((seen '()) (set (char-set #\a #\b #\c)))
        (let ((mapped (char-set-map char-upcase set))
              (filtered (char-set-filter (lambda (ch)
                                           (set! seen (cons ch seen))
                                           (not (char=? ch #\b)))
                                         set)))
          (list (char-set->list mapped) (char-set->list filtered)
                (reverse seen)))))
(test "character-set filtering keeps state across continuation re-entry"
      '((#\a #\b) (#\b))
      (let ((resume #f) (seen '()) (step 0))
        (let ((filtered (char-set-filter
                         (lambda (ch)
                           (if (char=? ch #\a)
                               (call/cc (lambda (k) (set! resume k) #t))
                               #t))
                         (char-set #\a #\b))))
          (set! seen (cons (char-set->list filtered) seen))
          (if (= step 0)
              (begin (set! step 1) (resume #f))
              (reverse seen)))))
(test "char-set folds skip unused predicate on empty set" '(0 #t #f)
      (list (char-set-count #f (char-set))
            (char-set-every #f (char-set))
            (char-set-any #f (char-set))))
(test "character-set comparison skips unused singleton arguments"
      '(#t #t #t #t #t #f #t)
      (list (char-set=?) (char-set=? 'unused) (char-set= 'unused)
            (char-set<=) (char-set<= 'unused)
            (char-set=? (char-set #\a) (char-set #\b) 'unused)
            (guard (e (#t #t)) (char-set=? (char-set #\a) 'invalid) #f)))
(test "empty character-set comparisons stop at a predicate member"
      '(#f 33 #f 33 #f #t)
      (let* ((calls 0)
             (set (%make-char-set
                   'predicate
                   (lambda (code)
                     (set! calls (+ calls 1))
                     (if (> code 32) (error "unexpected extra scan"))
                     (= code 32))))
             (left (char-set=? (char-set) set))
             (left-calls calls))
        (set! calls 0)
        (let* ((right (char-set=? set (char-set))) (right-calls calls))
          (list left left-calls right right-calls
                (char-set=? (char-set)
                            (%make-char-set 'predicate (lambda (code) (= code 0))))
                (char-set=? (char-set) (char-set))))))
(test "char-set-every returns the predicate's last true value"
      '(98 #f #t)
      (list (char-set-every char->integer (char-set #\a #\b))
            (char-set-every (lambda (ch) (and (char=? ch #\a) 'yes))
                            (char-set #\a #\b))
            (char-set-every (lambda (ch) 'yes) (char-set))))
(test "character-set predicates stop without materializing the whole set"
      '(first #f 1 1)
      (let ((set (char-set-invert (char-set))) (any-calls 0) (every-calls 0))
        (let* ((any-result (char-set-any (lambda (ch) (set! any-calls (+ any-calls 1)) 'first)
                                         set))
               (every-result (char-set-every (lambda (ch) (set! every-calls (+ every-calls 1)) #f)
                                             set)))
          (list any-result every-result any-calls every-calls))))
(test "predicate character-set cursors skip surrogate code points" #xE000
      (let ((set (%make-char-set 'predicate (lambda (code) #t))))
        (%char-set-next-code set #xD800)))
(test "compute-char-set preserves fragmented ranges and continuation state"
      '((3003 #t #t #t #t) (3002 #f #t #t #t))
      (let ((resume #f) (step 0) (results '()))
        (let ((set
               (compute-char-set
                (lambda (ch)
                  (let ((code (char->integer ch)))
                    (cond ((= code 2)
                           (call/cc (lambda (k) (set! resume k) #t)))
                          ((< code 6000) (even? code))
                          (else (or (= code #xD7FF) (= code #xE000)
                                    (= code #x10FFFF)))))))))
          (set! results
                (cons (list (char-set-size set) (code-point-in-set? 2 set)
                            (code-point-in-set? #xD7FF set)
                            (code-point-in-set? #xE000 set)
                            (code-point-in-set? #x10FFFF set))
                      results))
          (if (= step 0)
              (begin (set! step 1) (resume #f))
              (reverse results)))))
(test "character-set insertion handles many disjoint ranges" '(500000 500001 #t)
      (let* ((set (list->char-set (map integer->char (iota 500000 #xE000 2))))
             (added (char-set-adjoin set (integer->char #x10FFFF))))
        (list (char-set-size set) (char-set-size added)
              (char-set-contains? added (integer->char #x10FFFF)))))
(test "batch character-set insertion coalesces ranges and ignores duplicates"
      '((97 99 101) ((97 . 102) 122))
      (let* ((set (char-set #\a #\c #\e))
             (added (char-set-adjoin set #\d #\b #\b #\z)))
        (list (char-set->code-points set) (char-set->code-points added))))
(test "batch character-set insertion handles thousands of sparse characters"
      '(3000 6000 #t)
      (let* ((set (list->char-set (map integer->char (iota 3000 #xE000 2))))
             (chars (map integer->char (iota 3000 #x20000 2)))
             (added (apply char-set-adjoin set chars)))
        (list (char-set-size set) (char-set-size added)
              (char-set-contains? added (car chars)))))
(test "finite union and xor merge large fragmented ranges"
      '(30000 30000 60000 60000 #t)
      (let* ((a (list->char-set (map integer->char (iota 30000 #xE000 4))))
             (b (list->char-set (map integer->char (iota 30000 #xE002 4))))
             (union (char-set-union a b)) (xor (char-set-xor a b)))
        (list (char-set-size a) (char-set-size b) (char-set-size union)
              (char-set-size xor) (char-set=? union xor))))
(test "character-set counting keeps state across continuation re-entry" '(2 1)
      (let ((resume #f) (seen '()) (step 0))
        (let ((n (char-set-count
                  (lambda (ch)
                    (if (char=? ch #\a)
                        (call/cc (lambda (k) (set! resume k) #t))
                        #t))
                  (char-set #\a #\b))))
          (set! seen (cons n seen))
          (if (= step 0)
              (begin (set! step 1) (resume #f))
              (reverse seen)))))
(test "char-set-fold skips unused reducer on empty set"
      17
      (char-set-fold #f 17 (char-set)))
(test "char-set-fold preserves continuation state for finite sets"
      '((#\c #\b #\a) (#\c replacement))
      (let ((resume #f) (step 0) (results '()))
        (let ((result (char-set-fold
                       (lambda (ch acc)
                         (if (char=? ch #\b)
                             (call/cc (lambda (k) (set! resume k) (cons ch acc)))
                             (cons ch acc)))
                       '() (char-set #\a #\b #\c))))
          (set! results (cons result results))
          (if (= step 0)
              (begin (set! step 1) (resume '(replacement)))
              (reverse results)))))
(test "char-set-fold handles many fragmented ranges" 5000
      (let ((set (list->char-set
                  (map integer->char (iota 5000 #xE000 2)))))
        (char-set-fold (lambda (ch count) (+ count 1)) 0 set)))
(test "finite character-set cursors cross ranges and remain reusable"
      '(#\a #\b #\b #\c #\e #t #t)
      (let* ((set (char-set (cons 97 100) #\e))
             (first (char-set-cursor set))
             (second (char-set-cursor-next set first))
             (third (char-set-cursor-next set second))
             (fourth (char-set-cursor-next set third))
             (end (char-set-cursor-next set fourth)))
        (list (char-set-ref set first) (char-set-ref set second)
              (char-set-ref set (char-set-cursor-next set first))
              (char-set-ref set third) (char-set-ref set fourth)
              (end-of-char-set? end)
              (guard (e (#t #t)) (char-set-ref (char-set #\a) first) #f))))
(test "character-set cursors traverse many fragmented ranges" 5000
      (let ((set (list->char-set
                  (map integer->char (iota 5000 #xE000 2)))))
        (let loop ((cursor (char-set-cursor set)) (count 0))
          (if (end-of-char-set? cursor)
              count
              (loop (char-set-cursor-next set cursor) (+ count 1))))))
(test "predicate character-set fold keeps its cursor lookahead" '(0 1)
      (let* ((limit 2) (seen '())
             (set (%make-char-set 'predicate
                                  (lambda (code) (or (< code limit)
                                                     (>= code 2))))))
        (call/cc
         (lambda (return)
           (char-set-fold (lambda (ch ignored)
                            (set! seen (cons (char->integer ch) seen))
                            (set! limit 0)
                            (if (= (length seen) 2) (return (reverse seen)))
                            #f)
                          #f set)))))
(test "ucs-range bounds clamp without error"
      #t
      (char-in-set? #\A
                    (ucs-range->char-set 65
                                         1000000000000000000000000000000
                                         #f)))
(test "ucs-range invalid upper errors when requested"
      #t
      (guard (e (#t #t))
        (ucs-range->char-set 65 #x110001 #t)
        #f))
(test "SRFI-14 character set xor and partition" '(#t #t)
      (call-with-values
          (lambda ()
            (char-set-diff+intersection (char-set #\a #\b)
                                         (char-set #\b #\c)))
        (lambda (difference intersection)
          (list (and (char-set-contains? difference #\a)
                     (not (char-set-contains? difference #\b)))
                (and (char-set-contains? intersection #\b)
                     (not (char-set-contains? intersection #\a)))))))
(test "SRFI-14 character set iteration" '(#\a #\b #\c #t 3)
      (let* ((set (char-set "abc"))
             (cursor (char-set-cursor set))
             (next (char-set-cursor-next set cursor))
             (last (char-set-cursor-next set next))
             (end (char-set-cursor-next set last)))
        (list (char-set-ref set cursor)
              (char-set-ref set next)
              (char-set-ref set last)
              (end-of-char-set? end)
              (char-set-fold (lambda (char n) (+ n 1)) 0 set))))
(test "SRFI-14 standard character sets" '(#t #t #t #t #t)
      (list (char-set-contains? char-set:letter #\a)
            (char-set-contains? char-set:digit #\7)
            (char-set-contains? char-set:letter+digit #\7)
            (char-set-contains? char-set:ascii #\z)
            (char-set-contains? char-set:hex-digit #\F)))
(test "SRFI-14 extended standard character sets"
      '(#t #t #t #t #t #t #t #f #t #f)
      (list (char-set-contains? char-set:punctuation #\!)
            (char-set-contains? char-set:symbol #\+)
            (char-set-contains? char-set:graphic #\A)
            (char-set-contains? char-set:graphic #\!)
            (char-set-contains? char-set:printing #\space)
            (char-set-contains? char-set:iso-control (integer->char 0))
            (char-set-contains? char-set:title-case (integer->char #x01C5))
            (char-set-contains? char-set:title-case #\A)
            (char-set-contains? char-set:printing #\newline)
            (char-set-contains? char-set:graphic #\space)))
(test "fixed character sets retain their exact members and finite ranges"
      '(65 31 (31 127 159) (#t #t #t #t #t #t) #t)
      (let* ((control (char-set (cons 0 32) (cons 127 160)))
             (title-codes '(453 456 459 498 8072 8073 8074 8075 8076 8077
                            8078 8079 8088 8089 8090 8091 8092 8093 8094 8095
                            8104 8105 8106 8107 8108 8109 8110 8111
                            8124 8140 8188))
             (table (make-equal-hash-table)))
        (hash-table-set! table char-set:iso-control 'found)
        (list (char-set-size char-set:iso-control)
              (char-set-size char-set:title-case)
              (map char->integer
                   (filter (lambda (ch) (char-in-set? ch char-set:iso-control))
                           (map integer->char '(31 32 126 127 159 160))))
              (list (char-set=? control char-set:iso-control)
                    (equal? control char-set:iso-control)
                    (eq? (hash-table-ref table control) 'found)
                    (equal? (map char->integer (char-set->list char-set:title-case))
                            title-codes)
                    (eq? (%char-set-kind char-set:iso-control) 'ranges)
                    (eq? (%char-set-kind char-set:title-case) 'ranges))
              (not (code-point-in-set? #xD800 char-set:iso-control)))))
(test "named cased set includes title-case characters"
      '(#t #t #t #t #f #f #t)
      (let ((set (char-set 'cased)))
        (list (char-in-set? #\a set) (char-in-set? #\A set)
              (char-in-set? #\ǅ set) (char-in-set? #\ª set)
              (char-in-set? #\中 set) (char-in-set? #\1 set)
              (char-set-every (lambda (ch) (char-in-set? ch set))
                              char-set:title-case))))
(test "SRFI-14 Unicode punctuation and symbols"
      '(#t #t #t #t)
      (list (char-set-contains? char-set:punctuation (integer->char #x2014))
            (char-set-contains? char-set:symbol (integer->char #x2603))
            (char-set-contains? char-set:graphic (integer->char #x2603))
            (char-set-contains? char-set:printing (integer->char #x2603))))
(test "SRFI-14 character set hash" #t
      (= (char-set-hash (char-set #\a #\b) 17)
         (char-set-hash (char-set #\b #\a) 17)))
(test "SRFI-14 character set hash rejects zero bound" #t
      (guard (e (#t #t))
        (char-set-hash (char-set #\a) 0)
        #f))
(test "char-set-hash distinguishes omitted and invalid bounds"
      '(#t #t #t #t #t)
      (let ((set (char-set #\a)))
        (list (integer? (char-set-hash set))
              (< (char-set-hash set 17) 17)
              (guard (e (#t #t)) (char-set-hash set #f) #f)
              (guard (e (#t #t)) (char-set-hash (char-set) #f) #f)
              (guard (e (#t #t)) (char-set-hash set 1.0) #f))))
(test "SRFI-14 char-set-unfold preserves finite range storage" 3
      (char-set-size
       (char-set-unfold (lambda (x) (= x 3))
                        (lambda (x) (integer->char (+ 65 x)))
                        (lambda (x) (+ x 1))
                        0)))
(test "character set code points" '((97 . 100))
      (char-set->code-points (char-set #\a "bc")))
(test "malformed character sets are rejected"
      '(#f #f #t)
      (let ((bad-predicate (vector 'char-set 'predicate 42))
            (bad-ranges (vector 'char-set 'ranges (list 42)))
            (good (char-set "A")))
        (list (char-set? bad-predicate)
              (char-set? bad-ranges)
              (char-set? good))))
(test "char-set accepts code points" #t
      (char-in-set? #\* (char-set 42)))
(test "char-set rejects unknown names" #t
      (guard (exn (else #t))
        (char-set 'definitely-not-a-character-set)
        #f))
(test "unicode character set excludes surrogates"
      #t
      (not (code-point-in-set? #xD800 (char-set 'unicode))))
(test "unicode character set excludes unassigned code points"
      '(#f #f #t)
      (list (code-point-in-set? #x0378 (char-set 'unicode))
            (code-point-in-set? #x10FFFF (char-set 'unicode))
            (code-point-in-set? #xE000 (char-set 'unicode))))
(test "read-delimited-string preserves delimiter" '("abc" #\, #\, "def")
      (call-with-input-string "abc,def"
        (lambda (port)
          (let ((set (char-set #\,)))
            (list (read-delimited-string set port)
                  (peek-char port)
                  (read-char port)
                  (read-delimited-string set port))))))
(test "legacy delimiter read-string preserves delimiter" '("abc" #\, #\, "def")
      (call-with-input-string "abc,def"
        (lambda (port)
          (let ((set (char-set #\,)))
            (list (read-string set port)
                  (peek-char port)
                  (read-char port)
                  (read-string set port))))))
(test "discard-chars preserves delimiter" '(#f #\, #\,)
      (call-with-input-string "abc,def"
        (lambda (port)
          (let ((set (char-set #\,)))
            (list (discard-chars set port)
                  (peek-char port)
                  (read-char port))))))
(test "read-string! bounded and partial" '(3 2 "abcxy" #t)
      (let ((target (string-copy ".....")))
        (let ((count (call-with-input-string "abc"
                       (lambda (port) (read-string! target port 0 5)))))
          (list count
                (call-with-input-string "xy"
                  (lambda (port) (read-string! target port 3 5)))
                target
                (eof-object?
                 (call-with-input-string ""
                   (lambda (port) (read-string! target port 0 2))))))))
(test "read-substring! compatibility" "aZc"
      (let ((target (string-copy "abc")))
        (call-with-input-string "Z"
          (lambda (port)
            (read-substring! target 1 2 port)
            target))))
(test "read-string! zero range" 0
      (let ((target (string-copy "abc")))
        (call-with-input-string "x"
          (lambda (port) (read-string! target port 1 1)))))
(test "read-string! validates range" #t
      (guard (e (#t #t))
        (read-string! (string-copy "abc") (open-input-string "x") 2 1)
        #f))
(test "read-string! validates empty-range port" '(#t #t)
      (list (guard (e (#t #t))
              (read-string! (make-string 0) 42 0 0)
              #f)
            (guard (e (#t #t))
              (read-string! (make-string 0)
                            (open-input-bytevector (bytevector))
                            0 0)
              #f)))
(test "string-copy! rejects immutable empty destination" #t
      (guard (e (#t #t))
        (string-copy! "" 0 "" 0 0)
        #f))

(section "Additional R7RS Compatibility")

(test "boolean=? true" #t (boolean=? #t #t #t))
(test "boolean=? false" #f (boolean=? #t #t #f))
(test "boolean=? rejects non-boolean" #f (boolean=? #t 1))
(define call-with-port-result
  (let ((p (open-input-string "x")))
    (cons (call-with-port p read-char)
          (input-port-open? p))))
(test "call-with-port closes" (cons #\x #f) call-with-port-result)
(test "call-with-port preserves port on continuation escape" #t
      (let ((p (open-input-string "x")))
        (call/cc
          (lambda (k)
            (call-with-port p (lambda (port) (k #t)))))
        (let ((open? (input-port-open? p)))
          (close-input-port p)
          open?)))
(define close-port-output (open-output-string))
(test "port? output" #t (port? close-port-output))
(test "i/o-port? distinguishes directional ports" '(#f #f #f)
      (list (i/o-port? (open-input-string "x"))
            (i/o-port? (open-output-string))
            (i/o-port? 42)))
(close-port close-port-output)
(test "close-port closes output" #f (output-port-open? close-port-output))
(test "exact alias" #t (exact? (exact 1.0)))
(test "inexact alias" #t (inexact? (inexact 1)))
(test "exact-integer?" #t (exact-integer? 42))
(test "exact-integer? inexact" #f (exact-integer? 42.0))
(test "floor-quotient positive" 3 (floor-quotient 10 3))
(test "floor-remainder positive" 1 (floor-remainder 10 3))
(test "floor-quotient negative" -4 (floor-quotient -10 3))
(test "floor-remainder negative" 2 (floor-remainder -10 3))
(test "cross-cancel overflowing fraction products and quotients"
      '(5000000003/7 -11/5000000009 1 0)
      (let ((a 5000000003/5000000009))
        (list (* a 5000000009/7) (/ a -5000000003/11)
              (/ -9223372036854775808/3 -9223372036854775808/3)
              (* a 0 5000000009/7))))
(test "exact conversion keeps a large power-of-two denominator"
      (list -1 (expt 2 100))
      (let ((x (exact (expt -2.0 -100))))
        (list (numerator (- x)) (denominator x))))
(test "exact rational rounding at machine limits and ties"
      '((-3074457345618258603 -3074457345618258602 -3074457345618258602 -3074457345618258603)
        (-2 -1 -1 -1) (0 1 0 0) (0 1 0 1) (-1 0 0 0) (-1 0 0 -1)
        (0 1 0 0) (1 2 1 2) (-2 -1 -1 -2) (-3 -2 -2 -2))
      (map (lambda (x) (list (floor x) (ceiling x) (truncate x) (round x)))
           '(-9223372036854775808/3 -9223372036854775808/9223372036854775807
             4611686018427387903/9223372036854775807
             4611686018427387904/9223372036854775807
             -4611686018427387903/9223372036854775807
             -4611686018427387904/9223372036854775807
             1/2 3/2 -3/2 -5/2)))
(test "floor/ values" '(-4 2)
      (call-with-values (lambda () (floor/ -10 3)) list))
(test "truncate-quotient negative" -3 (truncate-quotient -10 3))
(test "truncate-remainder negative" -1 (truncate-remainder -10 3))
(test "truncate/ values" '(-3 -1)
      (call-with-values (lambda () (truncate/ -10 3)) list))
(test "truncate/ bignum values"
      '(-33333333333333333333 -1)
      (call-with-values
        (lambda () (truncate/ -100000000000000000000 3))
        list))
(test "floor/ bignum values"
      '(-33333333333333333334 2)
      (call-with-values
        (lambda () (floor/ -100000000000000000000 3))
        list))
(test "letrec*" 3
      (letrec* ((x 1)
                (y (+ x 2)))
        y))
(define list-set-target (list 'a 'b 'c))
(list-set! list-set-target 1 'x)
(test "list-set!" '(a x c) list-set-target)
(test "square" 49 (square 7))
(test "string->vector" '#(#\b #\c) (string->vector "abcd" 1 3))
(test "string->vector decodes mixed-width slices into independent vectors"
      '(#(#\A #\λ #\雪 #\𝄞) #(#\x #\λ #\雪 #\𝄞) #())
      (let* ((s (string-slice "zAλ雪𝄞y" 1 5))
             (left (string->vector s))
             (right (string->vector s 0 4)))
        (vector-set! right 0 #\x)
        (list left right (string->vector s 4 4))))
(test "symbol=? true" #t (symbol=? 'a 'a 'a))
(test "symbol=? false" #f (symbol=? 'a 'a 'b))
(test "symbol=? validates compared arguments and short-circuits" '(#t #t #t #f)
      (list (guard (e (#t #t)) (symbol=? 1 'a) #f)
            (guard (e (#t #t)) (symbol=? 'a 1) #f)
            (guard (e (#t #t)) (symbol=? 'a 'a 1) #f)
            (symbol=? 'a 'b 1)))
(test "and-let* returns final clause and supports bound variables"
      '(#t 7 5 9 4 #f 0)
      (let ((n 0) (x 9) (stop #f))
        (list (and-let* ())
              (and-let* ((y 7)))
              (and-let* (((+ 2 3))))
              (and-let* (x))
              (and-let* (x (y 4)))
              (and-let* (stop ((begin (set! n 1) #t))) 'unreachable)
              n)))
(test "and-let* evaluates clauses once and binds sequentially" '(12 1)
      (let ((n 0))
        (let ((result (and-let* ((x (begin (set! n (+ n 1)) 4))
                                 ((positive? x))
                                 (x (+ x 2)))
                        (* x 2))))
          (list result n))))
(test "vector->string" "bc" (vector->string '#(#\a #\b #\c #\d) 1 3))
(test "vector->string encodes slices and preserves character errors"
      '("Aλ雪𝄞" "xλ雪𝄞" ""
        "The object not-char, passed as an argument to vector->string, is not the correct type.")
      (let* ((v (vector 'outside #\A #\λ #\雪 #\𝄞 'outside))
             (s (vector->string v 1 5))
             (copy (vector->string v 1 5)))
        (string-set! copy 0 #\x)
        (list s copy (vector->string '#() 0 0)
              (guard (e (else (error-object-message e)))
                (vector->string (vector (integer->char 0) 'not-char))))))
(test "ASCII character constructors preserve order and mutability"
      '("Az!" "AZ!" "AZ!" #t)
      (let ((s (vector->string (vector #\λ #\A #\Z #\! #\雪) 1 4))
            (constant (string #\A #\Z #\!)))
        (let ((before (string-copy s)))
          (string-set! s 1 #\z)
          (list s before constant
                (guard (e (else #t)) (string-set! constant 1 #\z) #f)))))
(test "vector->string and string retain their encoding error precedence"
      '("list->string: character cannot be stored in a string"
        "The object bad, passed as an argument to vector->string, is not the correct type."
        "string: character cannot be stored in a string")
      (let ((nul (integer->char 0)))
        (list (guard (e (else (error-object-message e)))
                (vector->string (vector #\a nul #\b)))
              (guard (e (else (error-object-message e)))
                (vector->string (vector #\a nul 'bad)))
              (guard (e (else (error-object-message e)))
                (string #\a nul 'bad)))))
(test "format radix and char" "hex ff oct 377 bin 1010 char A"
      (format #f "hex ~x oct ~o bin ~b char ~c" 255 255 10 #\A))
(test "format supports the SRFI-28 string-returning interface"
      '("Hello, World!" "(one \"two\")\n~" "plain" #t)
      (list (format "Hello, ~a" "World!")
            (format "~s~%~~" '(one "two"))
            (format "plain")
            (guard (e (#t #t)) (format "~a") #f)))
(test "format fresh line" "a\nb" (format #f "a~&b"))
(test "format space directive" "a b" (format #f "a~_b"))
(test "bytevector writer preserves decimal widths across output batches"
      '("#u8()" "#u8(0 9 10 99 100 101 255)" #t)
      (let ((bytes (make-bytevector 513 0)))
        (do ((i 0 (+ i 1))) ((= i 513))
          (bytevector-u8-set! bytes i (modulo i 256)))
        (list (write-to-string #u8())
              (write-to-string #u8(0 9 10 99 100 101 255))
              (equal? bytes (read (open-input-string (write-to-string bytes)))))))
(test "write-simple" "\"x\"" (call-with-output-string
                                (lambda (p) (write-simple "x" p))))
(test "write-shared" "(1 2)" (call-with-output-string
                                (lambda (p) (write-shared '(1 2) p))))
(test "write-shared emits labels" "(#0=(1) #0#)"
      (call-with-output-string
        (lambda (p)
          (let ((x (list 1)))
            (write-shared (list x x) p)))))
(test "write-simple repeats shared data" "((1) (1))"
      (call-with-output-string
        (lambda (p)
          (let ((x (list 1)))
            (write-simple (list x x) p)))))
(test "exact-nonnegative-integer?" #t (exact-nonnegative-integer? 0))
(test "exact-rational?" #t (exact-rational? 1/3))
(test "exact-integer-sqrt" '(5 2)
      (call-with-values (lambda () (exact-integer-sqrt 27)) list))
(test "euclidean/" '(4 3)
      (call-with-values (lambda () (euclidean/ -13 -4)) list))
(test "ceiling/" '(4 -3)
      (call-with-values (lambda () (ceiling/ 13 4)) list))
(test "round/" '(4 -1)
      (call-with-values (lambda () (round/ 15 4)) list))
(test "integer-divide" '(-3 -1)
      (let ((qr (integer-divide -10 3)))
        (list (integer-divide-quotient qr)
              (integer-divide-remainder qr))))
(test "modexp" 46 (modexp 1234 5678 90))
(test "modexp validates exact integer domain and preserves zero exponent"
      '(1 #t #t #t #t)
      (list (modexp 2 0 1)
            (guard (e (#t #t)) (modexp 2.0 3 5) #f)
            (guard (e (#t #t)) (modexp 2 3.0 5) #f)
            (guard (e (#t #t)) (modexp 2 3 -5) #f)
            (guard (e (#t #t)) (modexp 2 -1 5) #f)))
(test "floor->exact" #t (exact? (floor->exact 3.7)))
(test "logistic" 0.5 (logistic 0))
(test "logsumexp rejects circular input" #t
      (let ((cycle (circular-list 0.0 1.0)))
        (guard (e (#t #t))
          (logsumexp cycle)
          #f)))
(test "conjugate" -2 (imag-part (conjugate (make-rectangular 1 2))))
(test "stable log1p tiny" #t (< (abs (- (log1p 1e-20) 1e-20)) 1e-30))
(test "stable expm1 tiny" #t (< (abs (- (expm1 1e-20) 1e-20)) 1e-30))
(test "stable sqrt1pm1 tiny" #t (< (abs (- (sqrt1pm1 1e-20) 5e-21)) 1e-30))
(test "stable log1pexp large" 1000.0 (log1pexp 1000.0))
(test "complex stable numerical helpers" #t
      (and (complex? (log1p 1+2i))
           (complex? (expm1 1+2i))
           (complex? (sqrt1pm1 1+2i))
           (complex? (log1pexp 1+2i))))
(test "log1p real branch cut" #t
      (and (complex? (log1p -2))
           (= (real-part (log1p -2)) 0.0)))
(test "sqrt1pm1 real branch cut" #t
      (and (complex? (sqrt1pm1 -2))
           (= (real-part (sqrt1pm1 -2)) -1.0)
           (= (imag-part (sqrt1pm1 -2)) 1.0)))
(test "log1pexp large complex finite" #t
      (let ((z (log1pexp 1000+1i)))
        (and (finite? (real-part z))
             (finite? (imag-part z))
             (< (abs (- (real-part z) 1000.0)) 1e-12)
             (< (abs (- (imag-part z) 1.0)) 1e-12))))
(test "digit-value rejects alphabetic digit syntax" #f (digit-value #\f))
(test "unicode digit-value" 5 (digit-value (integer->char #x0665)))
(test "unicode digit-value extended arabic-indic" 7
      (digit-value (integer->char #x06F7)))
(test "unicode digit-value fullwidth" 9
      (digit-value (integer->char #xFF19)))
(test "unicode digit-value newer ranges" '(3 5 0)
      (list (digit-value (integer->char #x07C3))
            (digit-value (integer->char #x1D7D3))
            (digit-value (integer->char #x1E140))))
(test "digit-value rejects alphabetic characters" #f
      (digit-value #\A))
(test "character digit conversions" '(#t #t #f #\e #\9)
      (list (char-alphanumeric? #\a)
            (= (char->digit #\E 16) 14)
            (char->digit #\9 8)
            (digit->char 14 16)
            (digit->char 9)))
(test "char->digit accepts Unicode decimal digits"
      '(5 9 5)
      (list (char->digit (integer->char #x0665))
            (char->digit (integer->char #xFF19))
            (char->digit (integer->char #x1D7D3))))
(test "character digit conversion validation" #t
      (guard (e (#t #t))
        (digit->char 10 10)
        #f))
(test "character names" '("space" "A" #\space #\A #\λ)
      (list (char->name #\space)
            (char->name #\A)
            (name->char "SPACE")
            (name->char "A")
            (name->char (char->name #\λ))))
(test "name->char null" #\null (name->char "null"))
(test "character name validation" #t
      (guard (e (#t #t))
        (name->char "not-a-character")
        #f))
(test "char-foldcase" #\a (char-foldcase #\A))
(test "string-foldcase" "abc" (string-foldcase "AbC"))
(test "unicode char predicates" #t
      (and (char-alphabetic? (integer->char #x03bb))
           (char-upper-case? (integer->char #x0391))
           (char-lower-case? (integer->char #x03b1))
           (char-whitespace? (integer->char #x2003))))
(test "unicode char-foldcase final sigma" (integer->char #x03c3)
      (char-foldcase (integer->char #x03c2)))
(test "unicode string-upcase expands" "SSFFI" (string-upcase "ßﬃ"))
(test "ASCII uppercasing and lowercasing preserve nonletters and view boundaries"
      '("AZ[A-9" "az[a-9" "" "SSZ")
      (let ((s (string-slice "λaz[A-9雪" 1 7)))
        (list (string-upcase s) (string-downcase s)
              (string-upcase "") (string-upcase "ßz"))))
(test "case conversion writes exact UTF-8 widths after expansion"
      #u8(65 195 137 233 155 170 240 157 132 158 83 83)
      (string->utf8 (string-upcase "aé雪𝄞ß")))
(test "Unicode uppercasing and lowercasing preserve context across words"
      '("STRASSE Σ" "aς aσa")
      (list (string-upcase "Straße σ") (string-downcase "AΣ AΣA")))
(test "unicode string-downcase final sigma"
      (unicode-char #x03bf #x03c2)
      (string-downcase (unicode-char #x039f #x03a3)))
(test "ASCII titlecase distinguishes ignorable punctuation from word breaks"
      "A'b.c:d^e`f-G H9I"
      (string-titlecase "a'B.C:D^E`F-g h9i"))
(test "unicode string-titlecase final sigma"
      (unicode-char #x039f #x03c2)
      (string-titlecase (unicode-char #x039f #x03a3)))
(test "unicode string-foldcase expands" "ssi̇ksμσσσffi"
      (string-foldcase "ẞİKſµΣςσﬃ"))
(test "string transformations return immutable strings" '(#t #t #t #t)
      (list
       (guard (e (#t #t))
         (let ((s (string-upcase "a"))) (string-set! s 0 #\x) #f))
       (guard (e (#t #t))
         (let ((s (string-downcase "A"))) (string-set! s 0 #\x) #f))
       (guard (e (#t #t))
         (let ((s (string-foldcase "A"))) (string-set! s 0 #\x) #f))
       (guard (e (#t #t))
         (let ((s (string-normalize-nfc "a"))) (string-set! s 0 #\x) #f))))
(test "unicode string-ci uses full foldcase" #t
      (and (string-ci=? "straße" "STRASSE")
           (string-ci=? (unicode-char #x0399 #x03A0 #x03A0 #x039F #x03A3)
                        (unicode-char #x03B9 #x03C0 #x03C0 #x03BF #x03C3))))
(test "unicode normalize nfd decomposes latin accent"
      (unicode-char 101 769)
      (string-normalize-nfd (unicode-char 233)))
(test "unicode normalize nfc composes latin accent"
      (unicode-char 233)
      (string-normalize-nfc (unicode-char 101 769)))
(test "unicode normalize orders combining marks"
      (unicode-char 97 807 769)
      (string-normalize-nfd (unicode-char 97 769 807)))
(test "unicode normalize nfkd expands ligature"
      "ffi"
      (string-normalize-nfkd (string (integer->char 64259))))
(test "unicode normalize nfkc fullwidth"
      "ABC123"
      (string-normalize-nfkc (unicode-char 65313 65314 65315 65297 65298 65299)))
(test "unicode normalized nfc predicate" #t
      (and (string-normalized-nfc? (unicode-char 233))
           (not (string-normalized-nfc? (unicode-char 101 769)))))
(test "MIT normalization aliases" #t
      (and (string=? (string->nfc (unicode-char 101 769)) (unicode-char 233))
           (string-in-nfc? (unicode-char 233))
           (string-in-nfd? (unicode-char 101 769))))
(test "features contains unicode tables" #t
      (and (not (not (memq 'unicode-normalization (features))))
           (not (not (memq 'unicode-case-folding (features))))
           (not (not (memq 'unicode-character-properties (features))))))
(test "utf8 roundtrip" "abc" (utf8->string (string->utf8 "abc")))
(test "utf8 encodes two-byte character" #u8(195 169)
      (string->utf8 (string (integer->char 233))))
(test "utf8 decodes two-byte character" (string (integer->char 233))
      (utf8->string #u8(195 169)))
(test "string->utf8 range" #u8(195 169 240 157 132 158)
      (string->utf8 (unicode-char 97 233 119070) 1 3))
(test "UTF-8 ranges beginning at zero keep multibyte character boundaries"
      '("λ雪" #u8(206 187 233 155 170) 2 "λ雪c" "")
      (let ((source "λ雪𝄞") (target (string-copy "abc")))
        (list (string-copy source 0 2)
              (string->utf8 source 0 2)
              (string-copy! target 0 source 0 2)
              target
              (string-copy source 0 0))))
(test "multibyte string operations use character bounds for omitted ends"
      '("λ𝄞" "" "axx" #u8(206 187 240 157 132 158) #u8() #t #t #t)
      (let ((s (string-copy "aλ𝄞")))
        (list (string-copy s 1)
              (string-copy s 3)
              (let ((target (string-copy s)))
                (string-fill! target #\x 1)
                target)
              (string->utf8 s 1)
              (string->utf8 s 3)
              (guard (e (else #t)) (string-copy s 4) #f)
              (guard (e (else #t)) (string-fill! s #\x 4) #f)
              (guard (e (else #t)) (string->utf8 s 4) #f))))
(test "utf8->string range" (string (integer->char 233))
      (utf8->string #u8(65 195 169 66) 1 3))
(test "utf8->string validates only the selected bytes and reports the first error"
      '("AéB" "" "utf8->string: null character in string"
        "utf8->string: invalid UTF-8 leading byte"
        "utf8->string: truncated UTF-8 sequence")
      (let ((decode (lambda (bytes start end)
                      (guard (e (else (error-object-message e)))
                        (utf8->string bytes start end)))))
        (list (decode #u8(255 65 195 169 66 0) 1 5)
              (decode #u8() 0 0)
              (decode #u8(65 0 255) 0 3)
              (decode #u8(65 255 0) 0 3)
              (decode #u8(65 195 169) 0 2))))
(test "environment returns environment" #t (pair? (environment '(scheme base))))
(test "scheme-report-environment includes standard library"
      '(2 3)
      (let ((report (scheme-report-environment 5)))
        (list (eval '(length (map (lambda (x) (+ x 1)) '(1 2))) report)
              (eval '(+ 1 2) (scheme-report-environment 5)))))
(test "environment imports isolate interaction bindings"
      '(#t #t)
      (begin
        (define environment-private-binding 9173)
        (list
         (= (eval '(+ 2 3) (environment '(scheme base))) 5)
         (guard (e (#t #t))
           (eval 'environment-private-binding (environment '(scheme base)))
           #f))))
(test "environment imports only requested library exports"
      #t
      (let ((bound?
             (lambda (name spec)
               (guard (e (else #f))
                 (procedure? (eval name (environment spec)))))))
        (and (bound? '+ '(scheme base))
             (not (bound? 'write '(scheme base)))
             (bound? 'write '(scheme write))
             (not (bound? '+ '(scheme write)))
             (bound? 'sqrt '(scheme inexact))
             (not (bound? '+ '(scheme inexact)))
             (bound? 'magnitude '(scheme complex))
             (not (bound? '+ '(scheme complex)))
             (bound? 'cadddr '(scheme cxr))
             (not (bound? 'caaaar '(scheme base))))))
(test "environment import-set modifiers"
      #t
      (let ((bound?
             (lambda (name spec)
               (guard (e (else #f))
                 (procedure? (eval name (environment spec)))))))
        (and (bound? '+ '(only (scheme base) +))
             (not (bound? '- '(only (scheme base) +)))
             (not (bound? '+ '(except (scheme base) +)))
             (bound? '- '(except (scheme base) +))
             (bound? 'p:+ '(prefix (scheme base) p:))
             (not (bound? '+ '(prefix (scheme base) p:)))
             (bound? 'add '(rename (scheme base) (+ add)))
             (not (bound? '+ '(rename (scheme base) (+ add)))))))
(test "all base exports survive repeated only imports" '(42 42 #t #t)
      (let* ((base '(scheme base))
             (names (%r7rs-library-binding-names base))
             (spec (cons 'only (cons base (cons '+ names))))
             (run (lambda () (eval '(if #t (+ 40 2) (missing))
                                    (environment spec)))))
        (list (run) (run)
              (equal? (%import-set-bindings spec) (%import-set-bindings base))
              (null? (%import-set-bindings (cons 'except (cdr spec)))))))
(test "wide import sets reject a missing final name" '(#t #t)
      (let ((spec (append '(only (scheme base))
                          (%r7rs-library-binding-names '(scheme base))
                          '(missing-base-export))))
        (list (guard (e (else #t)) (environment spec) #f)
              (guard (e (else #t)) (%import-set-bindings spec) #f))))
(test "outer import modifiers see only surviving local names" '(42 #t #t)
      (let ((inner '(rename (prefix (except (scheme base) car car) p:)
                            (p:if choose) (p:+ add))))
        (list (eval '(choose #t (add 40 2) (missing))
                    (environment (list 'only inner 'choose 'add)))
              (guard (e (else #t)) (environment (list 'only inner 'p:if)) #f)
              (guard (e (else #t)) (environment (list 'except inner 'p:car)) #f))))
(test "wide simultaneous renames keep the original binding order" '(#t 42)
      (let* ((inner '(except (scheme base) _))
             (bindings (%import-set-bindings inner))
             (swap (lambda (name) (case name ((+) '-) ((-) '+) (else name))))
             (spec (cons 'rename
                         (cons inner (map (lambda (b) (list (car b) (swap (car b))))
                                          bindings)))))
        (list (equal? (%import-set-bindings spec)
                      (map (lambda (b) (cons (swap (car b)) (cdr b))) bindings))
              (eval '(- 40 2) (environment spec)))))
(test "the implicit wildcard supplies no prefixed binding" '(#t 42)
      (list (guard (e (else #t))
              (environment '(only (prefix (scheme base) p:) p:_)) #f)
            (eval '(p:_ 40 2)
                  (environment '(rename (prefix (scheme base) p:) (p:+ p:_))))))
(test "environment imports are immutable"
      #t
      (and
       (guard (e (else #t))
         (eval '(define environment-immutable-test 1)
               (environment '(scheme base)))
         #f)
       (guard (e (else #t))
         (eval '(set! + (lambda args 0))
               (environment '(scheme base)))
         #f)))
(test "environment with no imports is empty"
      #t
      (guard (e (#t #t))
        (eval '(+ 1 2) (environment))
        #f))
(test "environment rejects unknown library"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (environment '(scheme imaginary))))
(test "environment rejects malformed import modifiers"
      '(#t #t #t)
      (list
       (guard (exn (else #t))
         (environment '(only))
         #f)
       (guard (exn (else #t))
         (environment '(prefix (scheme base)))
         #f)
       (guard (exn (else #t))
         (environment '(rename (scheme unknown) (+ add)))
         #f)))
(test "environment accepts empty import modifiers" '(#t 3 3)
      (list (guard (e (#t #t))
              (eval '(+ 1 2) (environment '(only (scheme base)))) #f)
            (eval '(+ 1 2) (environment '(except (scheme base))))
            (eval '(+ 1 2) (environment '(rename (scheme base))))))
(test "environment restricts implicit syntax to imported names" #t
      (let ((fails? (lambda (expr env)
                      (guard (e (#t #t)) (eval expr env) #f))))
        (and (fails? '(if #t 1 2) (environment))
             (fails? '(quote 1) (environment '(scheme write)))
             (fails? '(lambda () 1) (environment '(only (scheme base) if)))
             (fails? '(if #t 1 2) (environment '(except (scheme base) if)))
             (fails? '(let () 1) (environment '(except (scheme base) let)))
             (fails? '(and 1 2) (environment '(prefix (scheme base) p:)))
             (fails? '(if #t 1 2)
                     (environment '(rename (scheme base) (if custom-if))))
             (fails? '(let-syntax ((m (syntax-rules () ((m) 1)))) (m))
                     (environment '(except (scheme base) syntax-rules))))))
(test "environment projects core forms through nested import sets" '(1 2 3 4)
      (let ((env (environment '(only (scheme base) if)
                              '(rename (only (prefix (scheme base) p:) p:if)
                                       (p:if choose))
                              '(prefix (only (scheme base) if) alt:))))
        (list (eval '(if #t 1 0) env)
              (eval '(choose #f (missing) 2) env)
              (eval '(alt:if #t 3 (missing)) env)
              (eval '(custom-if #t 4 0)
                    (environment '(rename (scheme base) (if custom-if)))))))
(test "environment aliases respect lexical scope and private syntax" '(5 7 9 11)
      (let ((env (environment '(prefix (scheme base) p:))))
        (list (eval '((p:lambda (p:if) (p:if 2 3)) p:+) env)
              (eval '((p:lambda () (p:define (f x) x) (f 7))) env)
              (eval '(p:cond (#f 0) (p:else 9)) env)
              (eval '(when #t 11) (environment '(only (scheme base) when))))))
(test "environment imports syntax-rules and quasiquote markers"
      '(8 (a 3 4 5) (a (unquote 3)))
      (let ((env (environment '(prefix (scheme base) p:))))
        (list (eval '(p:let-syntax ((m (p:syntax-rules () ((m) 8)))) (m)) env)
              (eval '(p:quasiquote (a (p:unquote 3)
                                      (p:unquote-splicing (p:list 4 5)))) env)
              (eval '(quasiquote (a (unquote 3)))
                    (environment '(only (scheme base) quasiquote))))))
(test "environment projects the default syntax-rules ellipsis" '((1 2 3) 4)
      (list (eval '(p:let-syntax
                       ((m (p:syntax-rules ()
                             ((m x p:...) (p:list x p:...)))))
                     (m 1 2 3))
                  (environment '(prefix (scheme base) p:)))
            (eval '(let-syntax ((m (syntax-rules ()
                                     ((m x ...) 0)
                                     ((m x) x))))
                     (m 4))
                  (environment '(except (scheme base) ...)))))
(test "environment swaps core names simultaneously" '(#f 2)
      (let ((env (environment '(rename (scheme base) (if and) (and if)))))
        (list (eval '(if #f 1 2) env) (eval '(and #f 1 2) env))))
(test "environment rejects unknown import identifiers"
      '(#t #t #t)
      (list
       (guard (exn (else #t))
         (environment '(only (scheme base) definitely-not-exported))
         #f)
       (guard (exn (else #t))
         (environment '(except (scheme base) definitely-not-exported))
         #f)
       (guard (exn (else #t))
         (environment '(rename (scheme base) (definitely-not-exported renamed)))
         #f)))
(test "environment rejects conflicting rename modifiers" '(#t #t #t #t)
      (list (guard (e (#t #t))
              (environment '(rename (scheme base) (car first) (car second))) #f)
            (guard (e (#t #t))
              (environment '(rename (scheme base) (car first) (cdr first))) #f)
            (guard (e (#t #t))
              (environment '(rename (scheme base) (car cdr))) #f)
            (guard (e (#t #t))
              (environment '(rename (prefix (only (scheme base) car cdr) p:)
                                    (p:car p:cdr))) #f)))
(test "environment rename swaps bindings simultaneously" '(2 1)
      (let ((env (environment '(rename (only (scheme base) car cdr)
                                       (car cdr) (cdr car))
                              '(only (scheme base) quote))))
        (list (eval '(car '(1 . 2)) env) (eval '(cdr '(1 . 2)) env))))
(define-library (compat smoke)
  (export define-library-value)
  (import (scheme base))
  (begin
    (define define-library-value 91)))
(import (compat smoke))
(test "define-library begin" 91 define-library-value)
(test "error object guard"
      '("boom" (1 2))
      (guard (exn
              ((error-object? exn)
               (list (error-object-message exn)
                     (error-object-irritants exn))))
        (error "boom" 1 2)))
(test "raise-continuable returns handler value"
      'returned
      (with-exception-handler
        (lambda (exn) 'returned)
        (lambda () (raise-continuable 'continuable))))
(test "syntax-error object kind"
      #t
      (guard (exn
              ((read-error? exn) #t)
              (else #f))
        (syntax-error "bad syntax")))
(test "file-error? structured object"
      #t
      (file-error? (make-error-object 'file "missing" '("x"))))
(define include-test-file (temporary-file-path))
(define include-test-out (open-output-file include-test-file))
(write-string "(define included-value 77)" include-test-out)
(close-output-port include-test-out)
(include include-test-file)
(test "include" 77 included-value)
(delete-file include-test-file)
(define-record-type record-collision
  (make-record-a x)
  record-a?
  (x record-a-x set-record-a-x!))
(define-record-type record-collision
  (make-record-b x)
  record-b?
  (x record-b-x))
(define-record-type reordered-record
  (make-reordered y x)
  reordered-record?
  (x reordered-x)
  (y reordered-y))
(define-record-type partial-record
  (make-partial y)
  partial-record?
  (x partial-x)
  (y partial-y))
(define record-a-instance (make-record-a 1))
(define record-b-instance (make-record-b 2))
(define reordered-record-instance (make-reordered 20 10))
(define partial-record-instance (make-partial 30))
(test "record unique tag" #f (record-a? record-b-instance))
(test "record accessor" 1 (record-a-x record-a-instance))
(set-record-a-x! record-a-instance 3)
(test "record mutator" 3 (record-a-x record-a-instance))
(test "record constructor reordered fields" '(10 20)
      (list (reordered-x reordered-record-instance)
            (reordered-y reordered-record-instance)))
(test "record constructor omitted field" #f
      (partial-x partial-record-instance))
(test "record constructor included field" 30
      (partial-y partial-record-instance))
(test "record constructor aliases retain their record type" '(#t 2)
      (let ()
        (define-record-type thing (make-thing x) thing? (x thing-x))
        (let ((constructor make-thing))
          (set! make-thing (lambda (x) x))
          (let ((obj (constructor 2)))
            (list (thing? obj) (thing-x obj))))))
(test "record field procedures retain their predicate" '(1 2)
      (let ()
        (define-record-type thing (make-thing x) thing? (x thing-x set-thing-x!))
        (let ((obj (make-thing 1)))
          (set! thing? (lambda (x) #f))
          (let ((before (thing-x obj)))
            (set-thing-x! obj 2)
            (list before (thing-x obj))))))
(test "record predicate rebinding cannot bypass field type checks" '(#t #t)
      (let ()
        (define-record-type thing (make-thing x) thing? (x thing-x set-thing-x!))
        (set! thing? (lambda (x) #t))
        (list (guard (e (#t #t)) (thing-x (vector 'wrong 7)) #f)
              (guard (e (#t #t)) (set-thing-x! (vector 'wrong 7) 2) #f))))
(test "record fields do not capture the constructor type tag" '(#t 1)
      (let ()
        (define-record-type thing
          (make-thing make-thing) thing? (make-thing thing-x))
        (let ((obj (make-thing 1)))
          (list (thing? obj) (thing-x obj)))))
(test "record accessor rejects wrong type"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (record-a-x record-b-instance)))
(test "wide record layouts preserve field identity and permutation"
      '(#f #t #t)
      (let* ((fields (map (lambda (_) (string->uninterned-symbol "x")) (iota 128)))
             (rt (make-record-type 'wide fields))
             (rev (reverse fields))
             (build (record-constructor rt rev))
             (value (apply build (iota 128))))
        (gc-flip)
        (list (%record-layout rt fields 'build)
              (equal? (vector->list (%record-layout rt (take rev 40) 'build))
                      (iota 40 127 -1))
              (equal? (map (lambda (field) ((record-accessor rt field) value)) rev)
                      (iota 128)))))
(test "wide records report the earliest offending name"
      '("make-record-type: duplicate field name 0"
        "record-constructor: duplicate field 0"
        "record-constructor: no field missing in record type wide")
      (let* ((xs (map (lambda (i) (string->symbol (number->string i))) (iota 65)))
             (rt (make-record-type 'wide xs)))
        (define (report thunk)
          (guard (e (#t (condition/report-string e))) (thunk)))
        (list (report (lambda () (make-record-type 'wide (append xs (list #f (car xs))))))
              (report (lambda () (record-constructor rt (append xs (list 'missing (car xs))))))
              (report (lambda () (record-constructor rt (append xs '(missing))))))))
(test "large record validation compares field names by identity"
      '(#t "define-record-type: duplicate field name"
           "define-record-type: constructor field is not a record field")
      (let* ((names (map (lambda (_) (string->uninterned-symbol "x")) (iota 256)))
             (specs (map (lambda (name) (list name (gensym))) names)))
        (define (check fields specs)
          (guard (e ((error-object? e) (error-object-message e)))
            (validate-record-type-spec 'r 'make-r fields 'r? specs)))
        (list (check (reverse names) specs)
              (check names (append specs (list (cadr specs))))
              (check (append names '(x)) specs))))
(test "record duplicate checks keep memq behavior on improper lists"
      '(#t error)
      (list (record-duplicates? '(a a . b))
            (guard (e ((error-object? e) 'error))
              (record-duplicates? '(a b b . c)))))
(test "record rejects duplicate fields"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (let ()
          (define-record-type bad-record
            (make-bad-record x)
            bad-record?
            (x bad-x)
            (x bad-x2))
          #f)))
(test "record rejects duplicate constructor fields"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (let ()
          (define-record-type bad-record
            (make-bad-record x x)
            bad-record?
            (x bad-x))
          #f)))
(test "record rejects unknown constructor field"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (let ()
          (define-record-type bad-record
            (make-bad-record y)
            bad-record?
            (x bad-x))
          #f)))
(test "record rejects duplicate generated binding"
      #t
      (guard (exn
              ((error-object? exn) #t)
              (else #f))
        (let ()
          (define-record-type bad-record
            (make-bad-record x)
            bad-record?
            (x make-bad-record))
          #f)))

; The names are checked before anything is defined, so a bad one is
; define-record-type's error, not define's.
(test "define-record-type reports a bad name itself"
      '("define-record-type: type name must be a symbol \"p\""
        "define-record-type: predicate name must be a symbol 5")
      (list (guard (e (#t (condition/report-string e)))
              (eval '(define-record-type "p" (mk a) p? (a pa))
                    (interaction-environment)))
            (guard (e (#t (condition/report-string e)))
              (let ()
                (define-record-type q #f 5 (a qa))
                #f))))
(test "define-record-type reports a bad type name in a body too"
      "define-record-type: type name must be a symbol 7"
      (guard (e (#t (condition/report-string e)))
        (let ()
          (define-record-type 7 (mk a) p? (a pa))
          #f)))

(section "Opaque Records")

; Records are their own type (R7RS 3.2): no other predicate accepts one, and
; no vector or list operation reaches inside.
(test "records are disjoint from other types"
      '(#f #f #f #f #f #f #f #f #f #f #f #t #t)
      (let ((r (make-record-a 1)))
        (list (vector? r) (procedure? r) (pair? r) (null? r) (string? r)
              (symbol? r) (number? r) (char? r) (boolean? r) (bytevector? r)
              (port? r) (record? r) (record-a? r))))
(test "vector and list operations reject records"
      '(error error error error error error)
      (let ((r (make-reordered 1 2)))
        ; Through lambdas, so the VM's inline vector opcodes run too.
        (map (lambda (op) (guard (e (#t 'error)) (op) 'accepted))
             (list (lambda () (vector-ref r 0))
                   (lambda () (vector-set! r 0 'forged))
                   (lambda () (vector-length r))
                   (lambda () (vector->list r))
                   (lambda () (length r))
                   (lambda () (car r))))))
(test "record fields survive rejected vector writes" '(1 2)
      (let ((r (make-reordered 2 1)))
        (guard (e (#t #f)) (vector-set! r 1 'forged))
        (list (reordered-x r) (reordered-y r))))
(test "vectors cannot forge records" '(#f #f #f)
      (list (record-a? (vector make-record-a 1))
            (record-a? (vector record-collision 1))
            (reordered-record? (list->vector (list reordered-record 1 2)))))
(test "the type name is bound to the record type" '(#t #t #f #t)
      (list (record-type? reordered-record)
            (eq? (record-type-descriptor reordered-record-instance)
                 reordered-record)
            (record? reordered-record)
            ; The second record-collision definition rebound the name.
            (eq? (record-type-descriptor record-b-instance) record-collision)))
(test "record-type-name keeps brackets; field names in order"
      '("reordered-record" "<bracketed>" (x y) (a))
      (let ()
        (define-record-type <bracketed> (make-bracketed a) bracketed?
          (a bracketed-a))
        (list (record-type-name reordered-record)
              (record-type-name <bracketed>)
              (record-type-field-names reordered-record)
              (record-type-field-names <bracketed>))))
(test "records print as #[name N], without brackets" '(#t #t #t #t #t)
      (let ()
        (define-record-type <bracketed> (make-bracketed a) bracketed?
          (a bracketed-a))
        (let* ((r (make-bracketed 1))
               (text (write-to-string r)))
          (list (string-prefix? "#[bracketed " text)
                (string-suffix? "]" text)
                ; The number is the object's: stable, and unique to it.
                (string=? text (write-to-string r))
                (not (string=? text (write-to-string (make-bracketed 1))))
                (string-prefix? "#[record-type "
                                (write-to-string <bracketed>))))))
(test "record printing survives a collection" #t
      (let* ((r (make-record-a 5))
             (before (write-to-string r)))
        (gc-flip)
        (string=? before (write-to-string r))))
(test "records evaluate to themselves" '(#t #t)
      (let ((r (make-record-a 1)))
        (list (eq? r (eval r (interaction-environment)))
              (eq? r (car (eval (list 'list r) (interaction-environment)))))))
(test "records compare by identity" '(#f #t #t #t)
      (let ((r (make-reordered 1 2)))
        (list (equal? (make-reordered 1 2) (make-reordered 1 2))
              (equal? r r) (eqv? r r) (eq? r r))))
(test "records as hash table keys across collections" '(1 2 none 1 2 none none)
      (let ((a (make-reordered 1 2))
            (b (make-reordered 1 2))
            (eq-table (make-strong-eqv-hash-table))
            (equal-table (make-equal-hash-table)))
        (hash-table-set! eq-table a 1)
        (hash-table-set! eq-table b 2)
        (hash-table-set! equal-table a 1)
        (hash-table-set! equal-table b 2)
        (gc-flip)
        (list (hash-table-ref/default eq-table a 'none)
              (hash-table-ref/default eq-table b 'none)
              (hash-table-ref/default eq-table (make-reordered 1 2) 'none)
              (hash-table-ref/default equal-table a 'none)
              (hash-table-ref/default equal-table b 'none)
              (hash-table-ref/default equal-table (make-reordered 1 2) 'none)
              (hash-table-ref/default equal-table (vector reordered-record 1 2)
                                      'none))))
(test "a record's hash survives a collection" #t
      (let* ((r (make-reordered 1 2))
             (before (hash r)))
        (gc-flip)
        (= before (hash r))))
(test "record accessor error is MIT's wrong-type error naming the procedure"
      (let ((names (lambda (proc) (write-to-string proc))))
        (list (string-append "The object 5, passed as an argument to "
                             (names record-a-x) ", is not the correct type.")
              (string-append "The object " (write-to-string record-b-instance)
                             ", passed as an argument to "
                             (names set-record-a-x!) ", is not the correct type.")))
      (map (lambda (thunk)
             (guard (e ((error-object? e) (error-object-message e)))
               (thunk)))
           (list (lambda () (record-a-x 5))
                 (lambda () (set-record-a-x! record-b-instance 1)))))
(test "record field and argument names cannot capture the expansion"
      '(1 2 3 4 50 #t)
      (let ()
        (define-record-type node (make-node rtd layout index obj value) node?
          (rtd node-rtd) (layout node-layout) (index node-index)
          (obj node-obj) (value node-value set-node-value!))
        (let ((n (make-node 1 2 3 4 5)))
          (set-node-value! n 50)
          (list (node-rtd n) (node-layout n) (node-index n) (node-obj n)
                (node-value n) (node? n)))))
(test "a field named like the type" '(7 #t)
      (let ()
        (define-record-type point (make-point point) point? (point point-x))
        (list (point-x (make-point 7)) (record-type? point))))
(test "rebinding the type name does not affect the record procedures"
      '(#t 1)
      (let ()
        (define-record-type thing (make-thing x) thing? (x thing-x))
        (set! thing 'gone)
        (let ((obj (make-thing 1)))
          (list (thing? obj) (thing-x obj)))))
(test "define-record-type with a bare constructor name" '(1 2 #t)
      (let ()
        (define-record-type point make-point point? (x point-x) (y point-y))
        (let ((p (make-point 1 2)))
          (list (point-x p) (point-y p) (point? p)))))
(test "define-record-type with no constructor" '(#f #t)
      (let ()
        (define-record-type point #f point? (x point-x))
        (list (point? 5) (record-type? point))))
(test "define-record-type in an imported environment" '(#t 4 #f)
      (eval '(let ()
               (define-record-type pt (mk x) pt? (x pt-x))
               (list (pt? (mk 3)) (pt-x (mk 4)) (vector? (mk 5))))
            (environment '(scheme base))))
(test "define-record-type with many fields in a body" '(0 39 #t)
      (let ()
        (define-record-type wide
          (make-wide f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
                     f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30
                     f31 f32 f33 f34 f35 f36 f37 f38 f39)
          wide?
          (f0 wide-f0) (f1 wide-f1) (f2 wide-f2) (f3 wide-f3) (f4 wide-f4)
          (f5 wide-f5) (f6 wide-f6) (f7 wide-f7) (f8 wide-f8) (f9 wide-f9)
          (f10 wide-f10) (f11 wide-f11) (f12 wide-f12) (f13 wide-f13)
          (f14 wide-f14) (f15 wide-f15) (f16 wide-f16) (f17 wide-f17)
          (f18 wide-f18) (f19 wide-f19) (f20 wide-f20) (f21 wide-f21)
          (f22 wide-f22) (f23 wide-f23) (f24 wide-f24) (f25 wide-f25)
          (f26 wide-f26) (f27 wide-f27) (f28 wide-f28) (f29 wide-f29)
          (f30 wide-f30) (f31 wide-f31) (f32 wide-f32) (f33 wide-f33)
          (f34 wide-f34) (f35 wide-f35) (f36 wide-f36) (f37 wide-f37)
          (f38 wide-f38) (f39 wide-f39 set-wide-f39!))
        (let ((w (make-wide 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19
                            20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36
                            37 38 39)))
          (list (wide-f0 w) (wide-f39 w) (wide? w)))))

(section "MIT Record Procedures")

(test "record? matches MIT"
      '(#t #f #f #f #f #f #t #t #t #t #f)
      (list (record? (make-record-a 1))
            (record? record-collision)
            (record? 5)
            (record? (vector 1))
            (record? (delay 1))
            (record? (make-promise 1))
            (record? (char-set #\a))
            (record? (open-input-bytevector (bytevector 1)))
            (record? (open-output-bytevector))
            (record? (guard (e (#t e)) (error "boom")))
            (record? car)))
(test "make-record-type and the procedural API" '("q" #t 1 5 #f #t (a b))
      (let* ((q (make-record-type 'q '(a b)))
             (make-q (record-constructor q))
             (q? (record-predicate q))
             (q-a (record-accessor q 'a))
             (set-q-b! (record-modifier q 'b))
             (qq (make-q 1 2)))
        (set-q-b! qq 5)
        (list (record-type-name q) (q? qq) (q-a qq) ((record-accessor q 'b) qq)
              (q? (make-record-a 1)) (record? qq) (record-type-field-names q))))
(test "record-constructor with a field list leaves the rest #f" '(#f 9 (1 #f 3))
      (let* ((q (make-record-type "q" '(a b c)))
             (make-q2 (record-constructor q '(b)))
             (make-q3 (record-constructor q '(c a)))
             (r (make-q2 9))
             (s (make-q3 3 1)))
        (list ((record-accessor q 'a) r)
              ((record-accessor q 'b) r)
              (map (lambda (f) ((record-accessor q f) s)) '(a b c)))))
(test "record-constructor of five or more fields" '(1 5)
      (let* ((q (make-record-type 'q '(a b c d e)))
             (r ((record-constructor q) 1 2 3 4 5)))
        (list ((record-accessor q 'a) r) ((record-accessor q 'e) r))))
(test "define-record-type types work with the procedural API" '(7 8 #t)
      (let ((r ((record-constructor reordered-record '(y x)) 8 7)))
        (list (reordered-x r) ((record-accessor reordered-record 'y) r)
              ((record-predicate reordered-record) r))))
(test "the procedural API rejects bad arguments"
      '(error error error error error error error error)
      (let ((q (make-record-type 'q '(a b))))
        (map (lambda (thunk) (guard (e (#t 'error)) (thunk) 'accepted))
             (list (lambda () (record-accessor q 'c))
                   (lambda () ((record-accessor q 'a) 1))
                   (lambda () ((record-accessor q 'a) (make-record-a 1)))
                   (lambda () ((record-constructor q) 1))
                   (lambda () (record-constructor q '(a a)))
                   (lambda () (make-record-type 'bad '(x x)))
                   (lambda () (record-type-descriptor 5))
                   (lambda () (record-type-descriptor (delay 1)))))))
(test "runtime record types cannot be built or modified" '(error error #t)
      (let ((char-set-type (record-type-descriptor (char-set #\a))))
        (list (guard (e (#t 'error)) (record-constructor char-set-type) #f)
              (guard (e (#t 'error))
                (record-modifier char-set-type 'kind) #f)
              (record-type? char-set-type))))

(section "Opaque Runtime Objects")

(test "error objects are conditions, not vectors" '(#f #t #t "boom" (1 2))
      (let ((e (guard (e (#t e)) (error "boom" 1 2))))
        (list (vector? e) (record? e) (error-object? e)
              (error-object-message e) (error-object-irritants e))))
(test "error objects print as MIT conditions" '(#t #t #t)
      (let ((e (guard (e (#t e)) (error "boom")))
            (display-to-string
             (lambda (x)
               (call-with-output-string (lambda (port) (display x port))))))
        (list (string-prefix? "#[condition " (write-to-string e))
              (string-suffix? " \"simple-error\"]" (write-to-string e))
              (string-suffix? " simple-error]" (display-to-string e)))))
(test "vectors cannot forge error objects" '(#f #f)
      (list (error-object? (vector 'error-object 'error "boom" '()))
            (file-error? (vector (list 'error-object) 'file "x" '()))))
(test "condition/report-string" '("boom 1 \"two\" three" "The object (), passed as the first argument to car, is not the correct type.")
      (list (guard (e (#t (condition/report-string e)))
              (error "boom" 1 "two" 'three))
            (guard (e (#t (condition/report-string e))) (car (list-tail '(1) 1)))))
(test "the default handler reports a condition's message and irritants"
      "Unhandled exception: boom 1 \"two\"\n"
      (let ((e (guard (e (#t e)) (error "boom" 1 "two")))
            (saved *wind-stack*))
        (let ((text (call-with-output-string
                     (lambda (port)
                       (let ((console %console-port))
                         (set! %console-port port)
                         (*default-exception-handler* e)
                         (set! %console-port console))))))
          ; The handler resets the wind stack, as it does when it ends a
          ; computation; this one continues.
          (set! *wind-stack* saved)
          text)))
; make-error-object takes any irritants object, as R7RS raise takes any
; object; a non-list one is written whole, not walked as a list.
(test "condition/report-string with irritants that are not a list"
      '("x 5" "x (1 . 2)" "x")
      (list (condition/report-string (make-error-object 'error "x" 5))
            (condition/report-string (make-error-object 'error "x" '(1 . 2)))
            (condition/report-string (make-error-object 'error "x" '()))))
(test "the default handler reports non-list irritants"
      "Unhandled exception: x 5\n"
      (let ((e (guard (e (#t e)) (raise (make-error-object 'error "x" 5))))
            (saved *wind-stack*))
        (let ((text (call-with-output-string
                     (lambda (port)
                       (let ((console %console-port))
                         (set! %console-port port)
                         (*default-exception-handler* e)
                         (set! %console-port console))))))
          (set! *wind-stack* saved)
          text)))
(test "promises are opaque" '(#f #f #t #f)
      (list (vector? (delay 1)) (record? (delay 1)) (promise? (delay 1))
            (promise? (vector (list 'promise) (cons #t 1)))))
(test "promises print their state like MIT's"
      '(#t #t #t #t)
      (let ((p (delay (+ 1 2))))
        (let ((before (write-to-string p)))
          (force p)
          (list (string-prefix? "#[promise " before)
                (string-suffix? " (unevaluated)]" before)
                (string-suffix? " (evaluated) 3]" (write-to-string p))
                (string-suffix? " (evaluated) \"s\"]"
                                (write-to-string (make-promise "s")))))))
(test "a promise whose value contains it prints" #t
      (let* ((cell (list 1))
             (p (make-promise cell)))
        (set-car! cell p)
        (string? (write-to-string p))))
(test "char-sets and their cursors are opaque" '(#f #t #t #f #f #t)
      (let* ((set (char-set #\a #\b))
             (cursor (char-set-cursor set)))
        (list (vector? set) (record? set) (char-set? set)
              (vector? cursor)
              (char-set? (vector 'char-set 'ranges '()))
              (string-prefix? "#[char-set " (write-to-string set)))))
(test "char-set cursors walk to the end" '((#\a #\b) #t)
      (let ((set (char-set #\a #\b)))
        (let loop ((cursor (char-set-cursor set)) (chars '()))
          (if (end-of-char-set? cursor)
              (list (reverse chars) (end-of-char-set? cursor))
              (loop (char-set-cursor-next set cursor)
                    (cons (char-set-ref set cursor) chars))))))
(test "char-set operations reject non-cursors" '(error error)
      (let ((set (char-set #\a)))
        (list (guard (e (#t 'error)) (char-set-ref set (vector 'char-set-cursor set 97)))
              (guard (e (#t 'error)) (end-of-char-set? 5) (char-set-ref set 5)))))

(section "Vector/String Additions")

(test "vector-copy" '#(2 3) (vector-copy '#(1 2 3 4) 1 3))
(define copy-target (vector 0 0 0 0))
(vector-copy! copy-target 1 '#(8 9))
(test "vector-copy!" '#(0 8 9 0) copy-target)
(test "vector-copy! handles overlap in both directions"
      '(#(0 0 1 2) #(1 2 3 3))
      (let ((right (vector 0 1 2 3))
            (left (vector 0 1 2 3)))
        (vector-copy! right 1 right 0 3)
        (vector-copy! left 0 left 1 4)
        (list right left)))
(test "vector-copy arity" '(#t #t)
      (list
       (guard (e (#t #t)) (vector-copy '#(1) 0 1 2) #f)
       (guard (e (#t #t)) (vector-copy! (vector 0) 0 '#(1) 0 1 2) #f)))
(test "vector-copy validates ranges" '(#t #t #t #t #t #t)
      (list
       (guard (e (#t #t)) (vector-copy '#(1 2) -1 1) #f)
       (guard (e (#t #t)) (vector-copy '#(1 2) 2 1) #f)
       (guard (e (#t #t)) (vector-copy '#(1 2) 0 3) #f)
       (guard (e (#t #t)) (vector-copy! (vector 0) 2 '#(1) 0 1) #f)
       (guard (e (#t #t)) (vector-copy! (vector 0) 0 '#(1 2) 0 2) #f)
       (guard (e (#t #t)) (vector-copy! (vector 0) 0 42 0 0) #f)))
(test "vector-append" '#(1 2 3 4) (vector-append '#(1 2) '#(3 4)))
(test "vector-append names itself when an argument is invalid"
      "The object (3 4), passed as an argument to vector-append, is not the correct type."
      (guard (e (else (error-object-message e)))
        (vector-append '#(1 2) '(3 4))))
(test "vector-append allocates fresh storage and shares its elements"
      '(#() #t #t #(#(7)) #(changed))
      (let* ((item (vector 7))
             (input (vector item))
             (result (vector-append '#() input '#()))
             (same-element? (eq? item (vector-ref result 0))))
        (vector-set! result 0 'changed)
        (list (vector-append) (not (eq? result input)) same-element?
              input result)))
(test "vector-map" '#(5 7 9) (vector-map + '#(1 2 3) '#(4 5 6)))
(define vector-for-each-sum 0)
(vector-for-each (lambda (x) (set! vector-for-each-sum (+ vector-for-each-sum x)))
                 '#(1 2 3))
(test "vector-for-each" 6 vector-for-each-sum)
(test "string-map" "bcd"
      (string-map (lambda (ch) (integer->char (+ 1 (char->integer ch)))) "abc"))
(define string-for-each-sum 0)
(string-for-each
  (lambda (ch)
    (set! string-for-each-sum (+ string-for-each-sum (char->integer ch))))
  "ab")
(test "string-for-each" (+ (char->integer #\a) (char->integer #\b))
      string-for-each-sum)
(test "vector traversal observes callback mutations" '(#(1 9 3) (1 9 3) #(11 29))
      (let ((a (vector 1 2 3)) (b (vector 1 2 3))
            (c (vector 1 2)) (d (vector 10 20)) (seen '()))
        (let ((mapped (vector-map (lambda (x)
                                    (if (= x 1) (vector-set! a 1 9)) x)
                                  a)))
          (vector-for-each (lambda (x) (set! seen (cons x seen))
                             (if (= x 1) (vector-set! b 1 9))) b)
          (let ((multi (vector-map (lambda (x y)
                                     (if (= x 1) (vector-set! d 1 27))
                                     (+ x y)) c d)))
            (list mapped (reverse seen) multi)))))
(test "string traversal observes callback mutations" '("azc" (#\a #\z #\c))
      (let ((a (string-copy "abc")) (b (string-copy "abc")) (seen '()))
        (let ((mapped (string-map (lambda (ch)
                                    (if (char=? ch #\a) (string-set! a 1 #\z))
                                    ch) a)))
          (string-for-each (lambda (ch) (set! seen (cons ch seen))
                             (if (char=? ch #\a) (string-set! b 1 #\z))) b)
          (list mapped (reverse seen)))))
(test "vector-map callback re-entry preserves the first result"
      '(#(1 2 3 4) #(1 2 20 4) #f)
      (let ((resume #f) (first #f))
        (let ((result (vector-map (lambda (x)
                                    (if (= x 3)
                                        (call/cc (lambda (k) (set! resume k) x))
                                        x))
                                  '#(1 2 3 4))))
          (if first
              (list first result (eq? first result))
              (begin (set! first result) (resume 20))))))
(test "string-map callback re-entry can change the encoded width"
      '("🦉あλZ" "🦉あ!Z")
      (let ((resume #f) (first #f))
        (let ((result (string-map (lambda (x y)
                                    (if (char=? x #\c)
                                        (call/cc (lambda (k) (set! resume k) y))
                                        y))
                                  "abcd" "🦉あλZ")))
          (if first
              (list first result)
              (begin (set! first result) (resume #\!))))))
(test "string-map rejects invalid results before later callbacks" 1
      (let ((calls 0))
        (guard (e (#t #f))
          (string-map (lambda (ch) (set! calls (+ calls 1)) #f) "abc"))
        calls))
(test "sequence traversal stops at the shortest input and ignores callback values"
      '(#(11) "a" #t #t)
      (list (vector-map + (vector 1 2) (vector 10))
            (string-map (lambda (a b) a) "abc" "z")
            (begin (vector-for-each (lambda (x) (values 1 2)) (vector 1 2)) #t)
            (begin (string-for-each (lambda (x) (values 1 2)) "ab") #t)))
(define string-copy-target (string-copy "xxxx"))
(string-copy! string-copy-target 1 "abcd" 1 3)
(test "string-copy!" "xbcx" string-copy-target)
(test "string-copy! copies overlapping UTF-8 string views"
      '(3 "aéé𝄞z" "éé" "éé𝄞")
      (let* ((root (string-copy "aé𝄞bz"))
             (source (string-slice root 1 3))
             (target (string-slice root 1 4))
             (next (string-copy! target 1 source)))
        (list next root source target)))
(test "string-copy! validates ranges" '(#t #t #t #t #t #t)
      (list
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 0 "xy" -1 1) #f)
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 0 "xy" 2 1) #f)
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 0 "xy" 0 3) #f)
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 3 "x") #f)
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 1 "xyz") #f)
       (guard (e (#t #t)) (string-copy! (string-copy "ab") 0 42) #f)))
(test "string/vector conversion validates arguments" '(#t #t #t #t #t #t #t)
      (list
       (guard (e (#t #t)) (string-copy! (string-copy "a") 0 "a" 0 1 2) #f)
       (guard (e (#t #t)) (string->vector "a" 0 1 2) #f)
       (guard (e (#t #t)) (vector->string #(#\a) 0 1 2) #f)
       (guard (e (#t #t)) (string->vector "a" -1) #f)
       (guard (e (#t #t)) (string->vector "a" 0 2) #f)
       (guard (e (#t #t)) (vector->string #(#\a) 1.0) #f)
       (guard (e (#t #t)) (vector->string #(#\a) 0 2) #f)))
(define unicode-string "aé𝄞")
(test "utf8 string-length counts characters" 3 (string-length unicode-string))
(test "utf8 string->list decodes characters" '(97 233 119070)
      (map char->integer (string->list unicode-string)))
(test "utf8 string->list respects both boundaries in mixed-width ranges"
      '((65 955 38634 119070) () (119070 121) #t)
      (let ((s "𝄞Aλ雪𝄞y"))
        (list (map char->integer (string->list s 1 5))
              (string->list s 6 6)
              (map char->integer (string->list s 4))
              (guard (e (#t #t)) (string->list s 1 7) #f))))
(test "utf8 string-ref uses character index" 119070
      (char->integer (string-ref unicode-string 2)))
(test "string-ref and string-set! handle ASCII inside multibyte views"
      '(#\a #\b #\𝄞 #\b "λ𝄞bz" "𝄞b" #t)
      (let* ((s (string-copy "λabz"))
             (slice (string-slice s 1 3))
             (before (string-ref slice 0)))
        (string-set! slice 0 #\b)
        (let ((replaced (string-ref s 1)))
          (string-set! slice 0 #\𝄞)
          (list before replaced (string-ref s 1) (string-ref s 2) s slice
                (guard (e (else #t)) (string-ref s 4) #f)))))
(test "utf8 substring uses character indexes" "é𝄞"
      (substring unicode-string 1 3))
(test "utf8 string-set! can change byte width"
      "a𝄞𝄞"
      (let ((s (string-copy unicode-string)))
        (string-set! s 1 (integer->char 119070))
        s))
(test "utf8 string-fill! range"
      "aéé"
      (let ((s (string-copy unicode-string)))
        (string-fill! s (integer->char 233) 1 3)
        s))
(test "string-fill! preserves both ends when shrinking a multibyte range"
      '("éxxx𝄞" "xxx" "xx𝄞")
      (let* ((s (string-copy "é𝄞λ雪𝄞"))
             (middle (string-slice s 1 4))
             (suffix (string-slice s 2)))
        (string-fill! s #\x 1 4)
        (list s middle suffix)))
(test "utf8 escape string literal" 119070
      (char->integer (string-ref "\x1D11E;" 0)))
(test "unicode character hex literal" 119070
      (char->integer #\x1D11E))
(test "unicode character utf8 literal" 955
      (char->integer #\λ))
(test "display writes complete UTF-8 characters of every width"
      "Aλ雪𝄞"
      (call-with-output-string
       (lambda (port)
         (for-each (lambda (c) (display c port))
                   '(#\A #\λ #\雪 #\𝄞)))))
(test "unicode write char roundtrip" "#\\𝄞"
      (write-to-string (integer->char #x1D11E)))
(test "unicode read written char roundtrip" 119070
      (char->integer (read (open-input-string
                            (write-to-string (integer->char #x1D11E))))))
(test "unicode identifier preserves utf8" 42
      (let ((λ 42)) λ))
(test "unicode identifier folds ascii and preserves lowercase unicode" 7
      (let ((fooλ 7)) Fooλ))
(test "unicode identifier foldcase" 12
      (let ((straße 12)) STRAẞE))
(test "unicode identifier foldcase expands ligature" 13
      (let ((office 13)) oﬃce))
(test "reader no-fold-case directive" "FOO"
      (symbol->string (read (open-input-string "#!no-fold-case FOO"))))
(test "reader no-fold-case preserves unicode" "ẞİKſµΣςσﬃ"
      (symbol->string (read (open-input-string "#!no-fold-case ẞİKſµΣςσﬃ"))))
(test "reader fold-case directive" "foo"
      (symbol->string (read (open-input-string "#!fold-case FOO"))))
(test "reader unicode foldcase directive" "ssi̇ksμσσσffi"
      (symbol->string (read (open-input-string "#!fold-case ẞİKſµΣςσﬃ"))))
(test "reader case directive persists per string port" '("FOO" "bar" "BAZ" "quux")
      (let ((p (open-input-string "#!no-fold-case FOO BAZ #!fold-case QUUX"))
            (q (open-input-string "BAR")))
        (let* ((a (read p)) (b (read q)) (c (read p)) (d (read p)))
          (map symbol->string (list a b c d)))))
(test "reader datum comment" 'kept
      (read (open-input-string "#;(discard (nested datum)) kept")))
(test "reader nested block comment" 'kept
      (read (open-input-string "#| outer #| inner |# done |# kept")))
(test "reader exactness/radix prefix" 16.0
      (read (open-input-string "#i#x10")))
(test "reader exact decimal" 3/2
      (read (open-input-string "#e1.50")))
(test "reader exact decimal exponent" 125
      (read (open-input-string "#e1.25e2")))
(test "decimal precision markers and signed exponents"
      '(100.0 0.01 1200.0 1.0 3/25 100.0-0.1i 29-2i)
      (list 1s2 1F-2 1.2D+3 1l0 #e1.2d-1 1d+2-1s-1i #x1d-2i))
(test "signed precision-marker symbols round trip"
      '("+1d3" "-1s2+1f-3i" "+1l2@0")
      (map (lambda (s)
             (symbol->string
              (read (open-input-string (write-to-string (string->symbol s))))))
           '("+1d3" "-1s2+1f-3i" "+1l2@0")))
(test "malformed precision markers" '(#f #f #f #f #f)
      (map string->number '("1d" "1.0s-" "1e2f3" "0x1d2" "1f.5")))
(test "numeric placeholders select inexact components unless forced exact"
      '(100.0 1.0 0.023 1/3 16.0 4 10.0+3i 1+20.0i #t #t)
      (list 1## 1#.#e-1 .23#d-1 #e1#/3# #x1# #e#b10# 1#+3i 1+2#i
            (inexact? (string->number "1#")) (exact? #e1.#)))
(test "numeric placeholders require previous digits and a trailing position"
      '(#f #f #f #f #f #f #f #f #f)
      (map string->number '("+#" ".#" "1#0" "1#.0" "1.#2" "1e2#"
                            "1#e#2" "#x1#d" "1/2#3")))
(test "escaped identifier preserves case and spaces" 9
      (let ((|Hello World| 9)) |Hello World|))
(test "escaped identifier scalar escape" 11
      (let ((|\x3BB;| 11)) λ))
(test "symbol writer escapes only names changed by syntax or case folding"
      '("plain-lowercase" "|asciiUpper|" "λplain" "|λUpper|" "|straße|" "|x y|")
      (map (lambda (name) (write-to-string (string->symbol name)))
           '("plain-lowercase" "asciiUpper" "λplain" "λUpper" "straße" "x y")))
(test "writer preserves long unescaped spans between escapes"
      '(#t #t #t #t)
      (let* ((prefix (make-string 300 #\a))
             (suffix (make-string 300 #\λ))
             (value (string-append prefix "\"|\\\n" (string (integer->char 127))
                                   suffix))
             (symbol (string->symbol value))
             (text (write-to-string value))
             (name (write-to-string symbol)))
        (list (string=? value (read (open-input-string text)))
              (eq? symbol (read (open-input-string name)))
              (char=? (string-ref text 0) #\")
              (char=? (string-ref name 0) #\|))))
(test "write escaped symbol roundtrip" "Hello World"
      (symbol->string (read (open-input-string
                             (write-to-string
                              (string->symbol "Hello World"))))))
(test "string-append*" "abc" (string-append* '("a" "b" "c")))
(test "string-append* preserves Unicode and returns an immutable string"
      '(#t #t)
      (let ((result (string-append* (list "λ" "界"))))
        (list (string=? result (string #\λ #\界))
              (guard (e (#t #t)) (string-set! result 0 #\x) #f))))
(test "string-append* validates finite string lists" '(#t #t)
      (let ((cycle (list "a" "b")))
        (set-cdr! (cdr cycle) cycle)
        (list
         (guard (e (#t #t))
           (string-append* cycle)
           #f)
         (guard (e (#t #t))
           (string-append* '("a" 2))
           #f))))
(test "string*" "a12#t" (string* (list "a" 12 #t)))
(test "string* rejects circular object lists" #t
      (let ((cycle (list "a" 2)))
        (set-cdr! (cdr cycle) cycle)
        (guard (e (#t #t))
          (string* cycle)
          #f)))
(test "string-compare" 'lt
      (string-compare "a" "b" (lambda () 'eq) (lambda () 'lt) (lambda () 'gt)))
(test "string-upper-case?" #t (string-upper-case? "ABC"))
(test "string-lower-case?" #f (string-lower-case? "Abc"))
(test "string-upper-case? ignores non-letters" #t (string-upper-case? "112"))
(test "string-lower-case? ignores non-letters" #t (string-lower-case? "112"))
(test "string case predicates handle uncased and expanding characters"
      '((#t #t) (#t #t) (#f #f) (#f #t) (#t #f) (#t #t))
      (map (lambda (s) (list (string-upper-case? s) (string-lower-case? s)))
           '("漢" "ª" "ǅ" "ß" "K" "112")))
(test "count and folds observe list tails changed by their callbacks"
      '(1 1 1 1 1 1)
      (let ((run (lambda (kind multiple?)
                   (let ((xs (list 1 2 3)))
                     (if (eq? kind 'count)
                         (let ((pred (lambda args (set-cdr! xs '()) #t)))
                           (if multiple? (count pred xs '(a b c))
                               (count pred xs)))
                         (let ((proc (lambda args (set-cdr! xs '())
                                       (+ (car args) (car (reverse args))))))
                           (if (eq? kind 'fold-left)
                               (if multiple? (fold-left proc 0 xs '(1 0 0))
                                   (fold-left proc 0 xs))
                               (if multiple? (fold proc 0 xs '(a b c))
                                   (fold proc 0 xs)))))))))
        (list (run 'count #f) (run 'count #t)
              (run 'fold #f) (run 'fold #t)
              (run 'fold-left #f) (run 'fold-left #t))))
(test "partition retains the element passed to its predicate"
      '(((1 2) ()) (() (1 2)))
      (map (lambda (answer)
             (let ((xs (list 1 2)))
               (call-with-values
                   (lambda ()
                     (partition (lambda (x)
                                  (if (= x 1) (set-car! xs 9))
                                  answer)
                                xs))
                 list)))
           '(#t #f)))
(test "string-count" 3 (string-count char-alphabetic? "abc123"))
(test "string-count restores its count when a continuation is resumed"
      '(3 2)
      (let ((resume #f) (step 0) (seen '()))
        (let ((result (string-count
                       (lambda (c)
                         (if (char=? c #\b)
                             (call/cc (lambda (k) (set! resume k) #t))
                             #t))
                       "abc")))
          (set! seen (cons result seen))
          (if (= step 0)
              (begin (set! step 1) (resume #f))
              (reverse seen)))))
(test "string-count observes mutations and stops at the shortest string"
      2
      (let ((s (string-copy "abc")))
        (string-count (lambda (a b)
                        (if (char=? a #\a) (string-set! s 1 #\z))
                        (char=? a b))
                      s "az")))
(test "string-any" #\b (string-any (lambda (c) (and (char=? c #\b) c)) "abc"))
(test "string-every" #t (string-every char-alphabetic? "abc"))
(test "string-any and string-every observe callback mutations"
      '(#\z #f #\z #t)
      (let ((a (string-copy "abc")) (b (string-copy "abc"))
            (c (string-copy "abc")))
        (list (string-any (lambda (ch)
                            (if (char=? ch #\a) (string-set! a 1 #\z))
                            (and (char=? ch #\z) ch)) a)
              (string-every (lambda (ch)
                              (if (char=? ch #\a) (string-set! b 1 #\z))
                              (not (char=? ch #\z))) b)
              (string-every (lambda (ch ignored) (if (char=? ch #\a) (string-set! c 1 #\z)) ch)
                            c "xy")
              (string-every (lambda (ch) #f) ""))))
(test "string-any and string-every short-circuit with predicate values"
      '(found #f)
      (list (string-any (lambda (ch)
                          (cond ((char=? ch #\a) #f)
                                ((char=? ch #\b) 'found)
                                (else (error "unexpected callback")))) "abc")
            (string-every (lambda (ch)
                            (cond ((char=? ch #\a) 'ok)
                                  ((char=? ch #\b) #f)
                                  (else (error "unexpected callback")))) "abc")))
(test "string-null?" #t (string-null? ""))
(test "string-head" "ab" (string-head "abcd" 2))
(test "string-tail" "cd" (string-tail "abcd" 2))
(test "string-hash matches MIT FNV-1a" '(440920331 41 52 59 25)
      (list (string-hash "abc")
            (string-hash "abc" 97)
            (string-hash "é" 97)
            (string-hash "λ" 97)
            (string-hash "𝄞" 97)))
(test "string-hash modulus" #t (< (string-hash "abc" 10) 10))
(test "string-ci-hash alias" #t
      (= (string-ci-hash "ABC") (string-hash-ci "abc")))
(test "string-hash validates modulus"
      '(#t #t #t #t #t #t)
      (list
       (guard (e (#t #t)) (string-hash "abc" 0) #f)
       (guard (e (#t #t)) (string-hash "abc" -1) #f)
       (guard (e (#t #t)) (string-hash "abc" 1.5) #f)
       (guard (e (#t #t)) (string-hash "abc" #f) #f)
       (guard (e (#t #t)) (string-hash-ci "abc" #f) #f)
       (guard (e (#t #t)) (string-hash "abc" 10 20) #f)))
(define builder (string-builder))
(builder #\a)
(builder "bé")
(test "string-builder count" 3 (builder 'count))
(test "string-builder value" "abé" (builder))
(test "string-builder snapshots mutable input" '("abc" "abc")
      (let ((b (string-builder)) (s (string-copy "abc")))
        (b s)
        (string-set! s 0 #\x)
        (list (b) (b 'mutable))))
(test "string-builder handles many pieces" 2000
      (string-length
       (let ((b (string-builder)))
         (let loop ((i 0))
           (if (= i 2000)
               (b)
               (begin (b #\x) (loop (+ i 1))))))))
(test "string-builder nfc" "é"
      (let ((b (string-builder)))
        (b "é")
        (b 'nfc)))
(builder 'reset!)
(test "string-builder empty" #t (builder 'empty?))
(test "string-builder validates buffer length"
      '(#t #t #t)
      (list
       (guard (e (#t #t)) (string-builder 0) #f)
       (guard (e (#t #t)) (string-builder -1) #f)
       (guard (e (#t #t)) (string-builder 1 2) #f)))
(test "string-builder validates command arity" #t
      (guard (e (#t #t)) ((string-builder) 'count 'count) #f))
(test "string keyword APIs validate options"
      '(#t #t #t #t)
      (list
       (guard (e (#t #t)) (string-joiner 'infix "," 'infix ";") #f)
       (guard (e (#t #t)) (string-splitter 'unknown #t) #f)
       (guard (e (#t #t)) (string-padder 'where 'leading 'where 'trailing) #f)
       (guard (e (#t #t)) (string-trimmer 'to-trim char-whitespace? 'bad #t) #f)))
(test "string-trimmer validates options" '(#t #t #t)
      (list
       (guard (e (#t #t)) (string-trimmer 'where 'bad) #f)
       (guard (e (#t #t)) (string-trimmer 'copy? 1) #f)
       (guard (e (#t #t)) (string-trimmer 'copier 1) #f)))
(test "string-splitter validates options" '(#t #t #t)
      (list
       (guard (e (#t #t)) (string-splitter 'allow-runs? 1) #f)
       (guard (e (#t #t)) (string-splitter 'copy? 1) #f)
       (guard (e (#t #t)) (string-splitter 'copier 1) #f)))
(test "string-join default separator" "a b" (string-join '("a" "b")))
(test "string-join explicit separator" "a,b" (string-join '("a" "b") ","))
(test "string-join prefix suffix" "[a,b]" (string-join '("a" "b") "," "[" "]"))
(test "string-join validates optional strings eagerly" '(#t #t #t)
      (list
       (guard (e (#t #t)) (string-join '() 42) #f)
       (guard (e (#t #t)) (string-join '() " " 42) #f)
       (guard (e (#t #t)) (string-join '() " " "" 42) #f)))
(test "string-join scales across many components" 1999
      (string-length (string-join (make-list 1000 "x") ",")))
(test "string-joiner" "<a>|<b>" ((string-joiner 'infix "|" 'prefix "<" 'suffix ">") "a" "b"))
(test "string-joiner validates keyword strings" #t
      (guard (e (#t #t)) (string-joiner 'infix 42) #f))
(test "string-joiner*" "<a>|<b>" ((string-joiner* 'infix "|" 'prefix "<" 'suffix ">") '("a" "b")))
(test "string-joiner captures inner separators and retains outer strings" "xa]-[by"
      (let* ((infix (string-copy "-"))
             (prefix (string-copy "["))
             (suffix (string-copy "]"))
             (join (string-joiner* 'infix infix 'prefix prefix 'suffix suffix)))
        (string-set! infix 0 #\!)
        (string-set! prefix 0 #\x)
        (string-set! suffix 0 #\y)
        (join '("a" "b"))))
(test "string-joiner* rejects invalid input lists and elements" '(#t #t #t)
      (let ((join (string-joiner*)))
        (list (guard (e (#t #t)) (join '("a" . "b")) #f)
              (guard (e (#t #t)) (join (circular-list "a")) #f)
              (guard (e (#t #t)) (join '("a" 1)) #f))))
(test "string-splitter runs" '("a" "b") ((string-splitter 'delimiter #\,) "a,,b"))
(test "string-splitter no runs" '("a" "" "b")
      ((string-splitter 'delimiter #\, 'allow-runs? #f) "a,,b"))
(test "string-splitter calls predicate once per character"
      '(("a" "b" "c") (#\a #\, #\, #\b #\, #\c))
      (let ((seen '()))
        (let ((parts ((string-splitter 'delimiter
                         (lambda (c) (set! seen (cons c seen)) (char=? c #\,)))
                      "a,,b,c")))
          (list parts (reverse seen)))))

(test "string-splitter scans before copying from right to left"
      '(("a" "b" "c") ((p #\a) (p #\,) (p #\,) (p #\b) (p #\,) (p #\c)
                         (c 5 6) (c 3 4) (c 0 1)))
      (let ((seen '()))
        (let ((parts ((string-splitter
                       'delimiter (lambda (c) (set! seen (cons (list 'p c) seen)) (char=? c #\,))
                       'copier (lambda (s a b) (set! seen (cons (list 'c a b) seen)) (substring s a b)))
                      "a,,b,c")))
          (list parts (reverse seen)))))

(test "UTF-8 fields preserve empty ranges and copier order"
      '(("" "λ" "" "a" "") ((6 6) (4 5) (3 3) (1 2) (0 0)))
      (let ((calls '()))
        (let ((fields ((string-splitter
                        'delimiter (char-set "😀界") 'allow-runs? #f
                        'copier (lambda (s a b)
                                  (set! calls (cons (list a b) calls))
                                  (substring s a b)))
                       "😀λ界界a😀")))
          (list fields (reverse calls)))))
(test "UTF-8 split fields use character and whitespace boundaries"
      '(("λ" "界") ("a" "λ") ("" "λ" "" "") ("λ" "a") () (""))
      (list (string-split "　λ\t界 ")
            (string-split "😀a😀😀λ😀" #\😀)
            (burst-string "界λ😀界" (char-set "界😀") #f)
            ((string-splitter 'delimiter (char-set "界😀") 'copy? #t) "λ界😀a")
            (string-split "")
            (burst-string "" #\λ #f)))
(test "finite-set trimming retains or removes matching characters"
      '("😀界" "😀界λλ" "λλ😀界" "😀界" "" "abc" (3 3) (0 0))
      (let ((keep (char-set "😀界")) (drop (char-set "λ")) (s "λλ😀界λλ"))
        (list (string-trim s keep) (string-trim-left s keep)
              (string-trim-right s keep) ((string-trimmer 'to-trim drop) s)
              (string-trim s (char-set)) ((string-trimmer 'to-trim (char-set)) "abc")
              ((string-trimmer 'to-trim drop 'copier (lambda (s a b) (list a b))) "λλλ")
              ((string-trimmer 'where 'trailing 'to-trim drop
                               'copier (lambda (s a b) (list a b))) "λλλ"))))
(test "string-splitter character-set delimiter" '("a" "b" "c")
      ((string-splitter 'delimiter (char-set #\space #\tab))
       "a b\tc"))
(test "string-splitter validates explicit copier before copy override" #t
      (guard (e (#t #t))
        ((string-splitter 'copy? #t 'copier 42) "a b")
        #f))
(test "string-pad-left" "..abc" (string-pad-left "abc" 5 #\.))
(test "string-pad-right" "abc.." (string-pad-right "abc" 5 #\.))
(test "string-padder validates arguments" '(#t #t #t #t)
      (list
       (guard (e (#t #t)) ((string-padder) "a" 1.0) #f)
       (guard (e (#t #t)) ((string-padder) "a" -1) #f)
       (guard (e (#t #t)) (string-padder 'where 'bad) #f)
       (guard (e (#t #t)) (string-padder 'fill-with "") #f)))
(test "string-padder rejects multi-character fill" #t
      (guard (e (#t #t))
        (string-padder 'fill-with "ab")
        #f))
(test "string-padder handles combining graphemes"
      '("ééx" "éx" "xéé")
      (list ((string-padder 'fill-with "é") "x" 3)
            ((string-padder) "éx" 2)
            ((string-padder 'where 'trailing 'fill-with "é") "x" 3)))
(test "string-padder clips long slices at character boundaries"
      '("é👩‍💻" "👩‍💻🇺🇸" "")
      (let* ((str (string-append "λ" (repeat-string "é👩‍💻🇺🇸" 500) "ø"))
             (view (string-slice str 1 (- (string-length str) 1))))
        (list ((string-padder 'where 'trailing) view 2)
              ((string-padder) view 2)
              ((string-padder) "" 0))))
(test "string-padder handles extended graphemes"
      '("☝️☝️x" "👩‍💻👩‍💻x" "🇺🇸🇺🇸x" "👩‍💻x")
      (list ((string-padder 'fill-with "☝️") "x" 3)
            ((string-padder 'fill-with "👩‍💻") "x" 3)
            ((string-padder 'fill-with "🇺🇸") "x" 3)
            ((string-padder) "👩‍💻x" 2)))
(test "string-padder keeps CRLF and Hangul clusters together"
      '("a\r\nb" "\r\nb" "가x" "각x" "각x")
      (list ((string-padder) "a\r\nb" 3)
            ((string-padder) "a\r\nb" 2)
            ((string-padder) "가x" 2)
            ((string-padder) "각x" 2)
            ((string-padder) "각x" 2)))

(test "string-padder accepts CRLF and Hangul fill clusters"
      '("\r\n\r\na" "가b")
      (list ((string-padder 'fill-with "\r\n") "a" 3)
            ((string-padder 'fill-with "가") "b" 2)))

(test "string-padder breaks clusters at controls"
      '("́x" "a\x200d;\nb")
      (list ((string-padder) "\ńx" 2)
            ((string-padder) "a\x200d;\nb" 3)))

(test "string-padder handles spacing marks and prepend characters"
      '("কাx" " a\x600;b" "\x200b;́b" "काकx")
      (list ((string-padder) "কাx" 2)
            ((string-padder) "a\x600;b" 3)
            ((string-padder) "a\x200b;́b" 3)
            ((string-padder 'fill-with "का") "कx" 3)))

(test "string-padder handles emoji joins and Indic conjuncts"
      '("🛑" "👩\x200d;💻" "क्षx")
      (list ((string-padder) "a\x200d;🛑" 1)
            ((string-padder) "👩\x200d;💻" 1)
            ((string-padder) "क्षx" 2)))

(test "string padding clips through shared mutable views"
      '("aXc" "Xc" "Ybc" "Yb" "λZb" "Zb")
      (let* ((left-source (string-copy "abc"))
             (left ((string-padder) left-source 2))
             (right-source (string-copy "abc"))
             (right (string-pad-right right-source 2))
             (unicode-source (string-copy "λab"))
             (unicode (string-pad-left unicode-source 2)))
        (string-set! left 0 #\X)
        (string-set! right 0 #\Y)
        (string-set! unicode 0 #\Z)
        (list left-source left right-source right unicode-source unicode)))

(test "string-trimmer" "abc" ((string-trimmer) "  abc  "))
(test "string-trimmer shares a mutable slice unless copying"
      '("  Xbc  " "Xbc" "abc" #t)
      (let* ((source (string-copy "  abc  "))
             (view ((string-trimmer) source))
             (copy ((string-trimmer 'copy? #t) source)))
        (string-set! view 0 #\X)
        (list source view copy
              (guard (e (#t #t)) (string-set! copy 0 #\Y) #f))))

(test "string-trimmer character-set" "th"
      ((string-trimmer 'to-trim char-set:numeric) "100th"))
(test "string-trim character-set" "100"
      (string-trim "100th" char-set:numeric))
(test "string-trim-left/right character-set" '("100th" "100")
      (list (string-trim-left "100th" char-set:numeric)
            (string-trim-right "100th" char-set:numeric)))
(test "string-replace" "bonono" (string-replace "banana" #\a #\o))
(test "string-replace validates characters eagerly" '(#t #t #t)
      (list (guard (e (#t #t)) (string-replace "" 42 #\x) #f)
            (guard (e (#t #t)) (string-replace "" #\x 42) #f)
            (guard (e (#t #t)) (string-replace "abc" #\x 42) #f)))
(test "string-slice" "é𝄞" (string-slice unicode-string 1 3))
(test "full string-slice preserves identity" '(#t #t #t #f #f #t)
      (let* ((source (string-copy "λab"))
             (view (string-slice source 1 3))
             (empty (string-copy "")))
        (list (eq? (string-slice source) source)
              (eq? (string-slice source 0 3) source)
              (eq? (string-slice view 0 2) view)
              (eq? (string-slice source 1 3) source)
              (eq? (substring source 0 3) source)
              (eq? (string-slice empty 0 0) empty))))
(test "full-range string utilities preserve identity" '(#t #f #t)
      (let ((source (string-copy "abc")))
        (list (eq? ((string-trimmer) source) source)
              (eq? ((string-trimmer 'copy? #t) source) source)
              (eq? (car ((string-splitter 'delimiter #\,) source)) source))))

(test "string-slice shares mutable storage" '("azyde" "zyd" "azyde" "zyd")
      (let* ((original (string-copy "abcde"))
             (slice (string-slice original 1 4)))
        (string-set! slice 1 #\y)
        (let ((after-slice (list original slice)))
          (string-set! original 1 #\z)
          (list (car after-slice) (cadr after-slice)
                original slice))))
(test "string-slice fill shares mutable storage" '("aXXde" "XX")
      (let* ((original (string-copy "abcde"))
             (slice (string-slice original 1 3)))
        (string-fill! slice #\X)
        (list original slice)))
(test "string-fill! translates partial nested view ranges to the parent"
      '("aé𝄞𝄞z" "é𝄞𝄞" "𝄞𝄞" "𝄞z" #t)
      (let* ((original (string-copy "aéλ雪z"))
             (slice (string-slice original 1 4))
             (nested (string-slice slice 1 3))
             (sibling (string-slice original 3)))
        (string-fill! nested #\x 1 1)
        (string-fill! nested #\𝄞 0 1)
        (string-fill! nested #\𝄞 1)
        (list original slice nested sibling
              (guard (e (else #t)) (string-fill! nested #\x 3 3) #f))))
(test "string-slice immutable source" #t
      (let ((slice (string-slice "abcde" 1 4)))
        (guard (e (#t #t))
          (string-set! slice 0 #\x)
          #f)))
(test "nested string-slices share storage" '("abxdef" "bxd" "xd")
      (let* ((original (string-copy "abcdef"))
             (slice (string-slice original 1 4))
             (nested (string-slice slice 1 3)))
        (string-set! nested 0 #\x)
        (list original slice nested)))
(test "string-slice handles UTF-8 re-encoding" '("ax𝄞z" "x𝄞")
      (let* ((original (string-copy "aé𝄞z"))
             (slice (string-slice original 1 3)))
        (string-set! slice 0 #\x)
        (list original slice)))
(test "deep string-slices retain shared Unicode storage"
      '("Xd" "aéXYef" "aéλλef" "λλ" "éλλe")
      (let* ((original (string-copy "aé𝄞def"))
             (sibling (string-slice original 1 5))
             (nested (let loop ((i 1100) (slice sibling))
                       (if (= i 0)
                           (string-slice slice 1 3)
                           (loop (- i 1) (string-slice slice))))))
        (string-set! original 2 #\X)
        (let ((after-parent-write (string-copy nested)))
          (string-set! nested 1 #\Y)
          (let ((after-slice-write (string-copy original)))
            (string-fill! nested #\λ)
            (list after-parent-write after-slice-write
                  original nested sibling)))))
(test "string-slice retains parent through GC" "bcde"
      (let ((slice (let ((original (string-copy "abcdef")))
                     (string-slice original 1 5))))
        (do ((i 0 (+ i 1)))
            ((= i 10000) slice)
          (make-vector 10 i))))
(test "string-slice parent survives allocation at creation" "zcde"
      (let ((original (string-copy "abcdef")))
        (do ((i 0 (+ i 1)))
            ((= i 10000)
             (let ((slice (string-slice original 1 5)))
               (string-set! original 1 #\z)
               slice))
          (make-vector 10 i))))

;;; ============================================================================
;;; gc-flip
;;; ============================================================================
;; PGCFLIP was absent from apply_primitive_argv's dispatch, so gc-flip was dead
;; in the default bytecode VM ("unknown primitive: 66") while working under
;; --interpreter, which intercepts it earlier. Nothing covered it. These run in
;; both modes, so they pin the two engines together.
(test "gc-flip returns true" #t (gc-flip))
(test "gc-flip rejects arguments" #t
      (guard (e (#t #t)) (gc-flip 1) #f))
(test "values survive an explicit gc-flip" '(1 2 3)
      (let ((live (list 1 2 3)))
        (gc-flip)
        live))
(test "gc-flip reclaims and leaves the heap usable" 4950
      (begin
        (do ((i 0 (+ i 1))) ((= i 200)) (make-vector 50 i))
        (gc-flip)
        (let loop ((i 0) (acc 0))
          (if (= i 100) acc (loop (+ i 1) (+ acc i))))))

;;; ============================================================================
;;; Stdlib regressions
;;; ============================================================================

(section "Stdlib regressions")

;; guard follows the R7RS 7.3 reference expansion.
(test "guard supports => clauses" 42
      (guard (e ((assq 'a e) => cdr) ((assq 'b e)))
        (raise (list (cons 'a 42)))))
(test "guard test-only clause returns the test value" '(b . 23)
      (guard (e ((assq 'a e) => cdr) ((assq 'b e)))
        (raise (list (cons 'b 23)))))
(test "guard re-raises with raise-continuable when no clause matches" 43
      (with-exception-handler
        (lambda (e) 42)
        (lambda ()
          (+ 1 (guard (e (#f 'no)) (raise-continuable 'oops))))))
(test "guard clauses run after unwinding to the guard" '(in out handler)
      (let ((log '()))
        (guard (e (#t (set! log (cons 'handler log))))
          (dynamic-wind
            (lambda () (set! log (cons 'in log)))
            (lambda () (raise 'x))
            (lambda () (set! log (cons 'out log)))))
        (reverse log)))
(test "guard clauses see the guard's parameterization" 1
      (let ((p (make-parameter 1)))
        (guard (e (#t (p)))
          (parameterize ((p 2)) (raise 'x)))))
(test "guard passes multiple body values through" '(1 2)
      (call-with-values (lambda () (guard (e (#t 0)) (values 1 2))) list))
(test "unmatched guard re-raise reaches the enclosing guard" '(outer sym)
      (guard (e ((symbol? e) (list 'outer e)))
        (guard (e ((string? e) 'inner))
          (raise 'sym))))

;; Bytevector output ports validate their state in O(1); this used to walk
;; every chunk on each write, so 2500 write-u8 calls took about 9 seconds.
(test "bytevector output port handles many single-byte writes" '(10000 255 15)
      (let ((port (open-output-bytevector)))
        (do ((i 0 (+ i 1))) ((= i 10000))
          (write-u8 (modulo i 256) port))
        (let ((bv (get-output-bytevector port)))
          (list (bytevector-length bv)
                (bytevector-u8-ref bv 255)
                (bytevector-u8-ref bv 9999)))))

;; Set operations on finite character sets stay range-based instead of
;; becoming predicates that every enumeration scans over all of Unicode.
(test "char-set-union of finite sets is finite" '(2 ((97 . 99)))
      (let ((set (char-set-union (char-set #\a) (char-set #\b #\a))))
        (list (char-set-size set) (char-set->code-points set))))
(test "char-set-intersection with a finite argument" '((15 . 20))
      (char-set->code-points
       (char-set-intersection (char-set (cons 10 20)) (char-set (cons 15 30) 40))))
(test "char-set-intersection mixing finite and predicate sets" '(#\a #\z)
      (char-set->list
       (char-set-intersection (string->char-set "abcxyz1")
                              char-set:alphabetic
                              (char-set #\a #\z #\q #\1))))
(test "char-set-difference of a finite set" '((10 . 12) (13 . 15) (17 . 20))
      (char-set->code-points
       (char-set-difference (char-set (cons 10 20)) (char-set 12 (cons 15 17)))))
(test "char-set-difference of a finite set and a predicate set" '(#\a #\b)
      (char-set->list
       (char-set-difference (string->char-set "a1b2") char-set:numeric)))
(test "char-set sizes of ASCII splits" '(76 52)
      (list (char-set-size (char-set-difference char-set:ascii char-set:alphabetic))
            (char-set-size (char-set-intersection char-set:ascii char-set:alphabetic))))
(test "char-set with a base set stays finite" '(#\a #\x #\y)
      (char-set->list (list->char-set (list #\x #\y) (char-set #\a))))

;; append! remembers the last pair instead of rescanning the result.
(test "append-map! over many singleton lists" 20000
      (length (append-map! list (iota 20000))))
(test "append! edge cases"
      '((1 2 3 . 4) () 5
        "The object 5, passed as an argument to append!, is not the correct type."
        (1 3) (1))
      (list (append! (list 1 2) '() (list 3) 4)
            (append!)
            (append! '() 5)
            (guard (e (#t (condition/report-string e)))
              (append! (list 1) 5 (list 2)))
            (append! (cons 1 2) (list 3))
            (append! (list 1) '() '())))
(test "append! shares an arbitrary final argument" '(#t #t #t #t)
      (let* ((cycle (circular-list 'a 'b))
             (prefix (list 'x))
             (self (list 1 2)))
        (list (eq? (append! cycle) cycle)
              (eq? (append! '() cycle) cycle)
              (and (eq? (append! prefix cycle) prefix)
                   (eq? (cdr prefix) cycle))
              (and (eq? (append! self self) self)
                   (eq? (cddr self) self)))))
(test "append! replaces a dotted tail with the empty list" '((1) (1))
      (list (append! (cons 1 'tail) '())
            (append! (cons 1 'tail) '() '())))
(test "append! rejects a non-list before its last argument, as MIT does"
      "The object ignored, passed as an argument to append!, is not the correct type."
      (guard (e (#t (condition/report-string e)))
        (append! (list 1) 'ignored '())))

;; digit-value agrees with char-numeric? (Unicode Nd digits).
(test "digit-value on Unicode digit blocks" '(#f 0 9 1 1 3 9 5 #f)
      (map digit-value
           (list (integer->char #x1A10) (integer->char #x1D7D8)
                 (integer->char #x1D7FF) (integer->char #x0DE7)
                 (integer->char #x1091) (integer->char #x104A3)
                 (integer->char #x16B59) #\5 #\a)))
(test "digit-value is consistent with char-numeric? through U+1FFFF" 0
      (let loop ((n 0) (bad 0))
        (if (> n #x1FFFF)
            bad
            (loop (+ n 1)
                  (if (and (>= n #xD800) (<= n #xDFFF))
                      bad
                      (let* ((c (integer->char n)) (dv (digit-value c)))
                        (if (eq? (char-numeric? c) (and dv (<= 0 dv 9) #t))
                            bad
                            (+ bad 1))))))))
(test "char->digit on a double-struck digit" 0
      (char->digit (integer->char #x1D7D8) 10))
(test "digit->char uses lower-case letters like MIT" '(#\0 #\9 #\a #\z)
      (map (lambda (d) (digit->char d 36)) '(0 9 10 35)))

;; MIT joiner semantics: prefix and suffix wrap each joined element.
(test "string-joiner applies the suffix to each element" "a., b."
      ((string-joiner 'infix ", " 'suffix ".") "a" "b"))
(test "string-joiner* wraps each element" "[a] [b] [c]"
      ((string-joiner* 'prefix "[" 'suffix "]" 'infix " ") '("a" "b" "c")))
(test "string-joiner* with no strings" ""
      ((string-joiner* 'prefix "[" 'suffix "]") '()))

;; list-index accepts several lists (SRFI-1).
(test "list-index over several lists" '(1 #f 3)
      (list (list-index = '(1 2 3) '(3 2 1))
            (list-index < '(3 2 1) '(1 1))
            (list-index even? '(1 3 5 6))))

;; SRFI-1 fixes the argument order of the element-equality procedure.
(define (%calls-in-order? run)
  ; RUN receives a recording equality on integers; every call must be
  ; (= x y) with x from the earlier list or the earlier list position.
  (let ((calls '()))
    (run (lambda (a b) (set! calls (cons (list a b) calls)) (= a b)))
    (and (pair? calls)
         (every (lambda (call) (< (car call) (cadr call))) calls))))
(test "lset and delete-duplicates equality argument order" '(#t #t #t #t #t #t)
      (list (%calls-in-order? (lambda (= ) (lset-intersection = '(1 2) '(3 4))))
            (%calls-in-order? (lambda (= ) (lset-difference = '(1 2) '(3 4))))
            (%calls-in-order? (lambda (= ) (lset<= = '(1) '(2 3))))
            (%calls-in-order? (lambda (= ) (lset= = '(1) '(2))))
            (%calls-in-order? (lambda (= ) (lset-adjoin = '(1 2) 3)))
            (%calls-in-order? (lambda (= ) (delete-duplicates '(1 2 3) =)))))
(test "delete-duplicates with an asymmetric predicate" '(1)
      (delete-duplicates '(1 2 3 4) <))
(test "lset results are unchanged" '((a e) (b c d) #t #t)
      (list (lset-intersection eq? '(a b c d e) '(a e i o u))
            (lset-difference eq? '(a b c d e) '(a e i o u))
            (lset<= eq? '(a) '(a b a) '(a b c c))
            (lset= eq? '(b e a) '(a e b) '(e e b a))))

;; string->vector and vector->string are linear and keep ranges.
(test "string->vector and vector->string ranges" '(#(#\b #\c) "bc" "zb")
      (list (string->vector "abcde" 1 3)
            (vector->string (vector #\a #\b #\c) 1)
            (let ((s (vector->string (vector #\a #\b))))
              (string-set! s 0 #\z)
              s)))
(test "string->vector and vector->string on long inputs" '(40000 40000)
      (list (vector-length (string->vector (make-string 40000 #\a)))
            (string-length (vector->string (make-vector 40000 #\a)))))

;; Single-list right folds run in constant stack depth (the recursive
;; versions overflowed the VM stack near 350k elements).
(test "fold-right over a long list" 400000
      (length (fold-right cons '() (iota 400000))))
(test "reduce-right over a long list" 79999800000
      (reduce-right + 0 (iota 400000)))
(test "pair-fold-right over a long list" 400000
      (length (pair-fold-right (lambda (p acc) (cons (car p) acc)) '()
                               (iota 400000))))
(test "single-list right folds keep their call order" '((1 (2 (3 z))) (1 (2 3)) ((a b c) (b c) (c) . z))
      (list (fold-right list 'z '(1 2 3))
            (reduce-right list 0 '(1 2 3))
            (pair-fold-right cons 'z '(a b c))))
(test "single-list folds reject improper lists" '(#t #t #t #t)
      (list (guard (e (#t #t)) (fold-right cons '() '(1 2 . 3)) #f)
            (guard (e (#t #t)) (fold cons '() '(1 2 . 3)) #f)
            (guard (e (#t #t)) (count even? '(2 . 3)) #f)
            (guard (e (#t #t)) (fold-right cons '() (circular-list 1)) #f)))
(test "single-list fold and count fast paths" '((3 2 1) 2 0)
      (list (fold cons '() '(1 2 3))
            (count even? '(1 2 3 4))
            (count even? '())))

;; hash-table-ref accepts an optional success procedure (SRFI-125, MIT).
(test "hash-table-ref fail and succeed procedures" '(10 fail 1 #t)
      (let ((table (make-equal-hash-table)))
        (hash-table-set! table 'a 1)
        (list (hash-table-ref table 'a (lambda () 'fail) (lambda (v) (* v 10)))
              (hash-table-ref table 'b (lambda () 'fail) (lambda (v) (* v 10)))
              (hash-table-ref table 'a)
              (guard (e (#t #t)) (hash-table-ref table 'b) #f))))

;; Port redirections restore the port that was current when the extent was
;; (re)entered, not the one current at the original call.
(test "with-output-to-string restores the port current at re-entry" #t
      (let ((a (open-output-string))
            (b (open-output-string))
            (orig (current-output-port))
            (k #f)
            (entries 0))
        (set-current-output-port! a)
        (with-output-to-string
          (lambda ()
            (call-with-current-continuation (lambda (c) (set! k c)))
            (set! entries (+ entries 1))))
        (if (= entries 1)
            (begin
              (set-current-output-port! b)
              (k #f)))
        (let ((restored-b? (eq? (current-output-port) b)))
          (set-current-output-port! orig)
          restored-b?)))
(test "with-output-to-file restores the port current at re-entry" #t
      (let ((path (temporary-file-path))
            (b (open-output-string))
            (orig (current-output-port))
            (k #f)
            (entries 0))
        (with-output-to-file path
          (lambda ()
            (call-with-current-continuation (lambda (c) (set! k c)))
            (set! entries (+ entries 1))))
        (if (= entries 1)
            (begin
              (set-current-output-port! b)
              (k #f)))
        (let ((restored-b? (eq? (current-output-port) b)))
          (set-current-output-port! orig)
          (delete-file path)
          restored-b?)))

;; min/max: NaN is missing data, independent of argument order.
(test "max and min ignore NaN in every argument order"
      '(1.0 1.0 2.0 2.0 2.0 1.5 1.5 +inf.0 +inf.0 1.0 1.0 1.0 1.5 1.5 -inf.0 -inf.0)
      (list (max 1 +nan.0) (max +nan.0 1)
            (max 1 2 +nan.0) (max +nan.0 1 2) (max 1 +nan.0 2)
            (max 1.5 +nan.0) (max +nan.0 1.5)
            (max +inf.0 +nan.0) (max +nan.0 +inf.0)
            (min 1 +nan.0) (min +nan.0 1) (min 1 +nan.0 2)
            (min 1.5 +nan.0) (min +nan.0 1.5)
            (min -inf.0 +nan.0) (min +nan.0 -inf.0)))
(test "max and min of only NaN are NaN" '(#t #t #t)
      (list (nan? (max +nan.0)) (nan? (max +nan.0 +nan.0)) (nan? (min +nan.0 +nan.0))))
(test "max and min keep MIT signed-zero selection and exactness" '(#t #f #f #t 1/2 2.0 3 #t)
      (list (negative? (/ 1.0 (max 0.0 -0.0)))
            (negative? (/ 1.0 (max -0.0 0.0)))
            (negative? (/ 1.0 (min 0.0 -0.0)))
            (negative? (/ 1.0 (min -0.0 0.0)))
            (max 1/2 1/3)
            (max 1 2.0)
            (max 2 1 3)
            (guard (e (#t #t)) (max 'a 1) #f)))
(test "max over a long argument list" 99999
      (apply max (iota 100000)))

;; exact-integer-sqrt uses integer Newton iteration (bisection took over a
;; minute on (expt 10 20000)).
(test "exact-integer-sqrt small values"
      '((0 0) (1 0) (1 1) (1 2) (2 0) (3 6) (4 0) (4 1))
      (map (lambda (n) (call-with-values (lambda () (exact-integer-sqrt n)) list))
           '(0 1 2 3 4 15 16 17)))
(test "exact-integer-sqrt around 2^128"
      '((18446744073709551615 36893488147419103230)
        (18446744073709551616 0)
        (18446744073709551616 1)
        (99999999999999999999 199999999999999999998)
        (351364182882014 298878189871694))
      (map (lambda (n) (call-with-values (lambda () (exact-integer-sqrt n)) list))
           (list (- (expt 2 128) 1) (expt 2 128) (+ (expt 2 128) 1)
                 (- (expt 10 40) 1) 123456789012345678901234567890)))
(test "exact-integer-sqrt of huge values" '(#t #t #t)
      (list (call-with-values (lambda () (exact-integer-sqrt (expt 10 20000)))
              (lambda (s r) (and (= s (expt 10 10000)) (= r 0))))
            (call-with-values (lambda () (exact-integer-sqrt (- (expt 10 20000) 1)))
              (lambda (s r) (and (= s (- (expt 10 10000) 1))
                                 (= r (- (* 2 (expt 10 10000)) 2)))))
            (let ((k (+ (expt 3 30001) 7)))
              (call-with-values (lambda () (exact-integer-sqrt (- (* k k) 1)))
                (lambda (s r) (and (= s (- k 1)) (= r (* 2 (- k 1)))))))))
(test "exact-integer-sqrt rejects non-exact-nonnegative-integers" '(#t #t #t)
      (list (guard (e (#t #t)) (exact-integer-sqrt -1) #f)
            (guard (e (#t #t)) (exact-integer-sqrt 4.0) #f)
            (guard (e (#t #t)) (exact-integer-sqrt 1/2) #f)))
(test "integer-length uses a fast bit-length"
      '(0 1 8 9 0 8 9 63 128 129 66439 70000)
      (list (integer-length 0) (integer-length 1) (integer-length 255)
            (integer-length 256) (integer-length -1) (integer-length -256)
            (integer-length -257) (integer-length -9223372036854775808)
            (integer-length (- (expt 2 128)))
            (integer-length (- (+ (expt 2 128) 1)))
            (integer-length (expt 10 20000))
            (integer-length (- (expt 2 70000)))))

;; Before/after thunks run outside their own dynamic-wind frame, so escaping
;; from an after thunk does not unwind through (and re-run) that thunk.
(test "escaping from an after thunk runs it once" '(escaped 1)
      (let ((count 0))
        (let ((result
               (call-with-current-continuation
                 (lambda (outer)
                   (dynamic-wind
                     (lambda () #f)
                     (lambda () (outer 'first))
                     (lambda ()
                       (set! count (+ count 1))
                       (if (< count 5) (outer 'escaped))))))))
          (list result count))))
(test "re-entry rewinds before thunks once per entry" '(before body after before body after)
      (let ((log '()) (k #f) (n 0))
        (dynamic-wind
          (lambda () (set! log (cons 'before log)))
          (lambda ()
            (call-with-current-continuation (lambda (c) (set! k c)))
            (set! log (cons 'body log)))
          (lambda () (set! log (cons 'after log))))
        (set! n (+ n 1))
        (if (< n 2) (k #f))
        (reverse log)))

;; An empty parameterize still has a body: definitions stay local.
(parameterize () (define %stdlib-regression-parameterize-leak 1) 'ignored)
(test "parameterize () does not leak body definitions" 'undefined
      (guard (e (#t 'undefined)) %stdlib-regression-parameterize-leak))
(test "parameterize () body allows internal definitions" 20
      (parameterize () (define a 2) (* a 10)))

;;; ============================================================================
;;; Runtime regressions
;;; ============================================================================

(section "Runtime regressions")

;; #t and #f used to share atom ids with the symbols true and false.
(test "#t is not a symbol" #f (symbol? #t))
(test "'true is not #t" #f (eq? 'true #t))
(test "'false is not #f" #f (eqv? 'false #f))
(test "true, false and t are MIT-style variables" '(#t #f #t) (list true false t))
(test "case does not match 'true against #t" 'no (case 'true ((#t) 'hit) (else 'no)))
(test "memq #t skips the symbol true" #f (memq #t '(a true b)))
(test "equal? distinguishes (true) from (#t)" #f (equal? '(true) '(#t)))
(test "symbol->string rejects booleans" 'error (guard (e (#t 'error)) (symbol->string #f)))
(define-syntax %reg-true-pattern (syntax-rules () ((_ true) (list true #t))))
(test "a pattern variable named true leaves #t alone" '(5 #t) (%reg-true-pattern 5))
(test "string->symbol \"#t\" makes a symbol, not a boolean" '(#t #f)
      (let ((s (string->symbol "#t"))) (list (symbol? s) (eq? s #t))))

;; VM closures used to be pairs whose car was a code marker.
(define (%reg-closure x) (+ x 1))
(test "procedures are not pairs or lists" '(#f #f #t)
      (list (pair? %reg-closure) (list? %reg-closure) (procedure? %reg-closure)))
(test "pair? through apply on a procedure" #f (apply pair? (list %reg-closure)))
(test "car rejects a procedure" 'error (guard (e (#t 'error)) (car %reg-closure)))
(test "equal? on distinct closures of one lambda" #f
      (let ((mk (lambda (n) (lambda () n)))) (equal? (mk 1) (mk 1))))
(test "tree walk over a list holding a procedure terminates" 3
      (let count ((x (list 1 2 %reg-closure)))
        (cond ((pair? x) (+ (count (car x)) (count (cdr x))))
              ((null? x) 0)
              (else 1))))

;; Numbers
(test "modulo with an inexact integer operand" 4.0
      (let ((f (lambda (a b) (modulo a b)))) (f 1e10 7.0)))
(test "+ keeps negative zero" '(-0.0 -0.0) (list (+ -0.0) (+ -0.0 -0.0)))
(test "large inexact integers keep their decimal point" "9007199254740992.0"
      (number->string 9007199254740992.0))
(test "inexact integers round-trip as inexact" #f
      (exact? (string->number (number->string (exact->inexact 1234567890123457)))))
(test "two-argument log" '(3.0 2.0) (list (log 8 2) (log 100 10)))
(test "log of a bignum beyond the double range is finite" #t
      (let ((l (log (expt 10 400)))) (< 921 l 922)))
(test "expt of -1 to an odd bignum is exact -1" -1 (expt -1 (+ 1 (expt 10 30))))
(test "expt of 1 to a bignum stays exact" 1 (expt 1 (expt 10 30)))
(test "expt of an exact base to a huge exponent is an error" 'error
      (guard (e (#t 'error)) (expt 2 (expt 10 30))))
(test "expt of a huge exact base to a fractional power" 1e200 (expt (expt 10 400) 0.5))
(test "arithmetic-shift of zero by a huge count" 0 (arithmetic-shift 0 (expt 2 70)))

;; Strings and ports
(test "string input port follows mutation of its source" '(#\a #\x3BB #\a)
      (let* ((s (make-string 5 #\a)) (q (open-input-string s)))
        (let* ((a (read-char q))
               (b (begin (string-set! s 1 (integer->char #x3BB)) (read-char q)))
               (c (read-char q)))
          (list a b c))))
(test "reading a long string port is linear" 40000
      (let ((p (open-input-string (make-string 40000 #\a))))
        (let loop ((n 0)) (if (eof-object? (read-char p)) n (loop (+ n 1))))))
(test "displaying #\\null to a string port raises" 'error
      (guard (e (#t 'error)) (display (list #\a (integer->char 0)) (open-output-string))))
(test "textual file ports carry U+0000" '(#\a 0 #\b)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (p) (write-char #\a p) (write-char (integer->char 0) p) (write-char #\b p)))
        (let ((r (call-with-input-file path
                   (lambda (p)
                     (let* ((a (read-char p)) (z (read-char p)) (b (read-char p)))
                       (list a (char->integer z) b))))))
          (delete-file path)
          r)))
(test "char-upper-case? uses the Uppercase property" '(#t #t)
      (list (char-upper-case? (integer->char #x24B6)) (char-upper-case? (integer->char #x2160))))
(test "char-lower-case? uses the Lowercase property" '(#t #t)
      (list (char-lower-case? (integer->char #xAA)) (char-lower-case? (integer->char #x2B0))))

;; Condition kinds and environments
(test "file-error? on a failed open" #t
      (guard (e ((file-error? e) #t) (#t #f)) (open-input-file "/nonexistent/vesper-regression")))
(test "read-error? on malformed input" #t
      (guard (e ((read-error? e) #t) (#t #f)) (read (open-input-string "(1 2"))))
(test "ordinary errors are neither file nor read errors" '(#f #f)
      (guard (e (#t (list (file-error? e) (read-error? e)))) (car 1)))
(test "environment binds an import under every name" '(1 3 9)
      (eval '(list (first '(1 2)) (car '(3)) (square 3))
            (environment '(rename (scheme base) (car first)) '(scheme base))))
(test "null-environment has derived syntax" 'a
      (eval '(case 1 ((1) 'a) (else 'b)) (null-environment 5)))
(test "null-environment has no procedures" 'unbound
      (guard (e (#t 'unbound)) (eval '(car '(1)) (null-environment 5))))
;; string-length/string-ref cache each buffer's character count (and an
;; all-ASCII flag) and the last non-ASCII index lookup. Mutation installs a
;; new buffer, so the cache must never show stale contents.
(test "string-ref and string-length follow mutation" '(4 #\a 4 #\x3BB #\a #\a error 4 #\b)
      (let ((s (make-string 4 #\a)))
        (let* ((a (string-length s)) (b (string-ref s 3)))
          (string-set! s 1 (integer->char #x3BB))
          (let* ((c (string-length s)) (d (string-ref s 1)) (e (string-ref s 2))
                 (f (string-ref s 3))
                 (g (guard (x (#t 'error)) (string-ref s 4))))
            (string-set! s 1 #\b)
            (list a b c d e f g (string-length s) (string-ref s 1))))))
(test "non-ASCII string-ref in any order" '(#\c #\x3BB #\x1F600 #\a #\b #\c 5)
      (let ((u (string #\x3BB #\a #\x1F600 #\b #\c)))
        (list (string-ref u 4) (string-ref u 0) (string-ref u 2) (string-ref u 1)
              (string-ref u 3) (string-ref u 4) (string-length u))))
(test "substring of a mutated string keeps its own contents" '("world" 5 #\w #\x3A9)
      (let* ((p (string-copy "hello world")) (v (substring p 6 11)))
        (string-set! p 6 (integer->char #x3A9))
        (list v (string-length v) (string-ref v 0) (string-ref p 6))))
(test "scanning a long string with string-ref is linear" 19400000
      (let* ((s (make-string 200000 #\a)) (n (string-length s)))
        (let loop ((i 0) (acc 0))
          (if (= i n) acc (loop (+ i 1) (+ acc (char->integer (string-ref s i))))))))
(test "scanning a long non-ASCII string with string-ref is linear" 95500000
      (let* ((s (make-string 100000 (integer->char #x3BB))) (n (string-length s)))
        (let loop ((i 0) (acc 0))
          (if (= i n) acc (loop (+ i 1) (+ acc (char->integer (string-ref s i))))))))
(test "backward non-ASCII scans cross UTF-8 character boundaries"
      #t
      (let* ((n 10000)
             (s (string-append (make-string n #\a) (make-string n #\x3BB)
                               (make-string n #\x96EA) (make-string n #\x1F600)))
             (chars (vector #\a #\x3BB #\x96EA #\x1F600)))
        ;; An empty slice at the end can leave the cursor past the last byte.
        (substring s (* 4 n) (* 4 n))
        (let loop ((i (- (* 4 n) 1)))
          (or (< i 0)
              (and (char=? (string-ref s i) (vector-ref chars (quotient i n)))
                   (loop (- i 1)))))))
(test "UTF-8 string endpoints support slicing and reject element access"
      '("𝄞λ" "" #\λ #t)
      (let ((s (string-append (make-string 10000 #\x96EA) "𝄞λ")))
        (list (substring s 10000 10002)
              (substring s 10002 10002)
              (string-ref s 10001)
              (guard (e (#t #t)) (string-ref s 10002) #f))))
(test "interleaved scans of two non-ASCII strings"
      '(6473350000 #\x1F600 #\x3BB #\x1F600)
      (let* ((n 50000)
             (left (make-string n #\x3BB))
             (right (make-string n #\x1F600))
             (sum (let loop ((i 0) (acc 0))
                    (if (= i n)
                        acc
                        (loop (+ i 1)
                              (+ acc (char->integer (string-ref left i))
                                     (char->integer (string-ref right i))))))))
        (string-set! left 0 #\x1F600)
        (list sum (string-ref left 0) (string-ref left (- n 1))
                  (string-ref right (- n 1)))))
(test "with-output-to-string is a procedure taking a thunk" '(#t "hi1")
      (list (procedure? with-output-to-string)
            (with-output-to-string (lambda () (display "hi") (write 1)))))
(test "with-input-from-string calls a thunk and returns its value" '(42 (#\a #\b))
      (list (with-input-from-string "42 43" read)
            (with-input-from-string "ab" (lambda () (let ((x (read-char))) (list x (read-char)))))))
(test "with-output-to-string works through map" '("1" "2")
      (map with-output-to-string (list (lambda () (display 1)) (lambda () (display 2)))))
(test "complex numbers print like MIT Scheme" '("+i" "-i" "+2i" "1-i" "+1/2i" "3-2i" "1.5+1.0i")
      (map number->string
           (list (make-rectangular 0 1) (make-rectangular 0 -1) (sqrt -4)
                 (make-rectangular 1 -1) (make-rectangular 0 1/2)
                 (make-rectangular 3 -2) (make-rectangular 1.5 1.))))
(test "write of a pure imaginary matches number->string" "(+i -2i)"
      (call-with-output-string
        (lambda (p) (write (list (make-rectangular 0 1) (make-rectangular 0 -2)) p))))
(define (%reg-qq-tail g) `(,(g) 1))
(define (%reg-qq-tail-vec g) `#(0 ,(g)))
(define (%reg-qq-tail-apply) `(,(apply max '(1 2))))
(test "quasiquote in tail position builds its template" '((5 1) #(0 5) (2))
      (list (%reg-qq-tail (lambda () 5)) (%reg-qq-tail-vec (lambda () 5))
            (%reg-qq-tail-apply)))
(test "quasiquote transforms a vector in a dotted tail" '((a . #(5)) (a . #(1 5 5)))
      (let ((y 5)) (list `(a . #(,y)) `(a . #(1 ,@(list y y))))))

;; Interpreter
(define-syntax %reg-foo (syntax-rules () ((_) 'macro)))
(test "letrec body defines shadow a global macro" 'proc
  (letrec ((z 1)) (define (bar) (%reg-foo)) (define (%reg-foo) 'proc) (bar)))
(test "empty letrec body defines shadow a global macro" 'proc
  (letrec () (define (bar) (%reg-foo)) (define (%reg-foo) 'proc) (bar)))
(test "letrec re-entry restores earlier bindings" '(11 12 200 4)
  (let ((k #f) (n 0))
    (let ((r (letrec ((a 1) (b 2) (c (call/cc (lambda (c) (set! k c) 3))) (d 4))
               (set! a (+ a 10)) (set! b (+ b 10)) (list a b c d))))
      (set! n (+ n 1))
      (if (< n 3) (k (* n 100)) r))))
(test "letrec with four bindings keeps each in its slot" '(1 2 3 4)
  (letrec ((a 1) (b 2) (c 3) (d 4)) (list a b c d)))
(test "letrec body mixes defines and expressions" 6
  (letrec ((z 1)) (define a 5) (set! a (+ a 0)) (define b (+ a z)) b))
(test "a nested thunk keeps its internal syntax private"
      '(inner outer)
      (let-syntax ((local-name (syntax-rules () ((_) 'outer))))
        (define (make-thunk)
          (lambda ()
            (define-syntax local-name (syntax-rules () ((_) 'inner)))
            (local-name)))
        (list ((make-thunk)) (local-name))))
(test "a thunk may call a shadowed lambda"
      '(7 (called 5 6))
      (list (let ((lambda +))
              (define (f) (lambda 3 4))
              (f))
            (let-syntax ((lambda (syntax-rules ()
                                   ((_ a b) (list 'called a b)))))
              (define (f) (lambda 5 6))
              (f))))
(test "shadowed keyword head is applied" 6 ((lambda (if) (if 1 2 3)) +))
(test "letrec-bound keyword head is applied" 42 (letrec ((or (lambda (a b) (* a b)))) (or 6 7)))

;; Reader and writer
(test "reader: labeled #t is a boolean" '(#t #t) (map boolean? (read (open-input-string "(#0=#t #0#)"))))
(test "reader: labeled #f is false" 'no (if (read (open-input-string "#0=#f")) 'yes 'no))
(test "reader: labeled booleans in source" '(#t #f) (list (boolean? '#0=#t) (if '#1=#f #t #f)))
(test "write: no labels for acyclic sharing" "((1 2) (1 2))" (let ((x (list 1 2))) (call-with-output-string (lambda (p) (write (list x x) p)))))
(test "display: no labels for acyclic sharing" "((1 2) (1 2))" (let ((x (list 1 2))) (call-with-output-string (lambda (p) (display (list x x) p)))))
(test "write: labels a cycle" "#0=(1 2 . #0#)" (let ((c (list 1 2))) (set-cdr! (cdr c) c) (call-with-output-string (lambda (p) (write c p)))))
(test "write: labels only the cycle" "((1 . #0=(2 3 . #0#)) (1 . #0#))" (let ((d (list 1 2 3))) (set-cdr! (cddr d) (cdr d)) (call-with-output-string (lambda (p) (write (list d d) p)))))
(test "display: symbols are not escaped" "Hello World" (call-with-output-string (lambda (p) (display (string->symbol "Hello World") p))))
(test "single ASCII character symbols round-trip through write and read"
      #t
      (let loop ((code 1))
        (or (= code 128)
            (let* ((symbol (string->symbol (string (integer->char code))))
                   (written (write-to-string symbol)))
              (and (guard (e (#t #f))
                     (eq? symbol (read (open-input-string written))))
                   (loop (+ code 1)))))))
(test "display: odd symbols in a list" "(ABC  1)" (call-with-output-string (lambda (p) (display (list (string->symbol "ABC") (string->symbol "") (string->symbol "1")) p))))
(test "write: symbols still escaped" "|Hello World|" (call-with-output-string (lambda (p) (write (string->symbol "Hello World") p))))
(test "format ~a: symbol unescaped" "Foo" (format #f "~a" (string->symbol "Foo")))
(test "reader: identifier ending in dot" 2 (length (read (open-input-string "(-a. b)"))))
(test "reader: -a. round-trips" #t (let ((s (string->symbol "-a."))) (eq? s (read (open-input-string (call-with-output-string (lambda (p) (write s p))))))))
(test "reader: +. is a symbol" #t (symbol? (read (open-input-string "+."))))
(test "reader: 5. is inexact 5" 5.0 (read (open-input-string "5.")))
(test "reader: ...x is one identifier" "...x" (symbol->string (read (open-input-string "...x"))))
(test "reader: 1/-2 is a symbol" #t (symbol? (read (open-input-string "1/-2"))))
(test "reader rejects zero denominators with placeholders" 'error
      (guard (e (#t 'error)) (read (open-input-string "1#/0#"))))
(test "reader: 1/0 is an error" 'error (guard (e (#t 'error)) (read (open-input-string "1/0"))))
(test "string->number: 1i needs a sign" #f (string->number "1i"))
(test "string->number: 1/2i needs a sign" #f (string->number "1/2i"))
(test "string->number: +1i" (make-rectangular 0 1) (string->number "+1i"))
(test "reader: |\\x0;| reports its own error" "invalid string character scalar value" (guard (e ((error-object? e) (error-object-message e))) (read (open-input-string "|a\\x0;b|"))))
(test "reader: vertical line is a delimiter" '(a b c) (let ((p (open-input-string "a|b|c"))) (let* ((x (read p)) (y (read p)) (z (read p))) (list x y z))))
(test "string->number: radix 3" 3 (string->number "10" 3))
(test "string->number: radix 36" -1295 (string->number "-zz" 36))
(test "string->number: radix 7 rational" 5/7 (string->number "5/10" 7))
(test "string->number: prefix overrides radix" 16 (string->number "#x10" 3))
(test "string->number: bad digit for radix" #f (string->number "3" 3))
(test "string->number: radix 36 round trip" 123456789 (string->number (number->string 123456789 36) 36))
(test "complex numbers round-trip in every supported radix" #t
      (let ((numbers (list 30-2i 1/2+3/4i -15/8-9/2i
                           +i -i +18i -18i +18/7i
                           123456789012345678901234567890/77+987654321987654321/13i)))
        (let loop ((radix 2))
          (or (> radix 36)
              (and (every (lambda (z)
                            (let ((parsed (string->number (number->string z radix)
                                                          radix)))
                              (and parsed (= parsed z))))
                          numbers)
                   (loop (+ radix 1)))))))
(test "radix digits named i remain integers without a component separator"
      '(18 -18 1/18 1 18 #t #t #t #f "0+i" "0+ii")
      (list (string->number "+i" 36) (string->number "-i" 36)
            (string->number "1/i" 36)
            (imag-part (string->number "0+i" 36))
            (imag-part (string->number "0+ii" 36))
            (= (string->number "i+ii" 36) 18+18i)
            (= (string->number "+i" 18) +i)
            (= (string->number "1e-2i" 15) 29-2i)
            (string->number "1@-1i" 36)
            (number->string +i 36) (number->string +18i 36)))
(test "string->number: #e polar is exact" #t (exact? (string->number "#e1e2@1")))
(test "string->number: #e polar, zero angle" 2 (string->number "#e2@0"))
(test "reader: many datum labels" #t (let* ((items (let loop ((i 0) (acc '())) (if (= i 3000) acc (loop (+ i 1) (cons (list i) acc))))) (data (append items items))) (equal? data (read (open-input-string (call-with-output-string (lambda (p) (write-shared data p))))))))
(test "reader: chained labels share" #t (let ((x (read (open-input-string "#0=#1=(#0# #1#)")))) (and (eq? (car x) x) (eq? (cadr x) x))))
(test "reader: large label number" #t (let ((x (read (open-input-string "(#300000=(a) #300000#)")))) (eq? (car x) (cadr x))))
(test "write: too-deep data raises" (quote raised) (guard (e (#t (quote raised))) (let loop ((i 0) (x (quote ()))) (if (< i 20000) (loop (+ i 1) (list x)) (begin (call-with-output-string (lambda (p) (write x p))) (quote returned))))))

;; Compiler and VM
;; B2: closures made by (define (g) ...) inside a letrec body see stack-local params
(define (reg-count-up n) (letrec ((start 0)) (define (step i) (if (< i n) (step (+ i 1)) i)) (step start)))
(test "letrec-body define closure sees parameter" 5 (reg-count-up 5))
(define reg-a 'global-a)
(define (reg-f4 reg-a) (letrec ((b 1)) (define (g) reg-a) (g)))
(test "letrec-body define closure does not see global" 44 (reg-f4 44))
;; B8: letrec / internal define shadowing a stack-local parameter
(define (reg-sh1 a) (letrec ((a 5)) a))
(test "letrec binding shadows parameter" 5 (reg-sh1 1))
(define (reg-sh2 a) (letrec ((b 2)) (define a 7) a))
(test "internal define in letrec body shadows parameter" 7 (reg-sh2 1))
(define (reg-sh3 a) (letrec ((a (lambda () 9))) (a)))
(test "letrec-bound procedure shadows parameter" 9 (reg-sh3 1))
(define (reg-sh4 a) (letrec ((a 1)) (set! a 2) a))
(test "set! of shadowing letrec binding" 2 (reg-sh4 0))
(define (reg-sh5 a) (letrec ((b 1)) (set! a 3)) a)
(test "set! of unshadowed parameter inside letrec" 3 (reg-sh5 0))
;; B3: macro-produced definitions stay local to the procedure
(define (reg-sum3 a) (define-values (x) (values 10)) (set! x (+ x a)) (if (> a 0) (+ (reg-sum3 (- a 1)) x) 0))
(test "define-values in recursive procedure is per-activation" 23 (reg-sum3 2))
(define-syntax reg-def2 (syntax-rules () ((_ n v) (define n v))))
(define (reg-h2 a) (reg-def2 reg-z 10) (+ a reg-z))
(test "macro-generated define works" 11 (reg-h2 1))
(test "macro-generated define does not leak" 'not-leaked (guard (e (#t 'not-leaked)) reg-z))
(define (reg-g5 a) (define-record-type reg-pt (reg-mk u) reg-pt? (u reg-pt-u)) (reg-pt-u (reg-mk a)))
(test "define-record-type inside procedure" 5 (reg-g5 5))
(test "define-record-type inside procedure does not leak" 'not-leaked (guard (e (#t 'not-leaked)) reg-mk))
;; B4: apply and call-with-values are proper tail calls
(define (reg-apply-loop n) (if (= n 0) 'done (apply reg-apply-loop (list (- n 1)))))
(test "apply in tail position does not grow the stack" 'done (reg-apply-loop 1100000))
(define (reg-cwv-loop n) (if (= n 0) 'done (call-with-values (lambda () (- n 1)) reg-cwv-loop)))
(test "call-with-values consumer is a tail call" 'done (reg-cwv-loop 600000))
(define (reg-values-loop n) (if (= n 0) 'done (call-with-values (lambda () (values (- n 1) 2)) (lambda (a b) (reg-values-loop a)))))
(test "call-with-values with two values in a loop" 'done (reg-values-loop 600000))
(test "call-with-values result in non-tail position" 3 (+ 1 (call-with-values (lambda () 2) (lambda (x) x))))
(define (reg-cwv-list a b) (list a (call-with-values (lambda () (values a b)) list) b))
(test "call-with-values keeps caller stack intact" '(1 (1 2) 2) (reg-cwv-list 1 2))
;; B5: first-class call-with-values
(test "call-with-values as a first-class value" '(1 2) (let ((cwv call-with-values)) (cwv (lambda () (values 1 2)) list)))
(test "map over call-with-values" '(3) (map call-with-values (list (lambda () (values 1 2))) (list +)))
(test "apply call-with-values" '(3 4) (apply call-with-values (list (lambda () (values 3 4)) list)))
;; B7: vector quasiquote with unquote-splicing
(test "vector quasiquote splicing (R7RS 4.2.8)" '#(10 5 2 4 3 8) `#(10 5 ,(sqrt 4) ,@(map sqrt '(16 9)) 8))
(test "vector quasiquote splicing empty" '#(start end) (let ((l '())) `#(start ,@l end)))
(test "vector quasiquote splice preserves literal keyword elements"
      '#(1 2 unquote x)
      (let ((x 99)) `#(,@'(1) ,@(list 2) unquote x)))
(test "nested vector quasiquote keeps inner splice" '(1 #(x 2 3) (quasiquote #((unquote-splicing (list 4))))) `(1 #(x ,@(list 2 3)) `#(,@(list 4))))
(test "macro expansion of deeply nested quasiquote vectors"
      #t
      (let ((nest (lambda (leaf)
                    (let loop ((depth 24) (value leaf))
                      (if (= depth 0)
                          value
                          (loop (- depth 1) (vector 'before value 'after)))))))
        (equal? (eval
                 (list 'let-syntax
                       (list (list 'm
                                   (list 'syntax-rules '()
                                         (list '(m arg)
                                               (list 'quasiquote
                                                     (nest '(unquote (+ 42 arg))))))))
                       '(m 1))
                 (interaction-environment))
                (nest 43))))
(define (forms->temp-file forms)
  (let ((path (temporary-file-path)))
    (call-with-output-file path
      (lambda (p) (for-each (lambda (f) (write f p) (newline p)) forms)))
    path))
(define load-escape-k #f)
(define load-after-escape #f)
(define load-escape-count 0)
(test "escaping from a loaded file runs the rest of the program once" '(escaped 1 #f)
      (let* ((path (forms->temp-file '((load-escape-k 'escaped) (set! load-after-escape #t))))
             (r (call/cc (lambda (k) (set! load-escape-k k) (load path) 'normal))))
        (set! load-escape-count (+ load-escape-count 1))
        (delete-file path)
        (list r load-escape-count load-after-escape)))
(test "guard catches an error raised by a loaded file" 'caught
      (let ((path (forms->temp-file '((car '())))))
        (let ((r (guard (e (#t 'caught)) (load path))))
          (delete-file path)
          r)))
(define load-reentry-k #f)
(define load-reentry-log '())
(test "continuation captured in a loaded file can be re-entered after load returns" '(3 2 1)
      (let ((path (forms->temp-file
                   '((set! load-reentry-log
                           (cons (call/cc (lambda (k) (set! load-reentry-k k) 1))
                                 load-reentry-log))))))
        (load path)
        (if (file-exists? path) (delete-file path))
        (if (< (length load-reentry-log) 3)
            (load-reentry-k (+ (length load-reentry-log) 1)))
        load-reentry-log))
(test "a macro defined in a loaded file is usable by later forms of that file" 2
      (let ((path (forms->temp-file
                   '((define-syntax load-twice (syntax-rules () ((_ e) (begin e e))))
                     (define load-macro-count 0)
                     (load-twice (set! load-macro-count (+ load-macro-count 1)))
                     load-macro-count))))
        (let ((r (load path)))
          (delete-file path)
          r)))
;; case-lambda in a restricted environment
(test "case-lambda in (environment '(scheme case-lambda))" 4 ((eval '(case-lambda ((x) x)) (environment '(scheme case-lambda))) 4))
;; eval requires its environment argument
(test "eval with one argument is an error" 'error (guard (e (#t 'error)) (eval '(+ 1 2))))

;;; ============================================================================
;;; Variable lookup caches
;;; ============================================================================
;;; The VM remembers where each variable reference last found its binding and
;;; reuses that until a binding for the name is added somewhere. Every case
;;; below runs a reference once to fill its cache, then changes what it
;;; should see.

(section "Variable lookup caches")

(define (ic-inc x) (+ x 1))
(test "assigning a primitive's name reaches cached call sites"
      '(2 0 plus 2)
      (let* ((saved +)
             (r1 (ic-inc 1)))
        (set! + -)
        (let ((r2 (ic-inc 1)))
          (set! + (lambda args 'plus))
          (let ((r3 (ic-inc 1)))
            (set! + saved)
            (list r1 r2 r3 (ic-inc 1))))))

(define ic-saved-car car)
(define (ic-first l) (car l))
(define ic-first-before (ic-first '(1 2)))
(define car cdr)
(define ic-first-redefined (ic-first '(1 2)))
(define car ic-saved-car)
(test "redefining a primitive at top level reaches cached call sites"
      '(1 (2) 1)
      (list ic-first-before ic-first-redefined (ic-first '(1 2))))

(define ic-x 'global)
(define (ic-define-after-use)
  (let ()
    (define (g) ic-x)
    (g)
    (define ic-x 'local)
    (g)))
(test "an internal define reaches a closure that already looked the name up"
      '(local local local)
      (list (ic-define-after-use) (ic-define-after-use) (ic-define-after-use)))

(define (ic-make flag)
  (let ()
    (if flag (define ic-x 'local))
    (lambda () ic-x)))
(test "activations that did and did not define the name"
      '(global local global local local global)
      (let* ((a (ic-make #t)) (b (ic-make #f)) (c (ic-make #t)))
        (list (b) (a) (b) (c) (a) (b))))
(test "activation defining the name after one that did not"
      '(local global local global)
      (let* ((d (ic-make #f)) (e (ic-make #t)))
        (list (e) (d) (e) (d))))

(define (ic-make-param flag n)
  (if flag (define ic-extra n))
  (lambda () n))
(test "a define in some activations moves the parameters of their frame"
      '(1 2 3 2 1)
      (let* ((m1 (ic-make-param #t 1)) (m2 (ic-make-param #f 2))
             (m3 (ic-make-param #t 3)))
        (list (m1) (m2) (m3) (m2) (m1))))

(define (ic-use-later) ic-defined-later)
(test "a global defined by eval after the reference first failed" 42
      (begin
        (guard (e (#t 'unbound)) (ic-use-later))
        (eval '(define ic-defined-later 42) (interaction-environment))
        (ic-use-later)))

(define (ic-adder n) (lambda (y) (+ y n)))
(define (ic-deep a) (lambda (b) (lambda (c) (lambda (d) (list a b c d (+ a b c d))))))
(test "closures over different activations of one frame"
      '((11 12 13 14) (1 2 3 4 10) (5 6 7 8 26))
      (list (map (lambda (f) (f 10)) (map ic-adder '(1 2 3 4)))
            ((((ic-deep 1) 2) 3) 4)
            ((((ic-deep 5) 6) 7) 8)))

(define ic-val 'global-val)
(test "a name both let-bound and global in one loop"
      '(global-val 4 global-val 2 global-val 0)
      (let loop ((i 0) (acc '()))
        (if (= i 6) acc
            (loop (+ i 1)
                  (cons (if (even? i) (let ((ic-val i)) ic-val) ic-val) acc)))))

(define (ic-letstar) (let* ((q 1) (+ (lambda (a b) (* a b 100))) (r (+ q 2))) r))
(test "let* rebinding + between uses of the global +" '(200 200 3)
      (list (ic-letstar) (ic-letstar) (+ 1 2)))

(define (ic-helper v) (list 'helper v))
(define-syntax ic-use-helper
  (syntax-rules () ((_ v) (ic-helper v))))
(define (ic-call-helper) (ic-use-helper 1))
(define (ic-shadow-helper) (let ((ic-helper (lambda (v) 'shadowed))) (ic-use-helper 2)))
(test "a macro's helper reference follows assignment and redefinition"
      '((helper 1) (new-helper 1) (new-helper 2) (redefined 1) (redefined 2))
      (let* ((h1 (ic-call-helper))
             (h2 (begin (set! ic-helper (lambda (v) (list 'new-helper v)))
                        (ic-call-helper)))
             (h3 (ic-shadow-helper)))
        (eval '(define ic-helper (lambda (v) (list 'redefined v)))
              (interaction-environment))
        (list h1 h2 h3 (ic-call-helper) (ic-shadow-helper))))

(define ic-cc-global 'before)
(define (ic-cc-run)
  (let ((k #f) (out '()))
    (let ((v (call-with-current-continuation (lambda (c) (set! k c) 0))))
      (set! out (cons (list v ic-cc-global) out))
      (if (= v 0)
          (begin (set! ic-cc-global 'after) (k 1))
          (reverse out)))))
(test "a reference re-entered through a continuation" '((0 before) (1 after))
      (ic-cc-run))

(define (ic-rest . args) (lambda () args))
(test "closures over rest-parameter frames" '((1 2) (3) (1 2))
      (let ((a (ic-rest 1 2)) (b (ic-rest 3)))
        (list (a) (b) (a))))

;; A global looked up from one activation is reused from every other one
;; without walking its frames, until the name is defined in a nested frame.
(define (ic-make-getter n) (lambda () (list n ic-evaled)))
(test "eval defining, assigning and redefining a global seen from every activation"
      '((1 a) (2 a) (1 b) (2 b) (1 c) (2 c) (1 d))
      (let ((g1 (ic-make-getter 1)) (g2 (ic-make-getter 2)))
        (eval '(define ic-evaled 'a) (interaction-environment))
        (let* ((r1 (g1)) (r2 (g2)))
          (eval '(set! ic-evaled 'b) (interaction-environment))
          (let* ((r3 (g1)) (r4 (g2)))
            (eval '(define ic-evaled 'c) (interaction-environment))
            (let* ((r5 (g1)) (r6 (g2)))
              (set! ic-evaled 'd)
              (list r1 r2 r3 r4 r5 r6 (g1)))))))

(define ic-shadowed 'global)
(define (ic-maybe-shadow flag n)
  (if flag (define ic-shadowed (list 'local n)))
  (lambda () (list n ic-shadowed)))
(test "an activation defining a global's name after others cached the global"
      '((1 global) (2 global) (3 (local 3)) (1 global) (2 global) (4 global)
        (3 (local 3)))
      (let* ((a (ic-maybe-shadow #f 1)) (b (ic-maybe-shadow #f 2))
             (ra (a)) (rb (b))
             (c (ic-maybe-shadow #t 3))
             (rc (c)))
        (list ra rb rc (a) (b) ((ic-maybe-shadow #f 4)) (c))))
;;; ============================================================================
;;; car/cdr compositions, memq/memv/member, assq/assv/assoc, list-tail and
;;; list-ref as C primitives
;;; ============================================================================

(section "List primitives (cxr, member, assoc, list-tail, list-ref)")

(define (cxr-test-message thunk)
  (guard (e (#t (if (error-object? e) (error-object-message e) e)))
    (thunk)))

;; A full binary tree four levels deep whose leaves name their own path.
(define cxr-test-tree
  (let build ((depth 0) (path '()))
    (if (= depth 4)
        (reverse path)
        (cons (build (+ depth 1) (cons 'a path))
              (build (+ depth 1) (cons 'd path))))))
(test "two-level cxr"
      (list (car (car cxr-test-tree)) (car (cdr cxr-test-tree))
            (cdr (car cxr-test-tree)) (cdr (cdr cxr-test-tree)))
      (list (caar cxr-test-tree) (cadr cxr-test-tree)
            (cdar cxr-test-tree) (cddr cxr-test-tree)))
(test "three-level cxr"
      (list (car (car (car cxr-test-tree))) (car (car (cdr cxr-test-tree)))
            (car (cdr (car cxr-test-tree))) (car (cdr (cdr cxr-test-tree)))
            (cdr (car (car cxr-test-tree))) (cdr (car (cdr cxr-test-tree)))
            (cdr (cdr (car cxr-test-tree))) (cdr (cdr (cdr cxr-test-tree))))
      (list (caaar cxr-test-tree) (caadr cxr-test-tree)
            (cadar cxr-test-tree) (caddr cxr-test-tree)
            (cdaar cxr-test-tree) (cdadr cxr-test-tree)
            (cddar cxr-test-tree) (cdddr cxr-test-tree)))
(test "four-level cxr name their own path"
      '((a a a a) (d a a a) (a d a a) (d d a a) (a a d a) (d a d a)
        (a d d a) (d d d a) (a a a d) (d a a d) (a d a d) (d d a d)
        (a a d d) (d a d d) (a d d d) (d d d d))
      (map (lambda (f) (f cxr-test-tree))
           (list caaaar caaadr caadar caaddr cadaar cadadr caddar cadddr
                 cdaaar cdaadr cdadar cdaddr cddaar cddadr cdddar cddddr)))
(test "cxr through apply and map" '(2 (3) 3)
      (list (apply cadr '((1 2))) (car (map cddr '((1 2 3)))) (caddr '(1 2 3))))
(test "cxr errors name the procedure"
      '("The object 5, passed as the first argument to cadr, is not the correct type." "The object (1), passed as the first argument to cadr, is not the correct type." "The object (1), passed as the first argument to caar, is not the correct type." "The object (), passed as the first argument to cdar, is not the correct type." "The object (1 . 2), passed as the first argument to cddr, is not the correct type." "The object (1 2), passed as the first argument to caddr, is not the correct type." "The object (1 2), passed as the first argument to cdddr, is not the correct type." "The object (1 2 3), passed as the first argument to cadddr, is not the correct type." "The object (1 2 3), passed as the first argument to cddddr, is not the correct type." "The object (1), passed as the first argument to cadr, is not the correct type.")
      (map cxr-test-message
           (list (lambda () (cadr 5)) (lambda () (cadr '(1)))
                 (lambda () (caar '(1))) (lambda () (cdar '()))
                 (lambda () (cddr '(1 . 2))) (lambda () (caddr '(1 2)))
                 (lambda () (cdddr '(1 2))) (lambda () (cadddr '(1 2 3)))
                 (lambda () (cddddr '(1 2 3))) (lambda () (apply cadr '((1)))))))
(test "nested car/cdr report the step that failed" '("The object (), passed as the first argument to car, is not the correct type." "The object 5, passed as the first argument to cdr, is not the correct type.")
      (list (cxr-test-message (lambda () (car (cdr '(1)))))
            (cxr-test-message (lambda () (car (cdr 5))))))
(test "cxr arity is checked" '(error error)
      (list (guard (e (#t 'error)) (cadr))
            (guard (e (#t 'error)) (apply caddr '((1 2 3) (4))))))
(test "cxr in a standard-library environment" '(2 "The object (1), passed as the first argument to cadr, is not the correct type." "The object (), passed as the first argument to car, is not the correct type." 3)
      (list (eval '(cadr '(1 2)) (environment '(scheme base)))
            (cxr-test-message
             (lambda () (eval '(cadr '(1)) (environment '(scheme base)))))
            (cxr-test-message
             (lambda () (eval '(car (cdr '(1))) (environment '(scheme base)))))
            (eval '(caddr '(1 2 3)) (environment '(scheme base) '(scheme cxr)))))

(test "memq/memv/member find the tail"
      '((c d) (1.5 2) ((1) 3) ("b") #f (#\b) (100000000000000000000 x))
      (list (memq 'c '(a b c d)) (memv 1.5 (list 1 1.5 2))
            (member (list 1) (list 2 (list 1) 3)) (member "b" (list "a" "b"))
            (memq 'z '(a b)) (memv #\b '(#\a #\b))
            (memv (expt 10 20) (list 1 (expt 10 20) 'x))))
(test "memq compares numbers and characters like eq?"
      '(#t #t #f)
      (list (pair? (memq 1000 (list 999 1000))) (pair? (memq #\x (list #\x)))
            (pair? (memq (list 1) (list (list 1))))))
(test "memv and member compare inexact numbers by value"
      '((2.5) (2.5) #f)
      (list (memv 2.5 (list 1 2.5)) (member 2.5 (list 1 2.5)) (memv 2 (list 2.0))))
(test "assq/assv/assoc find the entry"
      '((b 2) (2 . b) ("b" . 2) (#\y . 2) #f (1/2 . half) ((1 2) . list))
      (list (assq 'b '((a 1) (b 2))) (assv 2 '((1 . a) (2 . b)))
            (assoc "b" (list (cons "a" 1) (cons "b" 2)))
            (assv #\y '((#\x . 1) (#\y . 2))) (assq 'z '((a . 1)))
            (assv 1/2 (list (cons 1/3 'third) (cons 1/2 'half)))
            (assoc (list 1 2) (list (cons (list 1) 'one) (cons (list 1 2) 'list)))))
(test "member and assoc with a comparison procedure"
      '((2 3) (2 . b) #f (3) #f)
      (list (member 2.0 '(1 2 3) =) (assoc 2.0 '((1 . a) (2 . b)) =)
            (member 1 '() 5) (member 2 '(1 2 3) <) (assoc 1 '() 'not-a-procedure)))
(test "searches on the empty list" '(#f #f #f #f #f #f)
      (list (memq 'a '()) (memv 1 '()) (member 1 '())
            (assq 'a '()) (assv 1 '()) (assoc 1 '())))
(test "search errors"
      ;; As MIT: the improper tail, or the part of an alist whose car is not
      ;; a pair.
      '("The object b, passed as an argument to memq, is not the correct type." "The object 5, passed as an argument to memv, is not the correct type." "The object 3, passed as an argument to member, is not the correct type." "The object 5, passed as an argument to assq, is not the correct type." "The object 4, passed as an argument to assv, is not the correct type." "The object 4, passed as an argument to assoc, is not the correct type." "The object (5), passed as an argument to assq, is not the correct type." "The object (5), passed as an argument to assoc, is not the correct type." "The object 3, passed as an argument to member, is not the correct type." "member: expected procedure" "member: too many arguments" "The object (5), passed as an argument to assoc, is not the correct type.")
      (map cxr-test-message
           (list (lambda () (memq 'x '(a . b))) (lambda () (memv 1 5))
                 (lambda () (member 1 '(2 . 3))) (lambda () (assq 1 5))
                 (lambda () (assv 1 '((2 . 3) . 4)))
                 (lambda () (assoc 1 '((2 . 3) . 4)))
                 (lambda () (assq 1 '((2 . 3) 5)))
                 (lambda () (assoc 1 '((2 . 3) 5) =))
                 (lambda () (member 1 '(2 . 3) =))
                 (lambda () (member 1 '(1) 5))
                 (lambda () (member 1 '(1) = =))
                 (lambda () (assoc 1 '(5))))))
(test "a match ahead of the bad tail is still found" '((1 . 2) (a . b))
      (list (memv 1 '(1 . 2)) (assq 'a '((a . b) . junk))))
(test "searches find a key in a circular list" '(b b (c . 3) c)
      (list (car (memq 'b (circular-list 'a 'b)))
            (car (member 'b (circular-list 'a 'b)))
            (assq 'c (circular-list '(a . 1) '(b . 2) '(c . 3)))
            (car (memv 'c (append '(x y) (circular-list 'a 'b 'c))))))
(test "searches reject a circular list without the key"
      '("memq: circular list" "memv: circular list" "member: circular list"
        "assq: circular list" "assv: circular list" "assoc: circular list"
        "memq: circular list")
      (map cxr-test-message
           (list (lambda () (memq 'z (circular-list 'a 'b)))
                 (lambda () (memv 9 (circular-list 1)))
                 (lambda () (member "z" (circular-list "a" "b" "c")))
                 (lambda () (assq 'z (circular-list '(a . 1))))
                 (lambda () (assv 9 (circular-list '(1 . 1) '(2 . 2))))
                 (lambda () (assoc "z" (circular-list (cons "a" 1))))
                 (lambda () (memq 'z (append (iota 1000) (circular-list 'a)))))))
(test "custom comparison searches find keys in circular lists"
      '(b (c . 3) b)
      (list (car (member 'b (circular-list 'a 'b) eq?))
            (assoc 'c (append '((x . 0))
                              (circular-list '(a . 1) '(b . 2) '(c . 3)))
                   eq?)
            (car ((member-procedure eq?) 'b
                  (append '(x) (circular-list 'a 'b))))))
(test "custom comparison searches reject absent circular keys"
      '("member: circular list" "assoc: circular list"
        "member-procedure: circular list")
      (map cxr-test-message
           (list (lambda () (member 'z (circular-list 'a 'b) eq?))
                 (lambda () (assoc 'z (circular-list '(a . 1)) eq?))
                 (lambda () ((member-procedure eq?) 'z
                             (append '(x) (circular-list 'a 'b)))))))
(test "case still dispatches through memv" '(two other two)
      (map (lambda (x) (case x ((1) 'one) ((2 3.5) 'two) (else 'other)))
           (list 2 'q 3.5)))

(test "list-tail and list-ref" '((3 4) 3 () (1 2 . 3) 3 b c)
      (list (list-tail '(1 2 3 4) 2) (list-ref '(1 2 3 4) 2)
            (list-tail '(1 2) 2) (list-tail '(1 2 . 3) 0) (list-tail '(1 2 . 3) 2)
            (list-ref (circular-list 'a 'b 'c) 100)
            (list-ref (circular-list 'a 'b 'c) (+ (expt 10 30) 1))))
(test "list-tail and list-ref errors"
      '("The object (), passed as the first argument to cdr, is not the correct type." "The object (), passed as the first argument to car, is not the correct type." "The object 3, passed as the first argument to car, is not the correct type." "The object -1, passed as the second argument to list-tail, is not the correct type." "The object 1.0, passed as the second argument to list-ref, is not the correct type." "The object x, passed as the second argument to list-ref, is not the correct type." "The object (), passed as the first argument to cdr, is not the correct type." "The object -1000000000000000000000000000000, passed as the second argument to list-ref, is not the correct type.")
      (map cxr-test-message
           (list (lambda () (list-tail '(1 2) 3)) (lambda () (list-ref '(1 2) 2))
                 (lambda () (list-ref '(1 2 . 3) 2)) (lambda () (list-tail '(1) -1))
                 (lambda () (list-ref '(1) 1.0)) (lambda () (list-ref '(1) 'x))
                 (lambda () (list-tail '(1 2) (expt 10 30)))
                 (lambda () (list-ref '(1) (- (expt 10 30)))))))
(test "list-set! still goes through list-tail" '(1 x 3)
      (let ((l (list 1 2 3))) (list-set! l 1 'x) l))

;; Redefining a primitive: code compiled before and after the definition, and
;; procedures passed around, all see the new binding; restoring the builtin
;; restores the fast path.
(define (cxr-redef-before x) (list (cadr x) (caddr x)))
(define (search-redef-before x l) (list (memq x l) (assq x l) (member x l)))
(define cxr-saved (list cadr caddr memq assq member))
(define (cadr x) 'user-cadr)
(define (caddr x) 'user-caddr)
(define (memq x l) 'user-memq)
(define (assq x l) 'user-assq)
(define (member x l . rest) 'user-member)
(define (cxr-redef-after x) (list (cadr x) (caddr x)))
(test "user redefinition of cxr and searches"
      '((user-cadr user-caddr) (user-cadr user-caddr)
        (user-memq user-assq user-member) (user-cadr))
      (list (cxr-redef-before '(1 2 3)) (cxr-redef-after '(1 2 3))
            (search-redef-before 'a '((a . 1))) (map cadr '((1 2)))))
(set! cadr (list-ref cxr-saved 0))
(set! caddr (list-ref cxr-saved 1))
(set! memq (list-ref cxr-saved 2))
(set! assq (list-ref cxr-saved 3))
(set! member (list-ref cxr-saved 4))
(test "restored primitives" '((2 3) (2 3) (#f (a . 1) #f))
      (list (cxr-redef-before '(1 2 3)) (cxr-redef-after '(1 2 3))
            (search-redef-before 'a '((a . 1)))))
(test "local bindings shadow the primitives" '(1 (1 2) mine)
      (let ((cadr car) (memq list) (assv (lambda (k l) 'mine)))
        (list (cadr '(1 2)) (memq 1 2) (assv 1 '((1 . 1))))))
;;; Let bindings in stack slots
;;; ============================================================================
;;; In a procedure whose parameters are stack locals, a let (the stdlib's
;;; let, let* and named let are inlined lambda applications) keeps bindings
;;; that no closure captures and nothing assigns in stack slots instead of an
;;; environment frame. Everything here must behave as with frames.

(section "Let bindings in stack slots")

(define (ls-closures n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (map (lambda (f) (f)) (reverse acc))
        (let ((j (* i 10)))
          (loop (+ i 1) (cons (lambda () j) acc))))))
(test "closures made in a loop keep their own let binding" '(0 10 20 30)
      (ls-closures 4))

(define (ls-counters n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        acc
        (let ((c i))
          (loop (+ i 1) (cons (lambda () (set! c (+ c 1)) c) acc))))))
(test "counters closed over let bindings are independent" '(5 2 1)
      (let ((cs (ls-counters 3)))
        ((car cs))
        ((car cs))
        (map (lambda (f) (f)) cs)))

(define (ls-setter n)
  (let ((x n) (y 0))
    (set! y (* x 2))
    (set! x (+ x y))
    (list x y)))
(test "set! on let bindings" '(15 10) (ls-setter 5))

;; ls-run-reentry calls thunk, then re-enters the continuation the code under
;; test saved twice more, collecting every value thunk's call returns. The
;; code under test saves it through a global, so none of its own closures
;; captures anything and its bindings are eligible for slots.
(define ls-saved-k #f)
(define (ls-save-k! k) (set! ls-saved-k k) 'k)
(define (ls-run-reentry thunk)
  (let ((n 0) (out '()))
    (set! ls-saved-k #f)
    (let ((v (thunk)))
      (set! out (cons v out))
      (set! n (+ n 1))
      (if (< n 3) (ls-saved-k n))
      (reverse out))))

(define (ls-reenter n)
  (let ((a (* n 2)) (b (+ n 1)))
    (let ((c (call/cc (lambda (k) (ls-save-k! k) 0))))
      (list a b c))))
(test "re-entering a let body restores its bindings"
      '((10 6 0) (10 6 1) (10 6 2))
      (ls-run-reentry (lambda () (ls-reenter 5))))

(define (ls-assigned-reentry)
  (let ((x 0))
    (call/cc ls-save-k!)
    (set! x (+ x 1))
    x))
(test "re-entry after set! of a let binding sees the assignment" '(1 2 3)
      (ls-run-reentry ls-assigned-reentry))

(define (ls-assigned-param x)
  (call/cc ls-save-k!)
  (set! x (+ x 1))
  x)
(test "re-entry after set! of a parameter sees the assignment" '(1 2 3)
      (ls-run-reentry (lambda () (ls-assigned-param 0))))

(define-syntax ls-inc!
  (syntax-rules () ((_ v) (set! v (+ v 1)))))
(define (ls-macro-assigned)
  (let ((x 0))
    (call/cc ls-save-k!)
    (ls-inc! x)
    x))
(test "re-entry after a macro's set! of a let binding" '(1 2 3)
      (ls-run-reentry ls-macro-assigned))

(define (ls-let-syntax-assigned x)
  (call/cc ls-save-k!)
  (let-syntax ((bump (syntax-rules () ((_ v) (set! v (+ v 1))))))
    (bump x))
  x)
(test "re-entry after a local macro's set! of a parameter" '(1 2 3)
      (ls-run-reentry (lambda () (ls-let-syntax-assigned 0))))

(define (ls-loop-reentry)
  (let loop ((i 0) (acc '()))
    (if (= i 3)
        (reverse acc)
        (let ((sq (* i i)) (tag (if (= i 1) (call/cc ls-save-k!) 'first)))
          (loop (+ i 1) (cons (list i sq tag) acc))))))
(test "re-entering one loop iteration restores its let bindings"
      '(((0 0 first) (1 1 k) (2 4 first))
        ((0 0 first) (1 1 1) (2 4 first))
        ((0 0 first) (1 1 2) (2 4 first)))
      (ls-run-reentry ls-loop-reentry))

(define (ls-shadow x)
  (let ((x (+ x 1)) (y x))
    (let ((x (* x 10)))
      (let* ((y (+ y 1)) (y (* y 2)))
        (list x y)))))
(test "nested lets shadowing a parameter and each other" '(20 4)
      (ls-shadow 1))
(define (ls-swap a b) (let ((a b) (b a)) (list a b)))
(test "let swapping parameters" '(2 1) (ls-swap 1 2))
(define (ls-lambda-shadow x)
  (let ((y (* x 2)))
    (map (lambda (y) (+ y 1)) (list y x))))
(test "lambda parameter shadowing a let binding" '(7 4) (ls-lambda-shadow 3))
(define (ls-keyword-names n)
  (let ((if list) (car cdr))
    (if n (car '(1 2)))))
(test "let binding keyword and primitive names" '(7 (2))
      (ls-keyword-names 7))
(define (ls-let* n) (let* ((x n) (x (+ x 1)) (x (* x x))) x))
(test "let* rebinding sequentially" 9 (ls-let* 2))

(define (ls-internal n)
  (let ((a n))
    (define b (* a 2))
    (define (c) (+ a b))
    (c)))
(test "internal defines in a let body" 9 (ls-internal 3))
(define (ls-internal-loop n)
  (let loop ((i 0) (acc 0))
    (if (= i n)
        acc
        (let ((sq (* i i)))
          (define twice (* sq 2))
          (loop (+ i 1) (+ acc twice))))))
(test "internal define in a loop's let" 28 (ls-internal-loop 4))

(define-syntax ls-let1
  (syntax-rules () ((_ v e body ...) (let ((v e)) body ...))))
(define (ls-via-macro n) (ls-let1 t (* n n) (+ t 1)))
(test "macro expanding to let" 17 (ls-via-macro 4))

(define-syntax ls-define-in-body
  (syntax-rules () ((_ v e) (define v e))))
(define ls-y 'global)
(define (ls-macro-define n)
  (let ((a n))
    (ls-define-in-body ls-y (* a 3))
    (+ a ls-y)))
(test "macro expanding to define in a let body" 8 (ls-macro-define 2))
(define (ls-macro-define-empty)
  ((lambda ()
     (ls-define-in-body ls-y 5)
     (* ls-y 2))))
(test "macro expanding to define in an empty let" 10 (ls-macro-define-empty))
(test "those defines stayed local" 'global ls-y)
(define-syntax ls-def2
  (syntax-rules () ((_ a b v) (begin (define a v) (define b (+ a 1))))))
(define (ls-define-loop n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (let ((t (* i i)))
          (let ()
            (ls-def2 p q t)
            (loop (+ i 1) (cons (list p q) acc)))))))
(test "macro defines inside a loop's (let ())" '((0 1) (1 2) (4 5))
      (ls-define-loop 3))

(define-syntax ls-thunk-of (syntax-rules () ((_ e) (lambda () e))))
(define (ls-macro-closure n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (map (lambda (f) (f)) (reverse acc))
        (let ((v (* i 3)))
          (loop (+ i 1) (cons (ls-thunk-of v) acc))))))
(test "macro making a closure over a let binding" '(0 3 6)
      (ls-macro-closure 3))
(define (ls-local-macro-closure n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (map (lambda (f) (f)) (reverse acc))
        (let ((x (* i 2)))
          (let-syntax ((thunk (syntax-rules () ((_ v) (lambda () v)))))
            (loop (+ i 1) (cons (thunk x) acc)))))))
(test "local macro making a closure over a let binding" '(0 2 4)
      (ls-local-macro-closure 3))
(define (ls-promises n)
  (let loop ((i 0) (ps '()))
    (if (= i n)
        (map force (reverse ps))
        (let ((x (* i i)))
          (loop (+ i 1) (cons (delay x) ps))))))
(test "delay over a let binding in a loop" '(0 1 4 9) (ls-promises 4))
(define (ls-guarded n)
  (let ((x n))
    (guard (e (#t (list 'caught x e)))
      (raise (* x 2)))))
(test "guard over a let binding" '(caught 5 10) (ls-guarded 5))
(define ls-param (make-parameter 1))
(define (ls-parameterized n)
  (let ((x n))
    (parameterize ((ls-param (* x 10)))
      (+ x (ls-param)))))
(test "parameterize over a let binding" 22 (ls-parameterized 2))
(define (ls-values-loop n)
  (let loop ((i 0) (acc 0))
    (if (= i n)
        acc
        (let ((k (* i 2)))
          (let-values (((q r) (floor/ (+ k 7) 3)))
            (loop (+ i 1) (+ acc q r k)))))))
(test "let-values inside a loop's let" 41 (ls-values-loop 5))
(define (ls-case n)
  (let ((x (* n 2)))
    (case x ((2) 'two) ((4) 'four) (else x))))
(test "case on a let binding" '(two four 6) (map ls-case '(1 2 3)))

(define (ls-do-closures n)
  (do ((i 0 (+ i 1))
       (fs '() (cons (lambda () i) fs)))
      ((= i n) (map (lambda (f) (f)) fs))))
(test "do loop closures keep their own bindings" '(2 1 0) (ls-do-closures 3))
(define (ls-do-lets n)
  (do ((i 0 (+ i 1))
       (s 0 (let ((sq (* i i))) (+ s sq))))
      ((= i n) s)
    (let ((ignored (* i 2))) ignored)))
(test "do loop with lets in steps and body" 30 (ls-do-lets 5))
(define (ls-do-when n)
  (do ((i 0 (+ i 1))
       (s 0 (+ s (cond ((even? i) 1) ((= 0 (modulo i 3)) 2) (else 3)))))
      ((= i n) s)
    (when (< i 0) (display "neg"))))
(test "do loop with when" 18 (ls-do-when 10))

(define (ls-squares l)
  (if (null? l)
      '()
      (let ((x (car l)))
        (cons (* x x) (ls-squares (cdr l))))))
(test "recursion modulo cons through a let" '(1 4 9) (ls-squares '(1 2 3)))
(test "recursion modulo cons through a let, deep" 100000
      (length (ls-squares (iota 100000))))
(define (ls-count-down n)
  (let ((m (- n 1)))
    (if (= n 0) 'done (ls-count-down m))))
(test "tail call from a let body" 'done (ls-count-down 1000000))
(define (ls-even-odd n)
  (letrec ((ev? (lambda (k) (if (= k 0) #t (od? (- k 1)))))
           (od? (lambda (k) (if (= k 0) #f (ev? (- k 1))))))
    (let ((r (ev? n)))
      r)))
(test "letrec beside a let" '(#t #f) (list (ls-even-odd 10) (ls-even-odd 7)))
(define (ls-letrec* n)
  (letrec* ((a n) (b (* a 2)))
    (let ((c (+ a b)))
      c)))
(test "letrec* beside a let" 9 (ls-letrec* 3))
(define (ls-rest n)
  ((lambda args (let ((len (length args))) (list len args))) n (+ n 1)))
(test "single-use lambda calls preserve lexical scope"
      '(12 9 11 5 #t 8)
      (let ((f 10) (x 5))
        (list (let ((f (lambda (y) (+ f y)))) (f 2))
              ((lambda (g) (g x)) (lambda (z) (+ z 4)))
              (let ((g (lambda (z) z)))
                (set! g (lambda (z) (+ z 10)))
                (g 1))
              (let ((g (lambda () x)) (x 9)) (g))
              (let ((g (lambda (z) (procedure? z)))) (g g))
              (let ((g (lambda (z) z))) (g (begin (set! x 8) x))))))

(test "lambda forwarders preserve parallel scope and evaluate operands once"
      '((10 1 2) 2 (4 3) (3 3) (5 6))
      (let ((x 10) (n 0))
        (define (next) (set! n (+ n 1)) n)
        (let ((result (let ((f (lambda (a b) (list x a b)))
                            (x (next)) (y (next)))
                        (f x y))))
          (list result n
                ((lambda (f a b) (f b a)) (lambda args args) 3 4)
                ((lambda (f a b) (f a a)) (lambda args args) 3 4)
                ((lambda (f a b) (f a b)) (lambda args args) 5 6)))))
(test "a reassigned forwarder uses its new target" 5
      ((lambda (f x y) (set! f -) (f x y))
       (lambda (x y) (+ x y)) 7 2))

(test "immediate curried calls preserve shadowing and captured values"
      '(7 4 12 (4 5))
      (let ((x 4) (y 3))
        (list (((lambda (x) (lambda (y) (+ x y))) y) x)
              (((lambda (x) (lambda (x) x)) y) x)
              ((((lambda (x) (lambda (y) (lambda (z) (+ x y z)))) x) y) 5)
              (((lambda (a) (lambda args (cons a args))) x) 5))))
(test "a curried call evaluates each operand once" 2
      (let ((n 0))
        (define (bump) (set! n (+ n 1)) n)
        (((lambda (x) (lambda (y) (+ x y))) (bump)) (bump))
        n))

(define (closed-adder) (lambda (x) (+ x 1)))
(define (make-reader-factory x)
  (lambda () (lambda () x)))
(test "closure reuse respects distinct environments before and after GC"
      '((1 2 1 2 6) (1 2 1 2 6) (1 2 1 2 6))
      (let ((a (make-reader-factory 1)) (b (make-reader-factory 2)))
        (define (probe)
          (let ((first (a)) (second (b)))
            (list (first) (second) ((a)) ((b)) ((closed-adder) 5))))
        (let* ((before (probe)) (warm (probe)))
          (gc-flip)
          (list before warm (probe)))))
(test "closures with new mutable bindings remain independent" '(1 2 1 3)
      (let ()
        (define (make-counter)
          (let ((n 0)) (lambda () (set! n (+ n 1)) n)))
        (let ((a (make-counter)) (b (make-counter)))
          (list (a) (a) (b) (a)))))

(define (collect-and-return x) (gc-flip) x)
(define (resume-branch a b choose)
  (if (collect-and-return choose) a b))
(test "suspended callers keep either branch and loop-carried values"
      '((a) (b) (1 2 3))
      (list (resume-branch (list 'a) (list 'b) #t)
            (resume-branch (list 'a) (list 'b) #f)
            (let loop ((n 3) (xs '()))
              (if (zero? n) xs
                  (let ((ys (cons n xs)))
                    (collect-and-return n)
                    (loop (- n 1) ys))))))
(test "a saved caller survives collection and continuation reentry"
      '(second (live))
      (let ((again #f))
        (define (pause)
          (call/cc (lambda (k) (set! again k) 'first)))
        (define (caller x) (list (pause) x))
        (let ((answer (caller (list 'live))))
          (if (eq? (car answer) 'first)
              (begin (gc-flip) (again 'second))
              answer))))

(define (add-product a b c) (+ a (* b c)))
(define (add-difference a b c) (+ (- a b) c))
;; A single fused multiply-add would give -2^-54 for the first case.
(test "arithmetic intermediates retain rounding and exactness"
      '(0.0 7 19/3 7.75 4/3)
      (list (add-product -1.0 1.0000000074505806 0.9999999925494194)
            (add-product 7 0 2.0) (add-product 1/3 2 3)
            (add-difference 7.25 1.5 2) (add-difference 1/3 2 3)))
(define (product-add a b c) (+ (* a b) c))
(define (product-sum a b c d) (+ (* a b) (* c d)))
(test "local product chains round separately and preserve exact zero"
      '(0.0 0.0 4 0 31/6 10.5)
      (list (product-add 1.0000000074505806 0.9999999925494194 -1.0)
            (product-sum -1.0 1.0 1.0000000074505806 0.9999999925494194)
            (product-add 0 1.5 4) (product-sum 0 1.5 3.0 0)
            (product-sum 1/3 2 3/2 3) (product-sum 1.5 3 2 3.0)))

(define (write-local! v i value)
  (vector-set! v i value)
  (vector-ref v i))
(define (clear-local! v i)
  (vector-set! v i #f)
  (vector-ref v i))
(test "discarded vector writes retain barriers and bounds checks"
      '(#t #f #t #t)
      (let ((v (vector 0)) (x (list 1)))
        (list (eq? (write-local! v 0 x) x) (clear-local! v 0)
              (guard (e (#t #t)) (write-local! v -1 x) #f)
              (guard (e (#t #t)) (clear-local! v 1) #f))))

(define (project-first x y) (car (cons x y)))
(define (project-second x y) (cdr (cons x y)))
(test "pair projections evaluate both operands and preserve identity"
      '(#t #t 2)
      (let ((n 0) (xs (list 1)))
        (define (bump) (set! n (+ n 1)) n)
        (list (eq? (project-first xs (bump)) xs)
              (eq? (project-second (bump) xs) xs) n)))
(test "discarded fields of projected pairs still run"
      '(1 2 2)
      (let ((n 0))
        (define (bump) (set! n (+ n 1)) n)
        (define (left x) (car (cons x (bump))))
        (define (right x) (cdr (cons (bump) x)))
        (list (left 1) (right 2) n)))

(define (counted-sum n start delta)
  (let loop ((i 0) (s start))
    (if (< i n) (loop (+ i 1) (+ s delta)) (list i s))))
(define (countdown-sum n start delta)
  (let loop ((i n) (s start))
    (if (= i 0) s (loop (- i 1) (+ s delta)))))
(test "counted sums preserve both exit slots and round each addition"
      '((0 2.0) (10 3.5) (10 0.9999999999999999) (3 2) (2 3.0))
      (list (counted-sum 0 2.0 1.0) (counted-sum 10 1.0 0.25)
            (counted-sum 10 0.0 0.1) (counted-sum 3 1 1/3)
            (counted-sum 2 2.0 0.5)))
(test "local addition falls back on a type change"
      '(3.5 3.5 7 3/2 1.5)
      (list (countdown-sum 10 1.0 0.25) (countdown-sum 10 1.0 0.25)
            (countdown-sum 3 1 2) (countdown-sum 3 0 1/2)
            (countdown-sum 3 0.0 0.5)))
(test "loop step depending on the index is not invariant" 10.0
      (let loop ((i 0) (s 0.0))
        (if (= i 5) s (loop (+ i 1) (+ s i)))))

(define (add-steps n x d)
  (let loop ((i 0) (x x))
    (if (= i n) x (loop (+ i 1) (+ x d)))))
(test "local additions keep their operands on numeric fallback"
      '(1000/3 1501.5 9223372036854785800)
      (list (add-steps 1000 0 1/3) (add-steps 1000 1.5 1.5)
            (add-steps 1000 9223372036854775800 10)))

(define (local-twice f x) (f (f x)))
(define (local-fifth a b c d f) (f a b c d))
(test "local calls handle closures, primitives and rest arguments"
      '(9 4 (1 2 3 4) 10)
      (list (local-twice (lambda (n) (+ n 3)) 3)
            (local-twice - 4)
            (local-fifth 1 2 3 4 (lambda args args))
            (local-fifth 1 2 3 4 +)))
(test "local calls preserve slow dispatch and arity errors" '(7 #t #t)
      (list (call/cc (lambda (k) (local-twice k 7)))
            (guard (e (#t #t)) (local-twice 1 2) #f)
            (guard (e (#t #t)) (local-twice (lambda () 0) 2) #f)))

(test "inlined rest-parameter lambda" '(2 (1 2)) (ls-rest 1))
(define-syntax gc-during-rest-argument
  (er-macro-transformer
   (lambda (form rename compare)
     (gc-flip)
     (cadr form))))
(test "inlined rest parameters survive GC during argument compilation"
      '((7 (8 9)) (10 11))
      (list ((lambda (fixed . rest) (list fixed rest))
             (gc-during-rest-argument 7) 8 9)
            ((lambda rest rest) (gc-during-rest-argument 10) 11)))
(define (ls-thunk)
  (let ((a 1))
    (let ((b (+ a 1)))
      (list a b (let ((c 3)) c)))))
(test "lets in a procedure without parameters" '(1 2 3) (ls-thunk))
(define (ls-args n)
  (+ (let ((a n)) (* a a)) (let ((b (+ n 1))) (* b b))))
(test "lets as operands" 13 (ls-args 2))
(define (ls-inits n)
  (let ((x (let ((t (* n 2))) (+ t 1)))
        (y (let ((t (* n 3))) (- t 1))))
    (list x y)))
(test "lets as initializers" '(5 5) (ls-inits 2))
(define-syntax ls-nest
  (syntax-rules ()
    ((_ () body) body)
    ((_ (v . vs) body) (let ((v 1)) (ls-nest vs body)))))
(define (ls-deep)
  (ls-nest (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
            a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34
            a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
            a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66
            a67 a68 a69 a70)
           (+ a1 a35 a64 a65 a70)))
(test "more nested let bindings than slots" 5 (ls-deep))
(define (ls-gen-list n)
  (define return #f)
  (define resume #f)
  (define (gen)
    (let loop ((i 0))
      (when (< i n)
        (let ((v (* i i)))
          (call/cc (lambda (k) (set! resume k) (return v)))
          (loop (+ i 1)))))
    (return 'done))
  (let collect ((acc '()))
    (let ((x (call/cc (lambda (k) (set! return k)
                        (if resume (resume #f) (gen))))))
      (if (eq? x 'done) (reverse acc) (collect (cons x acc))))))
(test "generator re-entering a loop's let body" '(0 1 4 9 16)
      (ls-gen-list 5))
(define (ls-find-first pred l)
  (call/cc
   (lambda (return)
     (let loop ((l l))
       (if (null? l)
           #f
           (let ((x (car l)))
             (let ((y (* x x)))
               (if (pred y) (return x) (loop (cdr l))))))))))
(test "escaping from nested lets in a loop" 4
      (ls-find-first (lambda (y) (> y 10)) '(1 2 3 4 5)))
(define (ls-assign-loop-var n)
  (let loop ((i 0) (acc '()))
    (if (>= i n)
        (reverse acc)
        (begin
          (set! i (+ i 1))
          (loop (+ i 1) (cons i acc))))))
(test "assigning a named let variable" '(1 3 5) (ls-assign-loop-var 6))
(define ls-global 'global)
(define (ls-eval-let)
  (let ((ls-global 'local))
    (list ls-global (eval 'ls-global (interaction-environment)))))
(test "eval does not see a let binding" '(local global) (ls-eval-let))
(define (ls-letloop n)
  (let loop ((i 0) (acc 0))
    (if (= i n) acc
        (let ((sq (* i i)) (d (- i 1)))
          (let* ((a (+ sq d)) (b (quotient a 2)))
            (loop (+ i 1) (+ acc b)))))))
(test "loop over nested let and let*" 166665501 (ls-letloop 1000))
;;; MIT library procedures
;;; ============================================================================

(section "MIT library procedures")

(define (mitlib-error? thunk) (guard (e (#t #t)) (thunk) #f))
(define (mitlib-report thunk)
  (guard (e (#t (condition/report-string e))) (thunk) 'no-error))

;; fold-left, reduce-left, there-exists?, for-all?
(test "fold-left folds from the left, accumulator first"
      '((((() 1) 2) 3) 4) (fold-left list '() '(1 2 3 4)))
(test "fold-left of no elements is the initial value" 0 (fold-left + 0 '()))
(test "fold-left takes several lists"
      '(((() a . 1) b . 2) c . 3) (fold-left cons* '() '(a b c) '(1 2 3)))
(test "fold-left stops at the shortest list"
      '((() a 1 x) b 2 y) (fold-left list '() '(a b c) '(1 2) '(x y z)))
(test "fold-left subtracts left to right" -6 (fold-left - 0 '(1 2 3)))
(test "fold-left over a circular list stops at a finite one"
      '(((() 1 a) 2 b) 1 c)
      (fold-left list '() (circular-list 1 2) '(a b c)))
(test "fold-left on a long list" 4999950000 (fold-left + 0 (iota 100000)))
(test "fold-left does not call a non-procedure on no elements" 0
      (fold-left 3 0 '()))
(test "fold-left rejects improper and non-lists" '(#t #t #t #t)
      (list (mitlib-error? (lambda () (fold-left + 0 '(1 2 . 3))))
            (mitlib-error? (lambda () (fold-left + 0 'x)))
            (mitlib-error? (lambda () (fold-left list '() '(1 2) '(a b . c))))
            (mitlib-error? (lambda () (fold-left 3 0 '(1))))))
(test "reduce-left is left-associative" '((((1 2) 3) 4) 5)
      (reduce-left list '() '(1 2 3 4 5)))
(test "reduce-left edge cases" '(0 5 5 5)
      (list (reduce-left + 0 '()) (reduce-left + 0 '(5))
            (reduce-left list 'z '(5)) (reduce-left - 0 '(10 2 3))))
(test "reduce-left rejects improper lists" '(#t #t)
      (list (mitlib-error? (lambda () (reduce-left + 0 '(1 . 2))))
            (mitlib-error? (lambda () (reduce-left + 0 'x)))))
(test "there-exists? takes the list first and returns the predicate's value"
      '(#t 2 #f #f)
      (list (there-exists? '(1 2 3) even?)
            (there-exists? '(1 2 3) (lambda (x) (and (even? x) x)))
            (there-exists? '() even?)
            (there-exists? '(1 3) even?)))
(test "for-all? takes the list first and returns the predicate's value"
      '(#t 4 #t #f)
      (list (for-all? '(2 4) even?)
            (for-all? '(2 4) (lambda (x) (and (even? x) x)))
            (for-all? '() even?)
            (for-all? '(2 3) even?)))
(test "there-exists? and for-all? reject improper lists" '(#t #t #t #t)
      (list (mitlib-error? (lambda () (there-exists? '(1 2 . 4) even?)))
            (mitlib-error? (lambda () (for-all? '(2 4 . 5) even?)))
            (mitlib-error? (lambda () (there-exists? 'x even?)))
            (mitlib-error? (lambda () (for-all? '(1) 5)))))
(test "MIT quantifiers can decide before a later dotted tail" '(#t #f)
      (list (there-exists? '(1 2 . 4) odd?)
            (for-all? '(1 2 . 4) even?)))

;; list-head, sublist, except-last-pair(!)
(test "list-head" '((1 2) () (1 2 3 4) (1 2 3) ())
      (list (list-head '(1 2 3 4) 2) (list-head '(1 2 3 4) 0)
            (list-head '(1 2 3 4) 4) (list-head '(1 2 3 . 4) 3)
            (list-head 'x 0)))
(test "list-head returns a fresh list" #f
      (let ((l (list 1 2))) (eq? l (list-head l 2))))
(test "list-head errors" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (list-head '(1 2 3 4) 5)))
            (mitlib-error? (lambda () (list-head '(1 2 3 . 4) 4)))
            (mitlib-error? (lambda () (list-head '(1 2) -1)))
            (mitlib-error? (lambda () (list-head '(1 2) 1.0)))
            (mitlib-error? (lambda () (list-head 'x 1)))))
(test "list-head on a long list" 99999 (length (list-head (iota 100000) 99999)))
(test "sublist" '((b c) (a b c d e) () (b c) ())
      (list (sublist '(a b c d e) 1 3) (sublist '(a b c d e) 0 5)
            (sublist '(a b c d e) 2 2) (sublist '(a b c . d) 1 3)
            (sublist 'x 0 0)))
(test "sublist errors" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (sublist '(a b c d e) 3 2)))
            (mitlib-error? (lambda () (sublist '(a b c d e) 0 6)))
            (mitlib-error? (lambda () (sublist '(a b c d e) -1 2)))
            (mitlib-error? (lambda () (sublist '(a b c . d) 1 4)))
            (mitlib-error? (lambda () (sublist '(a b c) 1 'x)))))
(test "except-last-pair" '((1 2) () (1))
      (list (except-last-pair '(1 2 3)) (except-last-pair '(1))
            (except-last-pair '(1 2 . 3))))
(test "except-last-pair copies" '((1 2) (1 2 3))
      (let* ((l (list 1 2 3)) (r (except-last-pair l))) (list r l)))
(test "except-last-pair! cuts the list" '((1 2) (1 2) () (1) ())
      (let* ((l (list 1 2 3)) (r (except-last-pair! l)))
        (list r l (except-last-pair! (list 1))
              (except-last-pair! (cons 1 (cons 2 3)))
              (except-last-pair! (cons 1 2)))))
(test "except-last-pair errors" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (except-last-pair '())))
            (mitlib-error? (lambda () (except-last-pair 'x)))
            (mitlib-error? (lambda () (except-last-pair! '())))
            (mitlib-error? (lambda () (except-last-pair! 'x)))
            (mitlib-error? (lambda () (except-last-pair (circular-list 1 2))))))
(test "except-last-pair on a long list" 99999
      (length (except-last-pair (iota 100000))))

;; make-initialized-list, list-of-type?, vector-of-type?, del-ass*
(test "make-initialized-list" '((0 1 4 9) ())
      (list (make-initialized-list 4 (lambda (i) (* i i)))
            (make-initialized-list 0 5)))
(test "make-initialized-list errors" '(#t #t)
      (list (mitlib-error? (lambda () (make-initialized-list -1 list)))
            (mitlib-error? (lambda () (make-initialized-list 3 5)))))
(test "list-of-type?" '(#t #f #f #t #f)
      (list (list-of-type? '(1 2 3) number?) (list-of-type? '(1 a 3) number?)
            (list-of-type? '(1 2 . 3) number?) (list-of-type? '() number?)
            (list-of-type? 5 number?)))
(test "vector-of-type?" '(#t #f #f #t)
      (list (vector-of-type? #(1 2) number?) (vector-of-type? #(1 a) number?)
            (vector-of-type? '(1) number?) (vector-of-type? #() number?)))
(test "del-assq, del-assv and del-assoc remove every match"
      '(((a . 1) (c . 3)) ((1 . a) (3 . d)) (("a" . 1)) ((b . 3)) ())
      (list (del-assq 'b '((a . 1) (b . 2) (c . 3) (b . 4)))
            (del-assv 2 '((1 . a) (2 . b) (2 . c) (3 . d)))
            (del-assoc "b" '(("a" . 1) ("b" . 2)))
            (del-assq 'a '((a . 1) (a 2) (b . 3)))
            (del-assq 'b '())))
(test "del-assq returns a fresh list" '(#f #t)
      (let* ((l (list (list 'a 1) (list 'b 2))) (r (del-assq 'c l)))
        (list (eq? r l) (eq? (car r) (car l)))))
(test "del-assq! and friends splice out matches"
      '((((b . 2)) ((a . 1) (b . 2))) () (("y" . 3)))
      (list (let* ((l (list (cons 'a 1) (cons 'b 2) (cons 'a 3)))
                   (r (del-assq! 'a l)))
              (list r l))
            (del-assv! 1 (list (cons 1 2)))
            (del-assoc! "x" (list (cons "x" 2) (cons "y" 3)))))
(test "del-ass procedures validate the whole alist" '(#t #t #t #t)
      (list (mitlib-error? (lambda () (del-assq 'b 'x)))
            (mitlib-error? (lambda () (del-assq 'a '((a . 1) x))))
            (mitlib-error? (lambda () (del-assq 'a '((a . 1) (b . 2) . x))))
            (mitlib-error? (lambda () (del-assq! 'a '(1))))))

;; Vectors
(test "make-initialized-vector" '(#(0 1 4 9) #())
      (list (make-initialized-vector 4 (lambda (i) (* i i)))
            (make-initialized-vector 0 3)))
(test "make-initialized-vector errors" '(#t #t #t)
      (list (mitlib-error? (lambda () (make-initialized-vector -1 list)))
            (mitlib-error? (lambda () (make-initialized-vector 1.0 list)))
            (mitlib-error? (lambda () (make-initialized-vector 2 3)))))
(test "vector-binary-search takes (vector key<? unwrap-key key)"
      '(5 #f 1 7 #f #f (3 . b) #f "banana")
      (let ((id (lambda (x) x)))
        (list (vector-binary-search #(1 3 5 7) < id 5)
              (vector-binary-search #(1 3 5 7) < id 4)
              (vector-binary-search #(1 3 5 7) < id 1)
              (vector-binary-search #(1 3 5 7) < id 7)
              (vector-binary-search #(1 3 5 7) < id 8)
              (vector-binary-search #() < id 7)
              (vector-binary-search #((1 . a) (3 . b) (5 . c)) < car 3)
              (vector-binary-search #((1 . a) (3 . b) (5 . c)) < car 4)
              (vector-binary-search (vector "apple" "banana" "cherry")
                                    string<? id "banana"))))
(test "vector-binary-search probes like MIT"
      '((9 7) (7 9) (9 11) (9 9) (9 9))
      (let ((log '()))
        (vector-binary-search #(1 3 5 7 9 11 13)
                              (lambda (a b) (set! log (cons (list a b) log)) (< a b))
                              (lambda (x) x) 9)
        (reverse log)))
(test "vector-binary-search errors" '(#t #t #t)
      (list (mitlib-error? (lambda () (vector-binary-search '(1 2) < car 5)))
            (mitlib-error? (lambda () (vector-binary-search #(1 3) 5 - (lambda (x) x))))
            (mitlib-error? (lambda () (vector-binary-search #(1 3) 3 -)))))
(test "subvector, vector-head and vector-tail"
      '(#(b c) #(a b c d e) #() #(a b) #() #(c d) #())
      (list (subvector #(a b c d e) 1 3) (subvector #(a b c d e) 0 5)
            (subvector #(a b c d e) 2 2) (vector-head #(a b c d) 2)
            (vector-head #(a b c d) 0) (vector-tail #(a b c d) 2)
            (vector-tail #(a b c d) 4)))
(test "subvector errors" '(#t #t #t #t #t #t #t)
      (list (mitlib-error? (lambda () (subvector #(a b c d e) 3 2)))
            (mitlib-error? (lambda () (subvector #(a b c d e) 0 6)))
            (mitlib-error? (lambda () (subvector #(a b c d e) -1 2)))
            (mitlib-error? (lambda () (subvector '(a) 0 0)))
            (mitlib-error? (lambda () (vector-head #(a b c d) 5)))
            (mitlib-error? (lambda () (vector-tail #(a b c d) 5)))
            (mitlib-error? (lambda () (vector-tail '(1) 0)))))
(test "vector-grow" '(5 #(a b c) #(a b c) #f)
      (let* ((v (vector 'a 'b 'c)) (g (vector-grow v 5)))
        (list (vector-length g) (subvector g 0 3) (vector-grow v 3)
              (eq? v (vector-grow v 3)))))
(test "vector-grow errors" '(#t #t #t)
      (list (mitlib-error? (lambda () (vector-grow #(a b c) 2)))
            (mitlib-error? (lambda () (vector-grow '(a) 2)))
            (mitlib-error? (lambda () (vector-grow #(1 2) 'x)))))
(test "vector-first and vector-last" '(1 3 #t #t)
      (list (vector-first #(1 2 3)) (vector-last #(1 2 3))
            (mitlib-error? (lambda () (vector-first #())))
            (mitlib-error? (lambda () (vector-last #())))))
(test "vector-fill! clears an empty-list range without touching neighbors"
      '#(a () () d)
      (let ((v (vector 'a 'b 'c 'd)))
        (vector-fill! v '() 1 3)
        (vector-fill! v '() 0 0)
        (vector-fill! v '() 4 4)
        v))
(test "subvector->list and subvector-fill!" '((b c) #(1 x x 4 5) #t #t)
      (list (subvector->list #(a b c d) 1 3)
            (let ((v (vector 1 2 3 4 5))) (subvector-fill! v 1 3 'x) v)
            (mitlib-error? (lambda () (subvector->list #(a b c d) 1 5)))
            (mitlib-error? (lambda () (subvector-fill! (vector 1 2) 1 0 'x)))))
(test "subvector-move-left! and subvector-move-right!"
      '(#(a b 2 3 e) #(a b 2 3 e) #(2 3 4 4 5) #(1 1 2 3 5) #(1 1 1 1 5))
      (list (let ((w (vector 'a 'b 'c 'd 'e)))
              (subvector-move-left! (vector 1 2 3 4 5) 1 3 w 2) w)
            (let ((w (vector 'a 'b 'c 'd 'e)))
              (subvector-move-right! (vector 1 2 3 4 5) 1 3 w 2) w)
            (let ((v (vector 1 2 3 4 5))) (subvector-move-left! v 1 4 v 0) v)
            (let ((v (vector 1 2 3 4 5))) (subvector-move-right! v 0 3 v 1) v)
            (let ((v (vector 1 2 3 4 5))) (subvector-move-left! v 0 3 v 1) v)))
(test "subvector-move errors" '(#t #t #t #t)
      (list (mitlib-error? (lambda () (subvector-move-left! (vector 1 2) 0 3 (vector 1 2 3) 0)))
            (mitlib-error? (lambda () (subvector-move-left! (vector 1 2) 0 2 (vector 1 2 3) 2)))
            (mitlib-error? (lambda () (subvector-move-right! (vector 1 2) 0 2 '(1 2 3) 0)))
            (mitlib-error? (lambda () (subvector-move-right! (vector 1 2) 0 2 (vector 1 2 3) -1)))))

;; Streams
(define (mitlib-integers n) (cons-stream n (mitlib-integers (+ n 1))))
(test "cons-stream delays its second operand and forces it once" '(1 11)
      (let* ((n 0)
             (s (cons-stream (begin (set! n (+ n 1)) 'a)
                             (begin (set! n (+ n 10)) '())))
             (before n))
        (stream-cdr s)
        (stream-cdr s)
        (list before n)))
(test "stream-pair?" '(#t #f #t #t #f #f)
      (list (stream-pair? (mitlib-integers 0)) (stream-pair? (cons 1 2))
            (stream-pair? (cons 1 (delay 2))) (stream-pair? (cons 1 (make-promise 2)))
            (stream-pair? '()) (stream-pair? 5)))
(test "stream-car, stream-cdr, stream-first and stream-rest" '(0 1 0 1 2 ())
      (let ((s (mitlib-integers 0)))
        (list (stream-car s) (stream-car (stream-cdr s)) (stream-first s)
              (stream-first (stream-rest s))
              (stream-first (stream-rest (stream 1 2)))
              (stream-rest (stream 1)))))
(test "stream accessors reject non-streams" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (stream-car '())))
            (mitlib-error? (lambda () (stream-cdr '())))
            (mitlib-error? (lambda () (stream-car (cons 1 2))))
            (mitlib-error? (lambda () (stream-first '())))
            (mitlib-error? (lambda () (stream-rest (cons 1 2))))))
(test "empty streams" '(#t #t #f #f () #t)
      (list (stream-null? '()) (empty-stream? the-empty-stream)
            (stream-null? (stream 1)) (empty-stream? 5) the-empty-stream
            (null? (stream))))
(test "stream-head and stream-tail" '((0 1 2 3 4) () () 10 (3))
      (let ((s (mitlib-integers 0)))
        (list (stream-head s 5) (stream-head s 0) (stream-tail (stream 1 2) 2)
              (stream-car (stream-tail s 10))
              (stream->list (stream-tail (stream 1 2 3) 2)))))
(test "stream-head and stream-tail errors" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (stream-head (stream 1 2) 3)))
            (mitlib-error? (lambda () (stream-head (stream 1 2) -1)))
            (mitlib-error? (lambda () (stream-head (stream 1 2) 1.0)))
            (mitlib-error? (lambda () (stream-tail (stream 1 2) 3)))
            (mitlib-error? (lambda () (stream-tail '(1 2) 1)))))
(test "stream-ref" '(7 #t #t)
      (list (stream-ref (mitlib-integers 0) 7)
            (mitlib-error? (lambda () (stream-ref (stream 1 2) 2)))
            (mitlib-error? (lambda () (stream-ref 5 0)))))
(test "stream, list->stream and stream->list" '((1 2 3) () (a b c) #t ())
      (list (stream->list (stream 1 2 3)) (stream->list (stream))
            (stream->list (list->stream '(a b c)))
            (stream-pair? (list->stream '(1)))
            (list->stream '())))
(test "list->stream is lazy about a dotted tail" '(a #t)
      (let ((s (list->stream '(a b . c))))
        (list (stream-car s)
              (mitlib-error? (lambda () (stream->list s))))))
(test "stream->list takes an optional count" '((0 1 2 3) (1 2) ())
      (list (stream->list (mitlib-integers 0) 4) (stream->list (stream 1 2) 4)
            (stream->list (stream 1 2 3) 0)))
(test "stream->list does not force beyond its count" '(ok)
      (stream->list (cons-stream 'ok (error "forced")) 1))
(test "stream->list captures each element before forcing its tail"
      '((1 2) (1 2) (9 2))
      (let ((make-mutating-stream
             (lambda ()
               (let ((s #f))
                 (set! s (cons-stream 1 (begin (set-car! s 9) (stream 2))))
                 s))))
        (list (stream->list (make-mutating-stream))
              (stream->list (make-mutating-stream) 2)
              (stream-head (make-mutating-stream) 2))))
(test "stream conversions preserve results across continuation re-entry"
      '(((1 2 3 4 5) (1 2 3 4 5))
        ((1 2 3 4 5) (1 2 3 4 5))
        ((1 2 3 4 5) (1 2 3 4 5)))
      (let ((check
             (lambda (convert)
               (let ((resume #f) (step 0) (results '()))
                 (let ((result
                        (convert
                         (cons-stream 1
                           (cons-stream 2
                             (cons-stream 3
                               (begin
                                 (call/cc (lambda (k) (set! resume k) #f))
                                 (stream 4 5))))))))
                   (set! results (cons result results))
                   (if (= step 0)
                       (begin (set! step 1) (resume #f))
                       (reverse results)))))))
        (list (check stream->list)
              (check (lambda (s) (stream->list s 5)))
              (check (lambda (s) (stream-head s 5))))))
(test "stream->list errors" '(#t #t #t #t)
      (list (mitlib-error? (lambda () (stream->list 5)))
            (mitlib-error? (lambda () (stream->list (cons-stream 1 2))))
            (mitlib-error? (lambda () (stream->list (stream 1) -1)))
            (mitlib-error? (lambda () (list->stream 'x)))))
(test "stream-length" '(3 0 #t #t)
      (list (stream-length (stream 1 2 3)) (stream-length (stream))
            (mitlib-error? (lambda () (stream-length (cons-stream 1 2))))
            (mitlib-error? (lambda () (stream-length '(1 2))))))
(test "stream-map, stream-filter and stream-for-each"
      '((0 2 4 6) (0 1 4 9) (11 22) (0 2 4 6) (2 4) (3 2 1) ((1 a) (2 b)))
      (let ((s (mitlib-integers 0)))
        (list (stream-head (stream-map + s s) 4)
              (stream-head (stream-map (lambda (x) (* x x)) s) 4)
              (stream->list (stream-map + (stream 1 2 3) (stream 10 20)))
              (stream-head (stream-filter even? s) 4)
              (stream->list (stream-filter even? (stream 1 2 3 4 5)))
              (let ((acc '()))
                (stream-for-each (lambda (x) (set! acc (cons x acc))) (stream 1 2 3))
                acc)
              (let ((acc '()))
                (stream-for-each (lambda (x y) (set! acc (cons (list x y) acc)))
                                 (stream 1 2 3) (stream 'a 'b))
                (reverse acc)))))
(test "stream-map and stream-filter on the empty stream" '(() ())
      (list (stream-map car '()) (stream-filter car '())))
(test "stream-map, stream-filter and stream-for-each reject non-streams" '(#t #t #t)
      (list (mitlib-error? (lambda () (stream-map + '(1 2))))
            (mitlib-error? (lambda () (stream-filter even? '(1 2))))
            (mitlib-error? (lambda () (stream-for-each display 5)))))
(test "stream-append" '((1 2 3) () (1 2 0 1) 5 1 #t)
      (list (stream->list (stream-append (stream 1 2) (stream 3) (stream)))
            (stream->list (stream-append))
            (stream-head (stream-append (stream 1 2) (mitlib-integers 0)) 4)
            (stream-append 5)
            (stream-car (stream-append (stream 1) 5))
            (mitlib-error? (lambda () (stream->list (stream-append (stream 1) 5))))))
(test "stream-append-map" '(1 1 2 2 3 3)
      (stream->list (stream-append-map (lambda (x) (stream x x)) (stream 1 2 3))))
(test "stream-accumulate is a right fold" '(6 (1 2 3) (1 (2 (3 z))) #t)
      (list (stream-accumulate + 0 (stream 1 2 3))
            (stream-accumulate cons '() (stream 1 2 3))
            (stream-accumulate list 'z (stream 1 2 3))
            (mitlib-error? (lambda () (stream-accumulate + 0 '(1))))))
(test "stream-accumulate observes earlier elements changed by callbacks"
      '((9 8 3) (9 2))
      (list (let* ((s (stream 1 2 3)) (middle (stream-cdr s)))
              (stream-accumulate
               (lambda (x acc)
                 (if (= x 3) (begin (set-car! s 9) (set-car! middle 8)))
                 (cons x acc))
               '() s))
            (let ((s #f))
              (set! s (cons-stream 1 (begin (set-car! s 9) (stream 2))))
              (stream-accumulate cons '() s))))
(test "stream-last and stream-last-pair" '(3 (3) #t #t)
      (list (stream-last (stream 1 2 3))
            (stream->list (stream-last-pair (stream 1 2 3)))
            (mitlib-error? (lambda () (stream-last (stream))))
            (mitlib-error? (lambda () (stream-last-pair (cons-stream 1 2))))))
(test "stream-truncate" '((0 1 2 3 4) (1 2 3))
      (list (stream->list (stream-truncate (mitlib-integers 0) (lambda (x) (> x 4))))
            (stream->list (stream-truncate (stream 1 2 3) (lambda (x) #f)))))
(test "stream operations reject invalid inputs at their boundaries" '(#t #t #t #t #t)
      (list (mitlib-error? (lambda () (stream-truncate 4 (lambda (x) #f))))
            (mitlib-error? (lambda () (stream->list
                                      (stream-truncate (cons-stream 1 2)
                                                       (lambda (x) #f)))))
            (mitlib-error? (lambda () (stream->list 4 0)))
            (mitlib-error? (lambda () (stream->list (cons 1 2) 0)))
            (mitlib-error? (lambda () (stream-write (stream 1)
                                                    (open-output-string)
                                                    (open-output-string))))))
(test "stream-write" '("{1 \"a\" 3}" "{}" "{a}" #t)
      (list (call-with-output-string (lambda (p) (stream-write (stream 1 "a" 3) p)))
            (call-with-output-string (lambda (p) (stream-write (stream) p)))
            (call-with-output-string
             (lambda (p) (parameterize ((current-output-port p)) (stream-write (stream 'a)))))
            (mitlib-error? (lambda () (stream-write (stream 1 2) 5)))))
(test "cons-stream*" '((1 2 3 4) (3 4) #t)
      (list (stream->list (cons-stream* 1 2 (stream 3 4)))
            (stream->list (cons-stream* (stream 3 4)))
            (stream-pair? (cons-stream* 1 2))))
(test "prime-numbers-stream" '(2 3 5 7 11 13 17 19 23 29)
      (stream-head prime-numbers-stream 10))
(test "long streams" '(10000 10000 10000 49995000 10000)
      (list (stream-ref (mitlib-integers 0) 10000)
            (length (stream-head (mitlib-integers 0) 10000))
            (stream-length (list->stream (iota 10000)))
            (stream-accumulate + 0 (list->stream (iota 10000)))
            (length (stream->list (stream-filter (lambda (x) #t)
                                                 (list->stream (iota 10000)))))))

;; Special forms
(test "named-lambda does not bind its name" '(8 #t)
      (list ((named-lambda (foo x) (* x 2)) 4)
            (mitlib-error? (lambda () ((named-lambda (mitlib-unbound-name x) (mitlib-unbound-name x)) 1)))))
(define mitlib-fluid 10)
(define (mitlib-get-fluid) mitlib-fluid)
(test "fluid-let rebinds for its dynamic extent" '((2 1) (20 10) 5)
      (list (let ((x 1)) (list (fluid-let ((x 2)) x) x))
            (list (fluid-let ((mitlib-fluid 20)) (mitlib-get-fluid)) (mitlib-get-fluid))
            (fluid-let () 5)))
(test "fluid-let swaps values on re-entry" '(30 10 31 10)
      (let ((k #f) (n 0) (log '()))
        (fluid-let ((mitlib-fluid 30))
          (call/cc (lambda (c) (set! k c)))
          (set! log (cons mitlib-fluid log))
          (set! mitlib-fluid (+ mitlib-fluid 1)))
        (set! log (cons mitlib-fluid log))
        (if (< n 1) (begin (set! n (+ n 1)) (k #f)))
        (reverse log)))
(test "fluid-let restores on an escape" 10
      (begin (guard (e (#t #f)) (fluid-let ((mitlib-fluid 7)) (error "escape")))
             mitlib-fluid))
(define-integrable (mitlib-square x) (* x x))
(test "define-integrable defines" 25 (mitlib-square 5))
(test "assert" '(ok "Assertion failed: (= 1 2)" "Assertion failed: #f \"ab\" 3")
      (list (begin (assert #t) (assert (> 5 3) "unused") 'ok)
            (mitlib-report (lambda () (assert (= 1 2))))
            (mitlib-report (lambda () (assert #f (string-append "a" "b") 3)))))

;; Miscellaneous
(test "write-line writes then ends the line" '("(1 \"a\" #\\b)\n" "\"x\"\ny\n")
      (list (call-with-output-string (lambda (p) (write-line '(1 "a" #\b) p)))
            (call-with-output-string
             (lambda (p) (parameterize ((current-output-port p)) (write-line "x") (write-line 'y))))))
(test "symbol-append" '(foobar || ab a1)
      (list (symbol-append 'foo 'bar) (symbol-append) (symbol-append 'a "b")
            (symbol-append 'a 1)))
(test "symbol<?" '(#t #f #f #t #t)
      (list (symbol<? 'a 'b) (symbol<? 'b 'a) (symbol<? 'a 'a)
            (mitlib-error? (lambda () (symbol<? 'a "b")))
            (mitlib-error? (lambda () (symbol<? 'a 'b 'c)))))
(test "char-ascii?" '(#t #t #f #f #t)
      (list (char-ascii? #\a) (char-ascii? #\x7f) (char-ascii? #\x80)
            (char-ascii? #\x100) (mitlib-error? (lambda () (char-ascii? 1)))))
(test "cube" '(27 8/27 3.375) (list (cube 3) (cube 2/3) (cube 1.5)))
(test "with-values" 3 (with-values (lambda () (values 1 2)) +))
(test "constant-procedure" '(5 5) (let ((k (constant-procedure 5))) (list (k) (k 1 2 3))))
(test "guarantee" '(5 "The object x, passed as an argument to foo, is not the correct type." "The object x is not the correct type.")
      (list (guarantee integer? 5 'foo)
            (mitlib-report (lambda () (guarantee integer? 'x 'foo)))
            (mitlib-report (lambda () (guarantee integer? 'x)))))
(test "MIT's hash-table/ names" '(1 none 1 (x) (1) 0 #t)
      (let ((h (make-equal-hash-table)))
        (hash-table/put! h 'a 1)
        (let* ((a (hash-table/get h 'a #f))
               (b (hash-table/get h 'b 'none))
               (n (hash-table/count h)))
          (hash-table/remove! h 'a)
          (hash-table/put! h 'x 1)
          (let ((keys (hash-table/key-list h)) (data (hash-table/datum-list h)))
            (hash-table/clear! h)
            (list a b n keys data (hash-table/count h)
                  (mitlib-error? (lambda () (hash-table/get h 'a))))))))

;; Timing
(test "runtime is CPU seconds as a flonum" '(#t #t)
      (let* ((a (runtime)) (b (runtime))) (list (inexact? a) (<= a b))))
(test "real-time is wall-clock milliseconds as a flonum" '(#t #t)
      (let ((t (real-time))) (list (inexact? t) (> t 1e12))))
(test "the tick clocks are exact" '(#t #t)
      (list (exact-nonnegative-integer? (real-time-clock))
            (exact-nonnegative-integer? (process-time-clock))))
(test "internal-time conversions" '(1.5 1500)
      (list (internal-time/ticks->seconds 1500) (internal-time/seconds->ticks 1.5)))
(test "with-timings returns the thunk's value after calling the receiver"
      '(done (#t #t #t))
      (let* ((got #f)
             (result (with-timings (lambda () 'done)
                                   (lambda (run gc real)
                                     (set! got (map exact-nonnegative-integer? (list run gc real)))
                                     'ignored))))
        (list result got)))
(test "with-timings passes multiple values through" '(1 2)
      (call-with-values (lambda () (with-timings (lambda () (values 1 2)) list)) list))

;; trace
(define (mitlib-traced-output thunk)
  (call-with-output-string
   (lambda (p) (parameterize ((trace-output-port p)) (thunk)))))
; The procedure numbers (MIT's hash numbers) depend on what was traced
; before; replace each with #.
(define (mitlib-unnumber s)
  (let loop ((i 0) (acc '()))
    (let ((j (string-search-forward "procedure " s i)))
      (if (not j)
          (apply string-append (reverse (cons (substring s i (string-length s)) acc)))
          (let skip ((k (+ j 10)))
            (if (and (< k (string-length s)) (char-numeric? (string-ref s k)))
                (skip (+ k 1))
                (loop k (cons "#" (cons (substring s i (+ j 10)) acc)))))))))
(define (mitlib-fact n) (if (= n 0) 1 (* n (mitlib-fact (- n 1)))))
(trace mitlib-fact)
(define mitlib-fact-trace (mitlib-traced-output (lambda () (mitlib-fact 2))))
(untrace mitlib-fact)
(test "trace reports entries and returns, recursion included"
      (string-append
       "[Entering #[compound-procedure # mitlib-fact]\n    Args: 2]\n"
       "[Entering #[compound-procedure # mitlib-fact]\n    Args: 1]\n"
       "[Entering #[compound-procedure # mitlib-fact]\n    Args: 0]\n"
       "[1\n      <== #[compound-procedure # mitlib-fact]\n    Args: 0]\n"
       "[1\n      <== #[compound-procedure # mitlib-fact]\n    Args: 1]\n"
       "[2\n      <== #[compound-procedure # mitlib-fact]\n    Args: 2]\n")
      (mitlib-unnumber mitlib-fact-trace))
(test "untrace restores the procedure" '("" 6)
      (list (mitlib-traced-output (lambda () (mitlib-fact 3))) (mitlib-fact 3)))
(define (mitlib-rest a . rest) (list a rest))
(trace-entry mitlib-rest)
(test "trace-entry prints a rest parameter as one argument" #t
      (let ((out (mitlib-traced-output (lambda () (mitlib-rest 1 2 3)))))
        (and (string-search-forward "    Args: 1\n          (2 3)]\n" out 0)
             (not (string-search-forward "<==" out 0))
             #t)))
(untrace-entry mitlib-rest)
(trace-exit mitlib-rest)
(test "trace-exit prints only the return" #t
      (let ((out (mitlib-traced-output (lambda () (mitlib-rest 1)))))
        (and (string-search-forward "[(1 ())\n      <== " out 0)
             (not (string-search-forward "Entering" out 0))
             #t)))
(trace-entry mitlib-rest)
(untrace-exit mitlib-rest)
(test "untrace-exit keeps entry tracing" #t
      (let ((out (mitlib-traced-output (lambda () (mitlib-rest 1)))))
        (and (string-search-forward "Entering" out 0)
             (not (string-search-forward "<==" out 0))
             #t)))
(untrace)
(test "untrace with no argument untraces everything" ""
      (mitlib-traced-output (lambda () (mitlib-rest 1))))
(define (mitlib-thunk) 'k)
(trace-both mitlib-thunk)
(test "a call without arguments has no Args line" #t
      (let ((out (mitlib-traced-output mitlib-thunk)))
        (and (string-search-forward "mitlib-thunk]]\n[k\n      <== " out 0) #t)))
(untrace mitlib-thunk)
(define (mitlib-long) (iota 30))
(trace mitlib-long)
(test "trace truncates long values like MIT" #t
      (let ((out (mitlib-traced-output mitlib-long)))
        (and (string-search-forward
              "[(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28...\n"
              out 0)
             #t)))
(untrace mitlib-long)
(define (mitlib-loop n) (if (= n 0) 'done (mitlib-loop (- n 1))))
(trace-entry mitlib-loop)
(test "trace-entry of a loop reports each call" '(done 4)
      (let* ((r #f)
             (out (mitlib-traced-output (lambda () (set! r (mitlib-loop 3))))))
        (list r (let count ((i 0) (n 0))
                  (let ((j (string-search-forward "[Entering" out i)))
                    (if j (count (+ j 1) (+ n 1)) n))))))
(untrace mitlib-loop)
(test "tracing a builtin does not trace the tracer"
      '(1 "[Entering #[compiled-procedure # car]\n    Args: (1 2)]\n[1\n      <== #[compiled-procedure # car]\n    Args: (1 2)]\n")
      (let ((out (open-output-string)) (r #f))
        (parameterize ((trace-output-port out))
          (trace car)
          (set! r (car '(1 2)))
          (untrace car))
        (list r (mitlib-unnumber (get-output-string out)))))
(test "trace and untrace errors" '(#t #t #t)
      (list (mitlib-error? (lambda () (untrace mitlib-fact)))
            (let ((five 5)) (mitlib-error? (lambda () (trace five))))
            (let ((five 5)) (mitlib-error? (lambda () (untrace-entry five))))))
(test "trace of an escaping procedure prints only the entry" #t
      (let ((boom (lambda () (car 5))))
        (trace boom)
        (let ((out (mitlib-traced-output (lambda () (guard (e (#t #f)) (boom))))))
          (untrace boom)
          (and (string-search-forward "Entering" out 0)
               (not (string-search-forward "<==" out 0))
               #t))))
(test "trace of a local binding" '(4 #t)
      (let ((double (lambda (x) (* 2 x))))
        (trace double)
        (let* ((r #f) (out (mitlib-traced-output (lambda () (set! r (double 2))))))
          (untrace double)
          (list r (and (string-search-forward "compound-procedure" out 0) #t)))))

;; pp
(define (mitlib-pp object . options)
  (call-with-output-string (lambda (p) (apply pp object p options))))
(test "pp prints what fits flat" '("(1 2 3)\n" "\"string\"\n" "sym\n" "#(1 2 3)\n" "()\n" "'x\n" "`(a ,b ,@c)\n")
      (map mitlib-pp (list '(1 2 3) "string" 'sym '#(1 2 3) '() ''x '`(a ,b ,@c))))
(test "pp breaks code like MIT"
      (string-append
       "(define (f x)\n"
       "  (let ((y (* x x)) (z (+ x x)))\n"
       "    (if (> y z)\n"
       "        (list y z)\n"
       "        (begin (display \"z is larger than y in this case\")\n"
       "               (newline)\n"
       "               (list z y)))))\n")
      (mitlib-pp '(define (f x) (let ((y (* x x)) (z (+ x x))) (if (> y z) (list y z) (begin (display "z is larger than y in this case") (newline) (list z y)))))))
(test "pp forces if, cond, and, or and procedure bodies onto lines"
      '("(if a\n    b\n    c)\n" "(lambda (x)\n  x)\n" "(define x\n  1)\n"
        "(let loop ((i 0))\n  (loop i))\n" "(case x\n  (else 1))\n" "(lambda (x))\n"
        "(begin a b)\n" "(1 (if a b c))\n")
      (map mitlib-pp '((if a b c) (lambda (x) x) (define x 1) (let loop ((i 0)) (loop i))
                       (case x (else 1)) (lambda (x)) (begin a b) (1 (if a b c)))))
(test "pp aligns a long combination under its first argument"
      (string-append "(aaaaaaaaaa bbbbbbbbbbb\n            ccccccccccc\n            ddddddddddd\n"
                     "            eeeeeeeeeee\n            fffffffffff\n            ggggggggggg)\n")
      (mitlib-pp '(aaaaaaaaaa bbbbbbbbbbb ccccccccccc ddddddddddd eeeeeeeeeee fffffffffff ggggggggggg)))
(test "pp lays out data as a table"
      '("#(0  1  2  3  4  5  6  7  8  9  10 11 12 13 14\n  15 16 17 18 19 20 21 22 23 24 25 26 27 28 29)\n"
        "(0  1  2  3  4  5  6  7  8  9  10 11 12 13 14\n 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29)\n")
      (list (mitlib-pp (list->vector (iota 30)))
            (mitlib-pp (iota 30) #f)))
(test "pp takes as-code? and indentation" '("(1 2 (quote a))\n" "    (if a\n        b\n        c)\n")
      (list (mitlib-pp '(1 2 'a) #f) (mitlib-pp '(if a b c) #t 4)))
(test "pp prints a dotted tail" "(f \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\n   .\n   \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\")\n"
      (mitlib-pp (cons 'f (cons (make-string 40 #\a) (make-string 40 #\b)))))
(test "pp writes circular structure instead of looping" #t
      (let ((c (list 1 2 3)))
        (set-cdr! (cddr c) c)
        (string? (mitlib-pp c))))
(test "pp follows a record with its fields" "#[mitlib-point 1]\n(x 1)\n(y (a b))\n"
      (let ()
        (define-record-type mitlib-point (make-mitlib-point x y) mitlib-point?
          (x mitlib-point-x) (y mitlib-point-y))
        (let ((out (mitlib-pp (make-mitlib-point 1 '(a b)))))
          ;; The record's hash number varies; normalize it.
          (let ((i (string-search-forward " " out 0))
                (j (string-search-forward "]" out 0)))
            (string-append (substring out 0 (+ i 1)) "1"
                           (substring out j (string-length out)))))))
(test "pp to the current output port" "(a b)\n"
      (call-with-output-string
       (lambda (p) (parameterize ((current-output-port p)) (pp '(a b))))))
(test "pp errors" '(#t #t)
      (list (mitlib-error? (lambda () (pp '(a) 5)))
            (mitlib-error? (lambda () (pp)))))

;;; ============================================================================
;;; Primitive arity (checked from primitive_table.c) and procedure-arity
;;; ============================================================================

(define (arity-test-message thunk)
  (guard (e (#t (if (error-object? e) (error-object-message e) e)))
    (thunk)))
;; The message with the procedure's hash number, which depends on what was
;; hashed before, replaced by N.
(define (arity-test-normalized thunk)
  (let ((message (arity-test-message thunk)))
    (let ((i (and (string? message)
                  (string-search-forward "compiled-procedure " message 0))))
      (if (not i)
          message
          (let* ((start (+ i 19))
                 (end (let loop ((j start))
                        (if (and (< j (string-length message))
                                 (char-numeric? (string-ref message j)))
                            (loop (+ j 1))
                            j))))
            (string-append (substring message 0 start) "N"
                           (substring message end (string-length message))))))))
(define (arity-message name argc requirement)
  (string-append "The procedure #[compiled-procedure N (\"" name "\") " name
                 "] has been called with " argc "; it requires " requirement
                 "."))
(test "arity errors from the primitive table, across modules"
      (list (arity-message "car" "0 arguments" "exactly 1 argument")
            (arity-message "cons" "3 arguments" "exactly 2 arguments")
            (arity-message "vector-set!" "2 arguments" "exactly 3 arguments")
            (arity-message "string-ref" "3 arguments" "exactly 2 arguments")
            (arity-message "char-upcase" "0 arguments" "exactly 1 argument")
            (arity-message "sqrt" "2 arguments" "exactly 1 argument")
            (arity-message "atan" "3 arguments" "between 1 and 2 arguments")
            (arity-message "make-rectangular" "1 argument"
                           "exactly 2 arguments")
            (arity-message "quotient" "1 argument" "exactly 2 arguments")
            (arity-message "exact->inexact" "2 arguments" "exactly 1 argument")
            (arity-message "open-input-string" "4 arguments"
                           "between 1 and 3 arguments")
            (arity-message "hash-table-exists?" "1 argument"
                           "exactly 2 arguments")
            (arity-message "bytevector-copy!" "6 arguments"
                           "between 3 and 5 arguments")
            (arity-message "pair?" "2 arguments" "exactly 1 argument")
            (arity-message "list-tail" "1 argument" "exactly 2 arguments")
            (arity-message "cadr" "2 arguments" "exactly 1 argument")
            (arity-message "string-upcase" "0 arguments" "exactly 1 argument")
            (arity-message "char-ready?" "2 arguments"
                           "between 0 and 1 arguments")
            (arity-message "eof-object" "1 argument" "exactly 0 arguments"))
      (map arity-test-normalized
           (list (lambda () (car))
                 (lambda () (cons 1 2 3))
                 (lambda () (vector-set! (vector 1) 0))
                 (lambda () (string-ref "abc" 0 1))
                 (lambda () (char-upcase))
                 (lambda () (sqrt 4 4))
                 (lambda () (atan 1 1 1))
                 (lambda () (make-rectangular 1))
                 (lambda () (quotient 7))
                 (lambda () (exact->inexact 1 2))
                 (lambda () (open-input-string "a" 0 1 2))
                 (lambda () (hash-table-exists? (make-equal-hash-table)))
                 (lambda () (bytevector-copy! (bytevector 1) 0 (bytevector 2)
                                              0 1 9))
                 (lambda () (pair? 1 2))
                 (lambda () (list-tail '(1)))
                 (lambda () (cadr '(1 2) 3))
                 (lambda () (string-upcase))
                 (lambda () (char-ready? (current-input-port) 1))
                 (lambda () (eof-object 1)))))
(test "arity errors when the primitive is applied first-class"
      (list (arity-message "car" "2 arguments" "exactly 1 argument")
            (arity-message "vector-ref" "0 arguments" "exactly 2 arguments")
            (arity-message "%member" "1 argument" "exactly 2 arguments")
            (arity-message "string-length" "2 arguments"
                           "exactly 1 argument"))
      (map arity-test-normalized
           (list (lambda () (apply car '((1) (2))))
                 (lambda () (apply vector-ref '()))
                 (lambda () (%member 1))
                 (lambda () (let ((f string-length)) (f "a" "b"))))))
(test "variadic primitives with a minimum report it as MIT does"
      (list (arity-message "-" "0 arguments" "at least 1 argument")
            (arity-message "/" "0 arguments" "at least 1 argument")
            (arity-message "char<?" "1 argument" "at least 2 arguments")
            (arity-message "string=?" "0 arguments" "at least 2 arguments"))
      (map arity-test-normalized
           (list (lambda () (-)) (lambda () (/))
                 (lambda () (char<? #\a)) (lambda () (string=?)))))
(test "variadic primitives take any number of arguments" '(0 10 () (1 2 3 4))
      (list (+) (apply + '(1 1 1 1 1 1 1 1 1 1)) (append) (list 1 2 3 4)))
(test "procedure-arity of primitives"
      '((1 . 1) (2 . 2) (0 . #f) (1 . #f) (1 . 2) (2 . 2) (1 . 3) (3 . 5)
        (1 . 1) (2 . 2))
      (map procedure-arity
           (list car cons + - number->string vector-ref string-copy
                 bytevector-copy! call/cc call-with-values)))
(test "procedure-arity of closures"
      '((0 . 0) (2 . 2) (1 . #f) (0 . #f) (3 . 3))
      (list (procedure-arity (lambda () 1))
            (procedure-arity (lambda (a b) a))
            (procedure-arity (lambda (a . rest) a))
            (procedure-arity (lambda args args))
            (let ()
              (define (three a b c) (list a b c))
              (procedure-arity three))))
(test "procedure-arity of optional procedures"
      '((0 . 2) (1 . 3) (1 . #f) (1 . 2) (1 . 2) (1 . 3))
      (let* ((a (lambda (#!optional x y) x))
             (b (lambda (x #!optional y z) x))
             (c (lambda (x #!optional y #!rest rest) rest))
             (d (lambda (x #!optional y) x))
             (e (eval '(lambda (x #!optional y) x)
                      (interaction-environment)))
             (f (let-syntax ((make (syntax-rules ()
                                      ((_) (lambda (x #!optional y z) x)))))
                  (make))))
        (gc-flip)
        (map procedure-arity (list a b c d e f))))
(test "optional procedure argument errors report the accepted range"
      '(#t #t #t #t)
      (let ((f (lambda (x #!optional y) x)))
        (map (lambda (thunk)
               (let ((message (arity-test-message thunk)))
                 (and (string? message)
                      (if (string-search-forward
                           "requires between 1 and 2 arguments." message 0)
                          #t #f))))
             (list (lambda () (f))
                   (lambda () (f 1 2 3))
                   (lambda () (apply f '(1 2 3)))
                   (lambda ()
                     (let () ((lambda (x #!optional y) x) 1 2 3)))))))
(test "procedure-arity of stdlib procedures and continuations"
      '((2 . #f) (0 . #f) #t)
      (list (procedure-arity map)
            (call/cc procedure-arity)
            (pair? (procedure-arity procedure-arity))))
(test "procedure-arity rejects a non-procedure"
      (list "procedure-arity: not a procedure"
            (arity-message "procedure-arity" "0 arguments"
                           "exactly 1 argument"))
      (map arity-test-normalized
           (list (lambda () (procedure-arity 5))
                 (lambda () (procedure-arity)))))

;;; ============================================================================
;;; Error messages of the VM's arithmetic and comparison opcodes
;;; ============================================================================

;; The VM compiles calls of +, <, =, zero?, vector-ref ... to opcodes. Their
;; errors are worded as the primitives word them, which is what a first-class
;; call (and the interpreter) reports, so both engines say the same thing.

(section "Opcode error messages")

(define (op-msg thunk)
  (guard (e ((error-object? e) (condition/report-string e))
            (#t (list 'non-error e)))
    (thunk)))
(define %op-bad 'a)
(define %op-big (expt 10 30))

(test "+ with a symbol" "The object a, passed as the second argument to integer-add, is not the correct type." (op-msg (lambda () (+ 1.5 %op-bad))))
(test "- with a symbol" "The object a, passed as the second argument to integer-subtract, is not the correct type." (op-msg (lambda () (- 1 %op-bad))))
(test "* with a symbol" "The object a, passed as the second argument to integer-multiply, is not the correct type." (op-msg (lambda () (* 2 %op-bad))))
(test "/ with a symbol" "The object a, passed as the second argument to /, is not the correct type." (op-msg (lambda () (/ 1 %op-bad))))
(test "/ of a ratio by zero" "Division by zero signalled by /." (op-msg (lambda () (/ 1/2 0))))
(test "/ of a bignum by zero" "Division by zero signalled by /." (op-msg (lambda () (/ %op-big 0))))
(test "modulo with a symbol" "The object a, passed as the second argument to integer-remainder, is not the correct type."
      (op-msg (lambda () (modulo 5 %op-bad))))
(test "modulo of a flonum" "The object 5.5, passed as an argument to modulo, is not an integer."
      (op-msg (lambda () (modulo 5.5 2))))
(test "< with a symbol" "The object a, passed as the second argument to integer-less?, is not the correct type." (op-msg (lambda () (< 1 %op-bad))))
(test ">= with a symbol" "The object a, passed as the second argument to integer-less?, is not the correct type." (op-msg (lambda () (>= 1 %op-bad))))
(test "= with a symbol" "The object a, passed as the second argument to integer-equal?, is not the correct type." (op-msg (lambda () (= 1 %op-bad))))
(test "zero? of a symbol" "The object a, passed as the first argument to integer-equal?, is not the correct type." (op-msg (lambda () (zero? %op-bad))))
(test "abs of a symbol" "abs: not a real number" (op-msg (lambda () (abs %op-bad))))
(test "< in a test position" "The object a, passed as the first argument to integer-less?, is not the correct type."
      (op-msg (lambda () (if (< %op-bad 1) 1 2))))
(test "= in a test position" "The object a, passed as the first argument to integer-equal?, is not the correct type."
      (op-msg (lambda () (if (= %op-bad 1) 1 2))))
(test "zero? in a test position" "The object a, passed as the first argument to integer-equal?, is not the correct type."
      (op-msg (lambda () (if (zero? %op-bad) 1 2))))
(test "vector-ref with a symbol index" "The object x, passed as the second argument to vector-ref, is not the correct type."
      (op-msg (lambda () (vector-ref (vector 1) 'x))))
(test "vector-set! with a flonum index" "The object 0.0, passed as the second argument to vector-set!, is not the correct type."
      (op-msg (lambda () (vector-set! (vector 1) 0.0 'v))))
(test "duplicate do variables" "lambda: invalid formals"
      (op-msg (lambda () (eval '(do ((k 1) (k 2)) (#t 0))
                               (interaction-environment)))))

;;; ============================================================================
;;; Unassigned variables
;;; ============================================================================

;; A letrec/letrec*/named-let variable or internal definition is bound, but
;; unassigned, until its initializer has run. Reading it then is the error
;; "Unassigned variable: NAME" (MIT Scheme's), not a placeholder value.

(section "Unassigned variables")

(define (ua-msg thunk)
  (guard (e ((error-object? e) (error-object-message e))
            (#t (list 'non-error e)))
    (thunk)))

(test "letrec*: an init's assignment to an earlier variable stays" 9
      (letrec* ((x 1) (y (set! x 9))) x))
(test "letrec*: each init sees the ones before it" '(1 2 3)
      (letrec* ((a 1) (b (+ a 1)) (c (+ b 1))) (list a b c)))
(test "letrec*: body definitions are local to the body" '(5 1)
      (letrec* ((a 1)) (define b 5) (list b a)))
(test "letrec*: forward reference" "Unassigned variable: b"
      (ua-msg (lambda () (letrec* ((a (lambda () b)) (c (a)) (b 1)) c))))
(define (%ua-through-macro)
  (define-syntax get-y (syntax-rules () ((_) y)))
  (define x (get-y))
  (define y 2)
  x)
(test "an early read through a macro names the variable, not its alias" "y"
      (let ((m (ua-msg %ua-through-macro)))
        (and (string? m)
             (substring m (- (string-length m) 1) (string-length m)))))
(test "letrec: forward reference" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x y) (y 1)) x))))
(test "letrec: self reference" "Unassigned variable: x"
      (ua-msg (lambda () (letrec ((x (+ x 1))) x))))
(test "letrec: reference inside a constructor" "Unassigned variable: x"
      (ua-msg (lambda () (letrec ((v (vector 1 x)) (x 2)) v))))
(test "letrec: through a procedure called early" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((f (lambda () y)) (z (f)) (y 1)) z))))
(test "letrec: unassigned in operator position" "Unassigned variable: g"
      (ua-msg (lambda () (letrec ((x (g)) (g (lambda () 1))) x))))
(test "letrec: in a test position" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x (if y 1 2)) (y #t)) x))))
(test "letrec: read by map's procedure" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x (map (lambda (i) y) '(1 2))) (y 1)) x))))
(test "letrec: read by apply's procedure" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x (apply (lambda () y) '())) (y 1)) x))))
(test "letrec: mutual recursion still works" #t
      (letrec ((ev? (lambda (n) (if (= n 0) #t (od? (- n 1)))))
               (od? (lambda (n) (if (= n 0) #f (ev? (- n 1))))))
        (ev? 100)))
(test "letrec: closure over a later binding" 1
      (letrec ((x (lambda () y)) (y 1)) (x)))
(test "letrec: earlier binding visible to a later init" 2
      (letrec ((a 1) (b (+ a 1))) b))
(test "letrec: nested, inner forward reference" "Unassigned variable: z"
      (ua-msg (lambda () (letrec ((x (letrec ((y z) (z 1)) y))) x))))
(test "letrec: inner binding shadows an assigned outer one"
      "Unassigned variable: x"
      (ua-msg (lambda () (letrec ((x 1)) (letrec ((y x) (x 2)) y)))))
(test "letrec: the variable escapes once assigned" 5
      (let ((p (letrec ((x (lambda () y)) (y 5)) x))) (p)))
(test "letrec*: forward reference through a procedure"
      "Unassigned variable: b"
      (ua-msg (lambda () (letrec* ((a (lambda () b)) (c (a)) (b 1)) c))))
(test "letrec*: sequential inits" '(1 2 3)
      (letrec* ((a 1) (b (+ a 1)) (c (+ b 1))) (list a b c)))
(test "letrec*: forward reference" "Unassigned variable: y"
      (ua-msg (lambda () (letrec* ((x y) (y 1)) x))))
(test "a macro's renamed reference reports the variable's own name"
      "Unassigned variable: w"
      (ua-msg (lambda ()
                (letrec ((z (let-syntax ((m (syntax-rules () ((_) w))))
                              (m)))
                         (w 2))
                  z))))

(test "set! of an unassigned variable" 5
      (letrec ((x (begin (set! x 5) x))) x))
(test "set! of an unassigned variable, then the init assigns" 7
      (letrec ((x (begin (set! x 5) 7))) x))
(test "set! through a procedure before the init" 5
      (letrec ((f (lambda () (set! y 5) y)) (z (f)) (y z)) y))

(define (ua-define-self) (define a (+ a 1)) a)
(test "internal define: self reference" "Unassigned variable: a"
      (ua-msg ua-define-self))
(define (ua-define-later) (define a 1) (define b (+ b a)) b)
(test "internal define: later self reference" "Unassigned variable: b"
      (ua-msg ua-define-later))
(define (ua-define-forward) (define (a) c) (define b (a)) (define c 2) b)
(test "internal define: forward reference through a procedure"
      "Unassigned variable: c" (ua-msg ua-define-forward))
(define (ua-define-direct) (define a b) (define b 2) a)
(test "internal define: direct forward reference" "Unassigned variable: b"
      (ua-msg ua-define-direct))
(define (ua-define-param x) (define x (+ x 1)) x)
(test "internal define shadows a parameter" "Unassigned variable: x"
      (ua-msg (lambda () (ua-define-param 1))))
(define (ua-define-param2 x) (define (g) x) (define y (g)) (define x 10) y)
(test "internal define shadows a parameter, read through a procedure"
      "Unassigned variable: x" (ua-msg (lambda () (ua-define-param2 1))))
(define (ua-define-param3 x) (define (g) x) (define x 10) (g))
(test "internal define of a parameter, read after" 10 (ua-define-param3 1))
(test "internal define in let ()" "Unassigned variable: c"
      (ua-msg (lambda ()
                (let () (define a 1) (define b (lambda () c)) (define c (b))
                  c))))
(test "internal define in a let body shadowing its variable"
      "Unassigned variable: x"
      (ua-msg (lambda () (let ((x 1)) (define x (+ x 1)) x))))
(test "internal define in a letrec body" "Unassigned variable: q"
      (ua-msg (lambda () (letrec ((p 1)) (define r q) (define q p) r))))
(define (ua-define-mutual n)
  (define (ev? n) (if (= n 0) #t (od? (- n 1))))
  (define (od? n) (if (= n 0) #f (ev? (- n 1))))
  (ev? n))
(test "internal defines: mutual recursion" #t (ua-define-mutual 10))
(define (ua-define-loop n)
  (define (loop i acc) (if (= i n) acc (loop (+ i 1) (+ acc i))))
  (define total (loop 0 0))
  total)
(test "internal defines: recursive helper then a use" 45 (ua-define-loop 10))
(define (ua-define-each-call flag)
  (define (get) v)
  (define w (if flag (get) 'skipped))
  (define v 'set)
  (list w (get)))
(test "internal defines are unassigned again on each call"
      (list '(skipped set) "Unassigned variable: v" '(skipped set))
      (list (ua-define-each-call #f)
            (ua-msg (lambda () (ua-define-each-call #t)))
            (ua-define-each-call #f)))

(test "named let" 3 (let loop ((i 0)) (if (< i 3) (loop (+ i 1)) i)))
(test "named let: name not visible to the inits" "symbol"
      (let ((loop 'symbol))
        (let loop ((x (symbol->string loop))) x)))
(test "do loop" '(3 (2 1 0))
      (do ((i 0 (+ i 1)) (acc '() (cons i acc))) ((= i 3) (list i acc))))

(test "error object: message and irritants"
      '(#t "Unassigned variable: y" ())
      (guard (e (#t (list (error-object? e) (error-object-message e)
                          (error-object-irritants e))))
        (letrec ((x y) (y 1)) x)))
(test "condition/report-string" "Unassigned variable: y"
      (guard (e (#t (condition/report-string e)))
        (letrec ((x y) (y 1)) x)))
(test "with-exception-handler sees the error" "Unassigned variable: y"
      (call-with-current-continuation
       (lambda (k)
         (with-exception-handler
          (lambda (e) (k (error-object-message e)))
          (lambda () (letrec ((x y) (y 1)) x))))))
(test "unbound is still an unbound variable" "Unbound variable: ua-nowhere"
      (ua-msg (lambda () ua-nowhere)))

;; Re-entering a letrec init with a continuation: the bindings assigned when
;; it was captured stay assigned.
(define ua-k #f)
(define ua-n 0)
(test "call/cc re-entry into a letrec init" '(3 12 12)
      (letrec ((a (call-with-current-continuation
                   (lambda (k) (set! ua-k k) 1)))
               (b (lambda () a)))
        (set! ua-n (+ ua-n 1))
        (if (< ua-n 3) (ua-k (+ ua-n 10)) (list ua-n a (b)))))
(define ua-r '())
(define ua-kk #f)
(test "call/cc re-entry into a middle letrec init" '((2 1 0) 7)
      (letrec ((f (lambda () g))
               (v (call-with-current-continuation
                   (lambda (k) (set! ua-kk k) 0)))
               (g 7))
        (set! ua-r (cons v ua-r))
        (if (< v 2) (ua-kk (+ v 1)) (list ua-r (f)))))
(test "letrec re-entry after a call with its own bindings" '(1 20 3 2)
      (let ((saved #f) (hits 0))
        (define (inner) (letrec ((z 7)) z))
        (letrec ((a 1)
                 (b (begin (inner)
                           (call/cc (lambda (k) (set! saved k) 2))))
                 (c 3))
          (set! hits (+ hits 1))
          (if (= hits 1)
              (begin (set! a 99) (saved 20))
              (list a b c hits)))))
(test "re-entry into nested letrec initializers" '(1 40 3 2)
      (let ((saved #f) (hits 0))
        (letrec ((a 1)
                 (b (letrec ((x 10)
                             (y (call/cc (lambda (k) (set! saved k) 20))))
                      (if (= y 20)
                          (begin (set! x 77) (+ x y))
                          (+ x y))))
                 (c 3))
          (set! hits (+ hits 1))
          (if (= hits 1)
              (begin (set! a 99) (saved 30))
              (list a b c hits)))))
(test "repeated letrec re-entry across collections" '(1 30 3 3)
      (let ((saved #f) (hits 0))
        (letrec ((a 1)
                 (b (begin
                      (letrec ((z 7)) z)
                      (call/cc (lambda (k) (set! saved k) 2))))
                 (c 3))
          (set! hits (+ hits 1))
          (cond ((= hits 1) (set! a 99) (gc-flip) (saved 20))
                ((= hits 2) (set! a 88) (gc-flip) (saved 30))
                (else (list a b c hits))))))
;; A continuation captured in an init, re-entered after the letrec failed
;; on an unassigned read: the later binding is still unassigned.
(define ua-k3 #f)
(define ua-tries 0)
(test "call/cc re-entry after an unassigned read"
      '("Unassigned variable: z" "Unassigned variable: z")
      (let ((msgs '()))
        (let ((m (ua-msg
                  (lambda ()
                    (letrec ((y (call-with-current-continuation
                                 (lambda (k) (set! ua-k3 k) 1)))
                             (w (list y z))
                             (z 2))
                      w)))))
          (set! msgs (cons m msgs))
          (set! ua-tries (+ ua-tries 1))
          (if (< ua-tries 2) (ua-k3 5))
          msgs)))

(test "eval inside a letrec init" "Unassigned variable: y"
      (ua-msg (lambda ()
                (letrec ((x (eval '(+ 1 2) (interaction-environment)))
                         (z (+ x y))
                         (y 1))
                  z))))
(test "never a value: let-bound from an unassigned variable"
      "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x (let ((v y)) v)) (y 1)) x))))
(test "never a value: passed as an argument" "Unassigned variable: y"
      (ua-msg (lambda () (letrec ((x (list 1 y)) (y 1)) x))))

;;; ============================================================================
;;; Procedure printing and names
;;; ============================================================================

(section "Procedure printing and names")
;; Procedures print as MIT's do, numbered by the object-hash counter that
;; records use: #[compound-procedure 12 name], #[compound-procedure 12] when
;; anonymous, #[compiled-procedure 17 ("car") car] for a builtin (MIT's block
;; offsets left out) and #[continuation 13].
(define (pp-display-string x)
  (call-with-output-string (lambda (port) (display x port))))
(define (pp-named? name s)
  (and (string-prefix? "#[compound-procedure " s)
       (string-suffix? (string-append " " name "]") s)))
(define (pp-anonymous? s)
  (and (string-prefix? "#[compound-procedure " s)
       (string-suffix? "]" s)
       (let ((n (substring s 21 (- (string-length s) 1))))
         (and (string->number n) #t))))
(define (pp-proc x) x)
(define pp-lambda (lambda (x) x))
(define (pp-outer) (define (pp-inner y) y) pp-inner)
(define (pp-make) (lambda (z) z))
(define (pp-loop) (let pp-iter ((i 0)) pp-iter))
(define (pp-letrec) (letrec ((pp-rec (lambda (n) n))) pp-rec))
(define (pp-let) (let ((pp-l (lambda (n) n))) pp-l))
(define pp-wrapped (let ((k 1)) (lambda () k)))
(test "a defined procedure prints with its name" #t
      (pp-named? "pp-proc" (write-to-string pp-proc)))
(test "display shows a compound procedure as write does" #t
      (string=? (write-to-string pp-proc) (pp-display-string pp-proc)))
(test "(define f (lambda ...)) names the lambda" #t
      (pp-named? "pp-lambda" (write-to-string pp-lambda)))
(test "internal defines, named let and letrec name their procedures"
      '(#t #t #t)
      (list (pp-named? "pp-inner" (write-to-string (pp-outer)))
            (pp-named? "pp-iter" (write-to-string (pp-loop)))
            (pp-named? "pp-rec" (write-to-string (pp-letrec)))))
(test "lambdas that are not a definition's value are anonymous" '(#t #t #t #t)
      (list (pp-anonymous? (write-to-string (lambda (x) x)))
            (pp-anonymous? (write-to-string (pp-make)))
            (pp-anonymous? (write-to-string (pp-let)))
            (pp-anonymous? (write-to-string pp-wrapped))))
(define (pp-capture x) (lambda () x))
(test "procedure numbers are stable and agree with closure identity"
      '(#t #t #f #f)
      (let ((f (pp-make)) (g (pp-make))
            (a (pp-capture 1)) (b (pp-capture 2)))
        (list (string=? (write-to-string f) (write-to-string f))
              (eq? (eq? f g) (string=? (write-to-string f) (write-to-string g)))
              (eq? a b)
              (string=? (write-to-string a) (write-to-string b)))))
(test "procedure numbers survive a collection" #t
      (let* ((f (pp-make))
             (before (write-to-string f)))
        (let loop ((i 0) (junk '()))
          (if (< i 200000)
              (loop (+ i 1) (if (= 0 (modulo i 1000)) '() (cons i junk)))))
        (string=? before (write-to-string f))))
(test "builtins print as compiled procedures" '(#t #t #t)
      (let ((w (write-to-string car)) (d (pp-display-string car)))
        (list (string-prefix? "#[compiled-procedure " w)
              (string-suffix? " (\"car\") car]" w)
              (string-suffix? " (car) car]" d))))
(test "a builtin's number is stable" #t
      (string=? (write-to-string vector-ref) (write-to-string vector-ref)))
(test "continuations print as continuations" '(#t #t)
      (call/cc
       (lambda (k)
         (let ((s (write-to-string k)))
           (list (string-prefix? "#[continuation " s)
                 (string=? s (write-to-string k)))))))
(test "procedures inside data print the same way" #t
      (string=? (write-to-string (list pp-proc car))
                (string-append "(" (write-to-string pp-proc) " "
                               (write-to-string car) ")")))


(test "burst-string matches MIT" '(("a" "b" "" "c") ("a" "b" "c") ("") () ("" "a" "") ("a"))
      (list (burst-string "a b  c" #\space #f)
            (burst-string "a b  c" #\space #t)
            (burst-string "" #\space #f)
            (burst-string "" #\space #t)
            (burst-string " a " #\space #f)
            (burst-string " a " #\space #t)))
(test "hash-table-contains?" '(#t #f)
      (let ((h (make-equal-hash-table)))
        (hash-table-set! h 1 2)
        (list (hash-table-contains? h 1) (hash-table-contains? h 2))))
(test "substring? validates its text for empty patterns" '(#t #t #t #t)
      (list (substring? "" "") (substring? "" "λ")
            (guard (e (#t #t)) (substring? "" 42) #f)
            (guard (e (#t #t)) (substring? 42 "") #f)))
(test "case-insensitive affixes can split a full case fold"
      '(#t #t #f #t #f #t #t #t)
      (list (string-prefix-ci? "i" "İ")
            (string-suffix-ci? "fi" "雪ﬃ")
            (string-suffix-ci? "if" "雪ﬃ")
            (string-prefix-ci? "ﬃ" "FFI!")
            (string-suffix-ci? "i" "İ")
            (string-suffix-ci? "SS" (string-slice "!ß" 1 2))
            (string-prefix-ci? "" "")
            (guard (e (#t #t)) (string-suffix-ci? "" 42) #f)))
(test "string affixes handle empty and Unicode strings" '(#t #t #f #t #f #t #f #t #t)
      (list (string-prefix? "" "雪") (string-suffix? "" "雪")
            (string-prefix? "雪a" "雪") (string-prefix? "雪" "雪a")
            (string-prefix? "é" "e\x301;") (string-suffix? "雪" "a雪")
            (string-suffix? "a雪" "雪") (string-prefix-ci? "STRASSE" "Straße!")
            (string-suffix-ci? "STRASSE" "!Straße")))
(test "string affixes observe mutation" '(#t #f #t #f)
      (let ((s (string-copy "a雪")))
        (let ((before (list (string-prefix? "a" s) (string-suffix? "a" s))))
          (string-set! s 0 #\雪)
          (string-set! s 1 #\a)
          (append before (list (string-suffix? "a" s) (string-prefix? "a" s))))))
(test "string affixes work on views and validate both operands" '(#t #t #t #t)
      (let ((view (string-slice "xλ雪y" 1 3)))
        (list (string-prefix? "λ" view) (string-suffix? "雪" view)
              (guard (e (#t #t)) (string-prefix? "" 1) #f)
              (guard (e (#t #t)) (string-suffix? 1 "") #f))))
(test "string-pad fast path agrees with grapheme-aware padding"
      '("   42" "345" "ab.." "abc" "  é" " e\x301;x" "a\r\nb" "  日本")
      (list (string-pad-left "42" 5) (string-pad-left "12345" 3)
            (string-pad-right "ab" 4 #\.) (string-pad-right "abcdef" 3)
            (string-pad-left "é" 3) (string-pad-left "e\x301;x" 3)
            (string-pad-right "a\r\nb" 3) (string-pad-left "日本" 4)))
(test "any/every single-list fast paths" '(#t #f 4 #f #t 6)
      (list (any even? '(1 3 4)) (any even? '(1 3))
            (any (lambda (x) (and (even? x) x)) '(1 4))
            (every even? '(2 3)) (every even? '()) (every (lambda (x) (* 2 x)) '(1 2 3))))
(test "gcd and lcm" '(0 4 2 2 2.0 2 1 12 12 0 12.0 60)
      (list (gcd) (gcd 4) (gcd 4 6) (gcd 4 6 8) (gcd 4.0 6) (gcd -4 6)
            (lcm) (lcm 4 6) (lcm -4 6) (lcm 0 5) (lcm 4.0 6) (lcm 3 4 5)))
(test "string-hash is FNV-1a over minimal code point bytes" '(2166136261 3826002220 3214735720 3414070213)
      (list (string-hash "") (string-hash "a") (string-hash "foobar")
            (string-hash "λ日本\x1F600;")))

(define-library (test-lib renames)
  (export f (rename g h))
  (import (scheme base))
  (begin (define (f x) (* x 2)) (define (g x) (+ x 1))))
(import (prefix (test-lib renames) tl:))
(import (rename (test-lib renames) (f tl-f)))
(test "rename rejects a collision with an unchanged base export"
      '("import: conflicting renamed identifiers" ((rename (scheme base) (car cdr))))
      (guard (e ((error-object? e)
                 (list (error-object-message e) (error-object-irritants e))))
        (%import-set-bindings '(rename (scheme base) (car cdr)))))
(test "define-library export rename and import prefix/rename" '(4 3 4 3 5)
      (list (tl:f 2) (tl:h 2) (tl-f 2) (h 2)
            (let () (import (only (test-lib renames) f) (except (test-lib renames) f)) (h 4))))

(test "exact special cases of transcendental functions are exact" '(1 0 1 0 0 0 0 0 0 1.0 0.0)
      (list (exp 0) (sin 0) (cos 0) (log 1) (atan 0) (asin 0) (acos 1) (angle 5)
            (atan 0 1) (exp 0.) (log 1.)))

(test "write prints graphic characters as themselves, separators and controls in hex"
      "#\\λ #\\é #\\́ #\\😀 #\\a #\\xa0 #\\x200b"
      (call-with-output-string
       (lambda (p)
         (write #\λ p) (write-char #\space p) (write #\é p) (write-char #\space p)
         (write (integer->char #x301) p) (write-char #\space p)
         (write (integer->char #x1F600) p) (write-char #\space p) (write #\a p)
         (write-char #\space p) (write (integer->char #xA0) p)
         (write-char #\space p) (write (integer->char #x200B) p))))

(test "MIT hash table and random conveniences" '(#t #t #t #t 1)
      (list (hash-table-empty? (make-equal-hash-table))
            (hash-table? (make-string-hash-table))
            (let ((r (random 5.))) (and (inexact? r) (>= r 0.) (< r 5.)))
            (exact-integer? (random 5))
            (hash-table-ref/default (alist->hash-table '((a . 1)) equal?) 'a 0)))

(test "MIT environment names, escape continuations and condition?" '(3 42 #t #t #f)
      (list (eval '(+ 1 2) system-global-environment)
            (call-with-escape-continuation (lambda (k) (+ 1 (k 42))))
            (eq? user-initial-environment (interaction-environment))
            (condition? (guard (e (#t e)) (error "x")))
            (condition? 5)))

(define-structure ds-point x y)
(test "define-structure" '(10 2 #t #f)
      (let ((p (make-ds-point 1 2)))
        (set-ds-point-x! p 10)
        (list (ds-point-x p) (ds-point-y p) (ds-point? p) (ds-point? 5))))

(define-structure (ds-custom (constructor build-ds (y x))
                             (constructor build-ds-default (x)))
  (x 3) (y 7) (z 11))
(test "define-structure custom constructors" '(1 2 11 9 7 11)
      (let ((a (build-ds 2 1)) (b (build-ds-default 9)))
        (list (ds-custom-x a) (ds-custom-y a) (ds-custom-z a)
              (ds-custom-x b) (ds-custom-y b) (ds-custom-z b))))

(test "alist->hash-table honors equivalence" '(missing found missing found #t)
      (let* ((key (list 'x))
             (eq-table (alist->hash-table (list (cons key 'found)) eq?))
             (eqv-table (alist->hash-table (list (cons key 'found)) eqv?))
             (equal-table (alist->hash-table (list (cons key 'found)) equal?)))
        (list (hash-table-ref/default eq-table (list 'x) 'missing)
              (hash-table-ref/default eq-table key 'missing)
              (hash-table-ref/default eqv-table (list 'x) 'missing)
              (hash-table-ref/default equal-table (list 'x) 'missing)
              (eq? (hash-table-equivalence-function eq-table) eq?))))
(test "alist->hash-table rejects unsupported comparator" #t
      (guard (e (#t #t)) (alist->hash-table '() (lambda (a b) #t)) #f))

(define-library (test-lib importing)
  (import (prefix (test-lib renames) imported:))
  (export imported-result)
  (begin (define imported-result (+ (imported:f 2) (imported:h 2)))))
(import (test-lib importing))
(test "define-library imports before its body" 7 imported-result)

(import (prefix (except (test-lib renames)) unfiltered:))
(test "import except with no exclusions" '(4 3)
      (list (unfiltered:f 2) (unfiltered:h 2)))
(test "string hash table validates initial size" '(#t #t #t)
      (list (hash-table? (make-string-hash-table 12))
            (guard (e (#t #t)) (make-string-hash-table -1) #f)
            (guard (e (#t #t)) (make-string-hash-table 1 2) #f)))

(define ds-default-calls 0)
(define-structure (ds-optional (constructor make-ds-optional (x #!optional y z)))
  x (y (begin (set! ds-default-calls (+ ds-default-calls 1)) 6))
  (z 9))
(test "define-structure optional constructor arguments" '(6 9 9 20 1 #t 1)
      (let* ((a (make-ds-optional 4))
             (b (make-ds-optional 4 10))
             (c (make-ds-optional 4 10 20))
             (calls ds-default-calls)
             (too-many (guard (e (#t #t)) (make-ds-optional 1 2 3 4) #f)))
        (list (ds-optional-y a) (ds-optional-z a) (ds-optional-z b)
              (ds-optional-z c) calls too-many ds-default-calls)))
(test "optional constructor rejects missing required argument" #t
      (guard (e (#t #t)) (make-ds-optional) #f))
(test "structure constructor validates its fields" '(#t #t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure (bad-a (constructor mk-bad-a (missing))) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (bad-b (constructor mk-bad-b (x x))) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (bad-c (constructor mk-bad-c (#!optional x #!optional))) x)
                    (interaction-environment)) #f)))

(define-structure (ds-rest (constructor make-ds-rest (x #!optional y #!rest tail))
                           (constructor make-ds-dotted (x . tail))
                           (constructor make-ds-all tail))
  x (y 9) tail)
(test "structure constructors accept rest arguments" '(() 9 (3 4) (3 4) (1 2))
      (list (ds-rest-tail (make-ds-rest 1))
            (ds-rest-y (make-ds-rest 1))
            (ds-rest-tail (make-ds-rest 1 2 3 4))
            (ds-rest-tail (make-ds-dotted 1 3 4))
            (ds-rest-tail (make-ds-all 1 2))))
(test "structure constructor rejects invalid rest fields" '(#t #t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure (bad-rest-a (constructor mk-bad-rest-a (#!rest missing))) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (bad-rest-b (constructor mk-bad-rest-b (x #!rest x))) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (bad-rest-c (constructor mk-bad-rest-c (#!rest x y))) x y)
                    (interaction-environment)) #f)))

(test "import rejects unknown libraries" '(#t #t)
      (list (guard (e (#t #t))
              (eval '(import (unknown missing)) (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-library (invalid importing)
                       (import (unknown missing)))
                    (interaction-environment)) #f)))

(test "library imports validate modifiers" '(#t #t #t #t)
      (list (guard (e (#t #t))
              (eval '(import (only (test-lib renames) absent)) (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(import (except (test-lib renames) absent)) (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(import (rename (test-lib renames) (absent new))) (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(import (prefix (test-lib renames) pre: extra)) (interaction-environment)) #f)))

(test "import rename rejects ambiguous identifiers" '(#t #t #t)
      (let ((env (interaction-environment)))
        (list (guard (e (#t #t))
                (eval '(import (rename (test-lib renames) (f a) (f b))) env) #f)
              (guard (e (#t #t))
                (eval '(import (rename (test-lib renames) (f same) (h same))) env) #f)
              (guard (e (#t #t))
                (eval '(import (rename (test-lib renames) (f h))) env) #f))))
(import (rename (only (test-lib renames) f h) (f swapped-h) (h swapped-f)))
(test "distinct renamed imports retain their bindings" '(8 5)
      (list (swapped-h 4) (swapped-f 4)))
(test "import rename applies swaps simultaneously" '((h . f) (f . h))
      (%import-set-bindings '(rename (only (test-lib renames) f h)
                                    (f h) (h f))))

(test "built-in imports validate selected identifiers" '(#t #t #t #t #t)
      (let ((env (interaction-environment)))
        (list (guard (e (#t #t))
                (eval '(import (only (scheme base) definitely-absent)) env) #f)
              (guard (e (#t #t))
                (eval '(import (except (scheme write) definitely-absent)) env) #f)
              (guard (e (#t #t))
                (eval '(import (rename (scheme char) (definitely-absent new))) env) #f)
              (guard (e (#t #t))
                (eval '(import (only (prefix (scheme char) p:) missing)) env) #f)
              (begin (eval '(import (only (scheme base) if + ... _)) env) #t))))

(import (prefix (scheme char) builtin-char:))
(import (rename (only (scheme base) +) (+ builtin-add)))
(import (prefix (only (scheme base) when) builtin:))
(define-syntax builtin-when-literal?
  (syntax-rules (when) ((_ when) 'same) ((_ other) 'different)))
(test "renamed built-in syntax preserves literal identity" '(same different)
      (list (builtin-when-literal? builtin:when)
            (let-syntax ((builtin:when (syntax-rules () ((_ . x) #f))))
              (builtin-when-literal? builtin:when))))
(define-syntax builtin-add-literal?
  (syntax-rules (+) ((_ +) 'same) ((_ other) 'different)))
(test "renamed value imports preserve literal binding identity" '(same different)
      (list (builtin-add-literal? builtin-add)
            (let ((builtin-add 4)) (builtin-add-literal? builtin-add))))
(define-syntax builtin-add-compare
  (er-macro-transformer
   (lambda (form rename compare)
     (if (compare (cadr form) (rename '+)) ''same ''different))))
(test "procedural macro compare follows imported bindings" '(same different)
      (list (builtin-add-compare builtin-add)
            (let ((builtin-add 4)) (builtin-add-compare builtin-add))))
(test "built-in imports alias procedures and derived syntax" '(#\A 7 9)
      (let ((x 0))
        (builtin:when #t (set! x 9))
        (list (builtin-char:char-upcase #\a) (builtin-add 3 4) x)))
(test "renamed built-in value imports retain live bindings" #\z
      (let ((original char-upcase))
        (dynamic-wind
          (lambda () #f)
          (lambda ()
            (set! char-upcase (lambda (ch) #\z))
            (builtin-char:char-upcase #\a))
          (lambda () (set! char-upcase original)))))
(define-library (test-lib builtin-consumer)
  (import (rename (only (scheme char) char-upcase)
                  (char-upcase library-upcase)))
  (export builtin-consumer-result)
  (begin (define builtin-consumer-result (library-upcase #\b))))
(import (test-lib builtin-consumer))
(test "define-library imports renamed built-in procedures" #\B
      builtin-consumer-result)
(import (prefix (only (scheme base) if lambda define set! begin quote) core:))
(core:define imported-core-f
  (core:lambda (x) (core:if x (core:quote yes) (core:quote no))))
(test "renamed core forms preserve syntax and hygiene" '(yes no 4)
      (let ((if list) (lambda list) (x 0))
        (core:begin (core:set! x 4)
                    (list (imported-core-f #t) (imported-core-f #f) x))))
(define-syntax imported-core-template
  (syntax-rules () ((_ condition) (core:if condition 'matched 'missed))))
(define-syntax imported-core-literal
  (syntax-rules (if) ((_ if) 'same) ((_ other) 'different)))
(define-syntax imported-core-literal-reverse
  (syntax-rules (core:if) ((_ core:if) 'same) ((_ other) 'different)))
(test "renamed core forms preserve literal binding identity" '(same same different)
      (list (imported-core-literal core:if)
            (imported-core-literal-reverse if)
            (let-syntax ((core:if (syntax-rules () ((_ . args) #f))))
              (imported-core-literal core:if))))
(define-syntax imported-core-compare
  (er-macro-transformer
   (lambda (form rename compare)
     (if (compare (cadr form) (rename 'if)) ''same ''different))))
(test "procedural macro compare recognizes renamed core forms" '(same different)
      (list (imported-core-compare core:if)
            (let-syntax ((core:if (syntax-rules () ((_ . args) #f))))
              (imported-core-compare core:if))))
(define-library (test-lib core-reexport)
  (import (rename (only (scheme base) if) (if library-if)))
  (export (rename library-if exported-if)))
(import (rename (test-lib core-reexport) (exported-if reexported-if)))
(test "re-exported core syntax retains behavior and identity" '(1 same)
      (list (reexported-if #t 1 2) (imported-core-literal reexported-if)))
(import (prefix (only (scheme base) else =>) marker:))
(define-syntax imported-marker-literal
  (syntax-rules (else =>)
    ((_ else =>) 'same)
    ((_ a b) 'different)))
(test "renamed cond markers retain behavior and binding identity"
      '(tail fallback fallback same 7 expanded)
      (list (cond ((assq 'x '((x . tail))) marker:=> cdr)
                  (marker:else 'missing))
            (cond (#f 'missing) (marker:else 'fallback))
            (case 3 ((1 2) 'missing) (marker:else 'fallback))
            (imported-marker-literal marker:else marker:=>)
            (let ((marker:else #f) (marker:=> 7))
              (cond (marker:else 'missing) (#t marker:=>)))
            (cond-expand (vesper-nonexistent-feature 'missing)
                         (marker:else 'expanded))))
(test "renamed else must remain the last cond clause" #t
      (guard (e (#t #t))
        (eval '(cond (marker:else 1) (#t 2)) (interaction-environment))
        #f))
(define-library (test-lib marker-reexport)
  (import (rename (only (scheme base) else) (else library-else)))
  (export (rename library-else exported-else)))
(import (rename (test-lib marker-reexport) (exported-else final-else)))
(test "re-exported cond marker retains its binding" 2
      (cond (#f 1) (final-else 2)))
(test "renamed core forms work in internal definitions and templates" '(11 matched)
      (list (let () (core:define x 11) x)
            (let ((if list)) (imported-core-template #t))))
(test "built-in imports reject unsupported syntax markers" #t
      (guard (e (#t #t))
        (eval '(import (rename (only (scheme base) syntax-rules)
                               (syntax-rules builtin-rules)))
              (interaction-environment))
        #f))

(define-library (test-lib macros)
  (export twice-macro macro-value)
  (begin
    (define-syntax twice-macro
      (syntax-rules () ((_ value) (+ value value))))
    (define macro-value 7)))
(import (test-lib macros))
(import (prefix (test-lib macros) prefixed:))
(define-syntax twice-macro-literal?
  (syntax-rules (twice-macro) ((_ twice-macro) 'same) ((_ other) 'different)))
(test "renamed user syntax preserves literal identity" 'same
      (twice-macro-literal? prefixed:twice-macro))
(test "prefixed library imports preserve syntax" '(10 7)
      (list (prefixed:twice-macro 5) prefixed:macro-value))
(define-library (test-lib macro-consumer)
  (import (rename (test-lib macros) (twice-macro consumer-twice)))
  (export macro-consumer-value)
  (begin (define macro-consumer-value (consumer-twice 6))))
(import (test-lib macro-consumer))
(test "define-library can use an imported macro" 12 macro-consumer-value)
(define-library (test-lib live-syntax)
  (export live-syntax-source)
  (begin (define-syntax live-syntax-source (syntax-rules () ((_) 1)))))
(import (test-lib live-syntax))
(import (rename (test-lib live-syntax) (live-syntax-source live-syntax-alias)))
(define live-syntax-before (live-syntax-alias))
(define-syntax live-syntax-replacement (syntax-rules () ((_) 2)))
(set! live-syntax-source (eval 'live-syntax-replacement (interaction-environment)))
; Vesper permits this REPL-style assignment. Expand the alias after it
; runs, even when the file compiler batches these forms into one begin.
(test "imported syntax follows the original binding" '(1 2)
      (list live-syntax-before
            (eval '(live-syntax-alias) (interaction-environment))))

(define-structure (ds-options (predicate is-ds-options?) (copier clone-ds-options)) x y)
(test "structure predicate and copier options" '(#t #f 3 8 4 #f #t)
      (let* ((original (make-ds-options 3 4))
             (copy (clone-ds-options original)))
        (set-ds-options-x! copy 8)
        (list (is-ds-options? original) (is-ds-options? 5)
              (ds-options-x original) (ds-options-x copy) (ds-options-y copy)
              (eq? original copy)
              (guard (e (#t #t)) (clone-ds-options 5) #f))))
(define-structure (ds-default-copier copier (predicate #f)) x)
(test "structure copier default name and suppressed predicate" '(4 #t)
      (list (ds-default-copier-x (copy-ds-default-copier (make-ds-default-copier 4)))
            (guard (e (#t #t))
              (eval 'ds-default-copier? (interaction-environment)) #f)))
(define-structure (ds-empty-copy (copier copy-ds-empty-copy)))
(test "zero-field copier validates its argument" #t
      (guard (e (#t #t)) (copy-ds-empty-copy 5) #f))

(define-structure (ds-read-only (copier))
  (x 1 read-only #t) (y 2 read-only false) (z 3 type ignored))
(test "structure read-only slots omit mutators" '(1 7 8 1 #t)
      (let ((v (make-ds-read-only 1 2 3)))
        (set-ds-read-only-y! v 7)
        (set-ds-read-only-z! v 8)
        (list (ds-read-only-x v) (ds-read-only-y v) (ds-read-only-z v)
              (ds-read-only-x (copy-ds-read-only v))
              (guard (e (#t #t))
                (eval 'set-ds-read-only-x! (interaction-environment)) #f))))
(test "structure rejects malformed slot options" '(#t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure bad-slot-a (x 0 read-only))
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure bad-slot-b (x 0 unknown #t))
                    (interaction-environment)) #f)))

(test "structure exposes its record type descriptor" '(#t #t #f)
      (list (record-type? rtd:ds-options)
            (eq? rtd:ds-options ds-options)
            (eq? rtd:ds-options rtd:ds-read-only)))
(test "local structure exposes its type descriptor" #t
      (let ()
        (define-structure local-structure x)
        (record-type? rtd:local-structure)))

(define ds-keyword-default-count 0)
(define-structure (ds-keyword (keyword-constructor make-ds-keyword)
                              (keyword-constructor make-ds-keyword-alt)
                              (constructor make-ds-positional (x y)))
  (x (begin (set! ds-keyword-default-count (+ ds-keyword-default-count 1)) 2))
  (y 5))
(test "structure keyword constructors" '(2 5 9 7 4 8 1 #t #t #t 1)
      (let* ((a (make-ds-keyword))
             (b (make-ds-keyword-alt 'y 7 'x 9))
             (c (make-ds-positional 4 8))
             (before ds-keyword-default-count)
             (missing (guard (e (#t #t)) (make-ds-keyword 'x) #f))
             (unknown (guard (e (#t #t)) (make-ds-keyword 'bad 1) #f))
             (duplicate (guard (e (#t #t)) (make-ds-keyword 'x 1 'x 2) #f)))
        (list (ds-keyword-x a) (ds-keyword-y a)
              (ds-keyword-x b) (ds-keyword-y b)
              (ds-keyword-x c) (ds-keyword-y c) before
              missing unknown duplicate ds-keyword-default-count)))
(define-structure (ds-keyword-default keyword-constructor) (x 6))
(test "structure default keyword constructor name" 6
      (ds-keyword-default-x (make-ds-keyword-default)))

(test "structure defaults retain definition lexical scope" '(103 103 103 103)
      (let ((x 100))
        (define-structure (ds-lexical (keyword-constructor make-ds-lexical)
                                      (constructor make-ds-lexical-pos (x #!optional y))
                                      (constructor make-ds-lexical-subset (x)))
          (x 2) (y (+ x 3)))
        (list (ds-lexical-y (make-ds-lexical))
              (ds-lexical-y (make-ds-lexical 'x 5))
              (ds-lexical-y (make-ds-lexical-pos 4))
              (ds-lexical-y (make-ds-lexical-subset 4)))))

(define ds-order-log '())
(define (ds-order-note value)
  (set! ds-order-log (cons value ds-order-log)) value)
(define-structure (ds-order (keyword-constructor make-ds-order-keyword)
                            (constructor make-ds-order-positional (c #!optional b))
                            (constructor make-ds-order-subset (c)))
  (a (ds-order-note 'a)) (b (ds-order-note 'b)) (c (ds-order-note 'c)))
(test "structure default evaluation order" '((a b c) (a c) (b a) (b a))
      (let ((capture (lambda (thunk)
                       (set! ds-order-log '())
                       (thunk)
                       (reverse ds-order-log))))
        (list (capture (lambda () (make-ds-order-keyword)))
              (capture (lambda () (make-ds-order-keyword 'b 2)))
              (capture (lambda () (make-ds-order-positional 1)))
              (capture (lambda () (make-ds-order-subset 1))))))

(define-structure (ds-custom-descriptor (type-descriptor <ds-custom-descriptor>)) x)
(test "structure custom type descriptor" '(#t 5 #t #t)
      (list (record-type? <ds-custom-descriptor>)
            (ds-custom-descriptor-x (make-ds-custom-descriptor 5))
            (guard (e (#t #t)) (eval 'ds-custom-descriptor (interaction-environment)) #f)
            (guard (e (#t #t)) (eval 'rtd:ds-custom-descriptor (interaction-environment)) #f)))
(test "structure type descriptor requires a symbol" '(#t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure (bad-desc-a type-descriptor) x) (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (bad-desc-b (type-descriptor 12)) x) (interaction-environment)) #f)))

(define-structure (ds-conc (conc-name field/) (copier copy-ds-conc)) x (y 3 read-only #t))
(test "structure custom accessor prefix" '(1 7 3 7 #t)
      (let* ((v (make-ds-conc 1 3)) (copy (copy-ds-conc v)))
        (set-field/x! copy 7)
        (list (field/x v) (field/x copy) (field/y copy)
              (field/x (copy-ds-conc copy))
              (guard (e (#t #t)) (eval 'set-field/y! (interaction-environment)) #f))))
(define-structure (ds-no-prefix (conc-name #f)) unique-slot)
(test "structure absent accessor prefix" 9
      (let ((v (make-ds-no-prefix 2)))
        (set-unique-slot! v 9)
        (unique-slot v)))
(test "structure rejects invalid accessor prefix" #t
      (guard (e (#t #t))
        (eval '(define-structure (bad-prefix (conc-name 4)) x)
              (interaction-environment)) #f))

(define-structure (ds-option-false (constructor false)
                                   (keyword-constructor make-ds-option-false)
                                   (predicate nil) (copier nil) (conc-name nil))
  unique-false-slot)
(test "structure false and nil options suppress names" '(8 #t #t #t)
      (list (unique-false-slot (make-ds-option-false 'unique-false-slot 8))
            (guard (e (#t #t)) (eval 'ds-option-false? (interaction-environment)) #f)
            (guard (e (#t #t)) (eval 'copy-ds-option-false (interaction-environment)) #f)
            (guard (e (#t #t)) (eval 'set-ds-option-false-unique-false-slot! (interaction-environment)) #f)))
(test "structure true alias is invalid as a name" #t
      (guard (e (#t #t))
        (eval '(define-structure (ds-option-true (predicate true)) x)
              (interaction-environment)) #f))

(test "structure rejects unsupported representation and print options" '(#t #t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure (unsupported-list (type list)) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (unsupported-printer (print-procedure write)) x)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure (unsupported-typo typo) x)
                    (interaction-environment)) #f)))

(test "structure rejects duplicate constructor names" '(#t #t)
      (list (guard (e (#t #t))
              (eval '(define-structure
                       (duplicate-builders (constructor build-duplicate (x))
                                           (constructor build-duplicate (y))) x y)
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-structure
                       (duplicate-builder-kinds (constructor build-duplicate-kinds)
                                                (keyword-constructor build-duplicate-kinds)) x)
                    (interaction-environment)) #f)))

(define-library (test-lib live-bindings)
  (export (rename live-count live-public-count) live-increment!)
  (begin
    (define live-count 0)
    (define (live-increment!) (set! live-count (+ live-count 1)))))
(import (rename (test-lib live-bindings) (live-public-count live-imported-count)))
(test "renamed library bindings remain live through exports" '(0 1 2 2 3 3)
      (let ((initial live-imported-count))
        (live-increment!)
        (let ((after-first live-imported-count))
          (gc-flip)
          (live-increment!)
          (let ((after-gc live-imported-count))
            (let ()
              (import (prefix (test-lib live-bindings) local-live:))
              (let ((local-before local-live:live-public-count))
                (live-increment!)
                (list initial after-first after-gc local-before
                      local-live:live-public-count live-imported-count)))))))

(define-library (test-lib self-alias-source)
  (export self-alias-value self-alias-increment!)
  (begin (define self-alias-value 42)
         (define (self-alias-increment!)
           (set! self-alias-value (+ self-alias-value 1)))))
(import (test-lib self-alias-source))
(import (rename (test-lib self-alias-source) (self-alias-value self-alias-intermediate)))
(define-library (test-lib self-alias-reexport)
  (import (rename (test-lib self-alias-source) (self-alias-value self-alias-intermediate)))
  (export (rename self-alias-intermediate self-alias-value)))
(import (prefix (test-lib self-alias-reexport) forwarded:))
(test "re-export to original name preserves binding" '(42 43 43 43)
      (let ((before forwarded:self-alias-value))
        (self-alias-increment!)
        (gc-flip)
        (list before self-alias-value self-alias-intermediate
              forwarded:self-alias-value)))


;;; Library namespaces
(define ns-user-only 42)
(define ns-helper 'user)
(define ns-state 'user)
(define-library (ns left)
  (export ns-state (rename ns-read ns-get))
  (begin
    (define ns-state 10)
    (define (ns-helper x) (+ ns-state x))
    (define-syntax ns-private
      (syntax-rules () ((_ x) (ns-helper x))))
    (define-syntax ns-read
      (syntax-rules () ((_ x) (ns-private x)))))
  (export ns-step! ns-er)
  (begin
    (define (ns-step!) (set! ns-state (+ ns-state 1)))
    (define-syntax ns-er
      (er-macro-transformer
       (lambda (form rename compare)
         (list (rename 'ns-helper) (cadr form)))))))
(define-library (ns right)
  (export ns-state ns-get (rename if ns-if))
  (begin
    (define ns-state 100)
    (define (ns-helper x) (- ns-state x))
    (define-syntax ns-get (syntax-rules () ((_ x) (ns-helper x))))))
(define (ns-unbound? name)
  (guard (e (#t #t)) (eval name (interaction-environment)) #f))
(test "library declarations leave user bindings and private syntax alone"
      '(user user #t #t #t)
      (list ns-helper ns-state (ns-unbound? 'ns-get)
            (ns-unbound? 'ns-private) (ns-unbound? 'ns-step!)))
(define-library (ns forwarding)
  (import (prefix (ns left) inner:))
  (export (rename inner:ns-get ns-indirect) ns-result)
  (begin (define ns-result (inner:ns-get 2))))
(import (prefix (ns left) left:) (prefix (ns right) right:) (ns forwarding))
(gc-flip)
(left:ns-step!)
(test "libraries with overlapping names keep private macro and value bindings"
      '(11 100 14 97 14 14 12 #t)
      (let ((ns-helper #f) (ns-state #f))
        (list left:ns-state right:ns-state (left:ns-get 3)
              (right:ns-if #t (right:ns-get 3) (error "wrong branch"))
              (ns-indirect 3) (left:ns-er 3) ns-result (ns-unbound? 'inner:ns-get))))
(test "a library cannot read or re-export user bindings"
      '(#t #t #t)
      (list (guard (e (#t #t))
              (eval '(define-library (ns invalid)
                       (begin (define ns-copy ns-user-only)))
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(define-library (ns invalid) (export ns-user-only))
                    (interaction-environment)) #f)
            (guard (e (#t #t))
              (eval '(import (ns invalid)) (interaction-environment)) #f)))

;;; MIT #!optional / #!rest lambda lists and default-object?
(define (opt-test a #!optional b c #!rest r)
  (list a (if (default-object? b) 'nb b) (if (default-object? c) 'nc c) r))
(test "#!optional parameters default" '(1 nb nc ()) (opt-test 1))
(test "#!optional parameters supplied" '(1 2 nc ()) (opt-test 1 2))
(test "#!rest collects the remainder" '(1 2 3 (4 5)) (opt-test 1 2 3 4 5))
(test "#!optional in lambda and named-lambda"
      '((1 #t) (1 #f) #t)
      (let ((h (named-lambda (foo x #!optional y) (list x (default-object? y))))
            (k (lambda (#!optional x) (default-object? x))))
        (list (h 1) (h 1 2) (k))))
(test "#!optional source is data until evaluated"
      '(#t #t 17 18)
      (let* ((source "(lambda (#!optional x) x)")
             (expr (read (open-input-string source)))
             (printed (call-with-output-string (lambda (p) (write expr p))))
             (roundtrip (read (open-input-string printed)))
             (constructed (list 'lambda (list '#!optional 'x) 'x)))
        (list (equal? expr '(lambda (#!optional x) x))
              (equal? roundtrip expr)
              ((eval roundtrip (interaction-environment)) 17)
              ((eval constructed (interaction-environment)) 18))))
(test "#!optional markers survive hygienic macro templates"
      '((2 3 (4 5)) (6 #t ()))
      (let-syntax ((make-call
                    (syntax-rules ()
                      ((_ v arg ...)
                       ((lambda (#!optional x #!rest rest)
                          (list v (if (default-object? x) #t x) rest))
                        arg ...)))))
        (list (make-call 2 3 4 5) (make-call 6))))
(test "#!optional in macro-generated procedure definitions"
      '(9 3)
      (let-syntax ((def (syntax-rules ()
                          ((_ name)
                           (define (name #!optional x)
                             (if (default-object? x) 9 x))))))
        (let () (def f) (list (f) (f 3)))))
(test "cyclic optional formals are rejected by eval"
      #t
      (let ((formals (list '#!optional 'x)))
        (set-cdr! (cdr formals) formals)
        (call/cc (lambda (escape)
          (with-exception-handler (lambda (e) (escape #t))
            (lambda () (eval (list 'lambda formals 42)
                             (interaction-environment))
                       #f))))))
(test "#!optional generated names do not capture bindings"
      '((outer check 1 2) (required 3) (optional 4) (rest (5 6)))
      (let ((%optargs 'outer) (%optcheck 'check))
        (list ((lambda (#!optional x y) (list %optargs %optcheck x y)) 1 2)
              ((lambda (%optargs #!optional x) (list %optargs x)) 'required 3)
              ((lambda (#!optional %optargs x) (list %optargs x)) 'optional 4)
              ((lambda (#!optional x #!rest %optargs) (list x %optargs)) 'rest 5 6))))
(test "#!optional generated syntax avoids lexical capture"
      '(1 2)
      (let ((if #f) (let* #f) (quote #f))
        ((lambda (#!optional a b) (list a b)) 1 2)))
(test "#!optional argument handling ignores shadowed helpers"
      '(1 2 3 #t)
      (let ((pair? #f) (car #f) (cdr #f) (error #f)
            (%optional-extra-args #f))
        (let ((f (lambda (#!optional x y) (list x y))))
          (append (f 1 2) (list ((lambda (car #!optional x) x) #f 3))
                  (list (call/cc (lambda (escape)
                          (with-exception-handler (lambda (e) (escape #t))
                            (lambda () (f 1 2 3) #f)))))))))
(test "#!optional formals reject duplicates across parameter kinds"
      '(#t #t #t #t #t #t #t #t #t #t #t #t)
      (map (lambda (text)
             (call/cc (lambda (escape)
               (with-exception-handler (lambda (e) (escape #t))
                 (lambda () (eval (read (open-input-string text))
                                  (interaction-environment))
                            #f)))))
           '("(lambda (x #!optional x) x)"
             "(lambda (#!optional x x) x)"
             "(lambda (x #!rest x) x)"
             "(lambda (#!optional x . x) x)"
             "(define (f x #!optional y #!rest x) y)"
             "(named-lambda (f x #!optional x) x)"
             "(lambda (#!rest #!optional) 1)"
             "(lambda (#!optional x . #!rest) x)"
             "(lambda (x . #!rest) x)"
             "(lambda #!optional 1)"
             "(lambda (x #!optional) x)"
             "(lambda (x #!optional #!rest r) r)")))
(test "too many arguments to an #!optional procedure is an error" #t
      (call/cc (lambda (k)
        (with-exception-handler (lambda (e) (k #t))
          (lambda () ((lambda (#!optional x) x) 1 2) #f)))))
(test "bit-count" '(8 8 0 1) (list (bit-count 255) (bit-count -256) (bit-count 0) (bit-count (expt 2 70))))


;;; Float printing follows MIT's positional/scientific thresholds
(test "float exponent notation matches MIT"
      '("1e21" "1e-20" "1.5e22" "1e18" "100000000000000000.0" "1234567890000000.0"
        "0.0000000001" "3.3333333333333337e-10" "1.2345678901234567e19")
      (map number->string
           (list 1e21 1e-20 1.5e22 1e18 1e17 123456.789e10 1e-10 (/ 1e-9 3)
                 12345678901234567890.)))
(test "string->uninterned-symbol" '(#f "ab" #t)
      (let ((s (string->uninterned-symbol "ab")))
        (list (eq? s 'ab) (symbol->string s) (symbol? (generate-uninterned-symbol)))))


;;; MIT convenience bindings
(test "cells, weak pairs and misc MIT bindings"
      '(5 #t 1 #f "ab" "a" #t 9 (2) #u8(7 7))
      (let ((c (make-cell 5)) (b (make-bytevector 2 0)))
        (bytevector-fill! b 7)
        (list (cell-contents c) (cell? c) (weak-car (weak-cons 1 2)) (cell? 1)
              (string-concatenate '("a" "b")) (char->string #\a)
              (exact-positive-integer? 5) (bitwise-merge 12 10 5)
              (bytevector->list (bytevector 1 2) 1) b)))
(test "hash-table-intern! and hash-table-prune!" '(10 10 ((2 . 20)))
      (let ((h (make-equal-hash-table)))
        (let* ((a (hash-table-intern! h 1 (lambda () 10)))
               (b (hash-table-intern! h 1 (lambda () 99))))
          (hash-table-set! h 2 20)
          (hash-table-prune! (lambda (k v) (= k 1)) h)
          (list a b (hash-table->alist h)))))


;;; MIT restarts
(test "with-simple-restart and invoke-restart" '(escaped (a))
      (list (let ((reached #f))
              (with-simple-restart 'my "Do my"
                (lambda () (invoke-restart (find-restart 'my)) (set! reached #t)))
              (if reached 'reached 'escaped))
            (with-simple-restart 'a "A" (lambda () (map restart/name (bound-restarts))))))
(test "use-value restart" 5
      (call/cc (lambda (k)
        (with-restart 'use-value "uv" k #f (lambda () (use-value 5) 10)))))
(test "access-condition and error:bad-range-argument"
      '((1 2) "The object 5, passed as an argument to foo, is not in the correct range.")
      (list (access-condition (call/cc (lambda (k) (with-exception-handler k (lambda () (error "boom" 1 2))))) 'irritants)
            (call/cc (lambda (k) (with-exception-handler (lambda (e) (k (condition/report-string e)))
                                   (lambda () (error:bad-range-argument 5 'foo)))))))


;;; Native fixnum sort fast path
(test "sort of fixnums by < and > (list and vector)"
      '((1 2 3 7) (7 3 2 1) () #(1 2 3) (1.5 2 3) (-5 -5 0 7 7))
      (list (sort '(7 3 1 2) <) (sort '(7 3 1 2) >) (sort '() <)
            (sort (vector 3 2 1) <) (sort '(3 1.5 2) <) (sort '(-5 7 0 7 -5) <)))
(test "native fixnum sort accepts boxed integers and retains fallbacks"
      '((-1073741824 1 3 1073741823) (3 2 1) #f #f)
      (list (%sort-fixnums '(3 -1073741824 1073741823 1) #f)
            (%sort-fixnums (list 1 3 2) #t)
            (%sort-fixnums '(1 2.0 3) #f)
            (%sort-fixnums (list 1 (expt 2 40)) #f)))
(test "native fixnum sort rejects cyclic and improper inputs"
      '(#f #f #f)
      (let ((one (list 1)) (tail (list 2 3)))
        (set-cdr! one one)
        (set-cdr! (cdr tail) tail)
        (list (%sort-fixnums one #f)
              (%sort-fixnums (cons 1 tail) #t)
              (%sort-fixnums '(1 2 . 3) #f))))
(test "native string sort rejects cyclic and improper inputs"
      '(#f #f #f)
      (let ((one (list "a")) (tail (list "b" "c")))
        (set-cdr! one one)
        (set-cdr! (cdr tail) tail)
        (list (%sort-strings one #f)
              (%sort-strings (cons "a" tail) #t)
              (%sort-strings '("a" . "b") #f))))
(test "list-sort validates native comparator inputs"
      '(error error error error)
      (let ((cycle (list "x")))
        (set-cdr! cycle cycle)
        (map (lambda (thunk) (guard (e (#t 'error)) (thunk)))
             (list (lambda () (list-sort string<? cycle))
                   (lambda () (list-sort string<? '("a" . "b")))
                   (lambda () (list-sort string<? '#("a")))
                   (lambda () (list-sort < '#(1)))))))
(test "sort honors rebound numeric comparators"
      '((3 2 1) #(3 2 1) (1 2 3) (1 2 3))
      (let ((original-less <) (original-greater >))
        (let ((descending
               (dynamic-wind
                 (lambda () (set! < (lambda (a b) (original-greater a b))))
                 (lambda ()
                   (let ((v (vector 1 3 2)))
                     (vector-sort! < v)
                     (list (sort '(1 3 2) <) v
                           (sort '(3 1 2) original-less))))
                 (lambda () (set! < original-less)))))
          (let ((ascending
                 (dynamic-wind
                   (lambda () (set! > (lambda (a b) (original-less a b))))
                   (lambda () (sort '(3 1 2) >))
                   (lambda () (set! > original-greater)))))
            (append descending (list ascending))))))


(test "iota fast path and fallbacks" '((0 1 2) (10 7 4) () (1.5 2.5) (0 1/2) (1099511627776 1099511627777) (-1 0))
      (list (iota 3) (iota 3 10 -3) (iota 0) (iota 2 1.5) (iota 2 0 1/2)
            (iota 2 (expt 2 40)) (iota 2 -1)))
(test "native iota accepts boxed fixnum-range arguments"
      '((3 5 7 9) (9 6 3) () #f #f)
      (let ((probe (lambda (count . args)
                     (%iota-fixnums count (car args) (cadr args)))))
        (list (probe 4 3 2) (probe 3 9 -3) (probe 0 3 2)
              (probe 2 1073741823 1) (probe 2 0 (expt 2 40)))))
(test "iota builds long and boundary progressions" '(#t (1073741822 1073741823) (-1073741824 -1073741823) (4 4 4))
      (list (equal? (reverse (iota 10000 9999 -1)) (iota 10000))
            (iota 2 1073741822) (iota 2 -1073741824) (iota 3 4 0)))
(test "vector-map and vector-for-each single and multiple vectors" '(#(2 3) #(11 22) (1 2))
      (let ((seen '()))
        (vector-for-each (lambda (x) (set! seen (cons x seen))) #(2 1))
        (list (vector-map (lambda (x) (+ x 1)) #(1 2))
              (vector-map + #(1 2) #(10 20 30))
              seen)))


;;; MIT's exact-zero rules for * and /
(test "exact zero times or over a flonum is an exact zero"
      '(0 0 0 0 0 0 0. 0. #t)
      (list (* 0 1.5) (* 1.5 0) (* 0 -1.5) (* 2 0 1.5) (/ 0 1.5) (/ 0 0.) (* 0. 5) (/ 0. 1)
            (nan? (* 0 +inf.0))))

(test "exact zero multiplication handles huge exact components"
      '(#t #t #t #t #t #t)
      (let* ((huge (expt 2 2000))
             (fraction (/ huge 3))
             (mixed (make-rectangular huge 1.0)))
        (list (eqv? (* 0 huge 1.0) 0)
              (nan? (* 1.0 (- huge) 0))
              (eqv? (* 0 fraction 1.0) 0)
              (eqv? (* 0 mixed) 0)
              (nan? (* 0 huge +inf.0))
              (nan? (* 0 huge +nan.0)))))
(test "exact zero multiplication preserves intermediate overflow order"
      '(#t #t #t #t #t #t #t #t)
      (let ((huge (expt 2 2000)))
        (list (eqv? (* 0 huge 1.0) 0)
              (eqv? (* huge 0 1.0) 0)
              (nan? (* huge 1.0 0))
              (nan? (* 1.0 huge 0))
              (nan? (* (- huge) 1.0 0))
              (nan? (* 1.0 (- huge) 0))
              (nan? (* 1e308 2.0 0))
              (eqv? (* 0 1e308 2.0) 0))))
(test "unary addition preserves complex components"
      '(#t #t #t #t)
      (let* ((a (+ (make-rectangular 0 1.0)))
             (b (+ (make-rectangular 3 0.0)))
             (c (+ (make-rectangular 0 +inf.0))))
        (list (eqv? (real-part a) 0) (eqv? (real-part b) 3)
              (inexact? (imag-part b)) (eqv? (real-part c) 0))))
(test "unary negation preserves exact and signed complex components"
      '(#t #t #t #t #t)
      (let* ((n (expt 2 2000)) (a (- (make-rectangular n 1.0)))
             (b (- (make-rectangular 0 1.0)))
             (c (- (make-rectangular 3 0.0))))
        (list (= (real-part a) (- n)) (exact? (real-part a))
              (eqv? (real-part b) 0) (eqv? (real-part c) -3)
              (and (inexact? (imag-part c))
                   (negative? (/ 1.0 (imag-part c)))))))
(test "complex addition and subtraction preserve exact components"
      '(#t #t #t #t #t #t)
      (let* ((n (expt 2 2000)) (z (make-rectangular n 1.0))
             (a (+ z 1)) (b (- z 1))
             (c (+ (make-rectangular 0 1.0) (make-rectangular 0 -1.0))))
        (list (= (real-part a) (+ n 1)) (exact? (real-part a))
              (= (real-part b) (- n 1)) (exact? (real-part b))
              (eqv? (real-part c) 0) (inexact? (imag-part c)))))
(test "real operands preserve complex imaginary signed zeros"
      '(#t #t #t #t)
      (let ((neg (make-rectangular 1 -0.0)) (pos (make-rectangular 1 0.0)))
        (list (negative? (/ 1.0 (imag-part (+ neg 1))))
              (negative? (/ 1.0 (imag-part (+ 1 neg))))
              (negative? (/ 1.0 (imag-part (- neg 1))))
              (negative? (/ 1.0 (imag-part (- 1 pos)))))))
(test "exact zero multiplication preserves finite complex components"
      '(#t #t #t #t #t #t)
      (let* ((z (make-rectangular -1.0 +inf.0))
             (large (make-rectangular (expt 2 2000) +nan.0))
             (a (* 0 z)) (b (* z 0)) (c (* 0 large)))
        (list (eqv? (real-part a) 0) (nan? (imag-part a))
              (eqv? (real-part b) 0) (nan? (imag-part b))
              (eqv? (real-part c) 0) (nan? (imag-part c)))))
(test "multi-factor exact zero multiplication keeps exact components"
      '(#t #t #t #t #t #t)
      (let* ((z (make-rectangular -1.0 +inf.0))
             (a (* 0 z 1.0)) (b (* 1.0 0 z)) (c (* z 1.0 0)))
        (list (eqv? (real-part a) 0) (nan? (imag-part a))
              (eqv? (real-part b) 0) (nan? (imag-part b))
              (eqv? (real-part c) 0) (nan? (imag-part c)))))
(test "multi-factor imaginary products preserve operand order"
      '((#t #t #f) (#t #t #f) (#f #t #t) (#f #f #t) (#t #f #f))
      (let ((n (make-rectangular 0 +nan.0))
            (i (make-rectangular 0 1.0))
            (j (make-rectangular 0 +inf.0))
            (z (make-rectangular 1.0 +inf.0)))
        (map (lambda (v)
               (list (real? v) (nan? (real-part v)) (nan? (imag-part v))))
             (list (* 0 z i) (* 1 n i) (* 1 i n) (* 1 i j) (* 1 j i)))))
(test "complex multiplication by real factors preserves components"
      '(1.0 2.0 2.0 2.0 2.0)
      (list (real-part (* (make-rectangular 1.0 +inf.0)))
            (real-part (* (make-rectangular 1.0 +inf.0) 2.0))
            (real-part (* 2.0 (make-rectangular 1.0 +inf.0)))
            (imag-part (* (make-rectangular +inf.0 1.0) 2.0))
            (real-part (* (make-rectangular 1.0 +nan.0) 2.0))))
(test "complex multiplication by exact real factors preserves huge components"
      '(#t #t #t #t #t #t)
      (let* ((n (expt 2 2000)) (z (make-rectangular n 1.0))
             (a (* z 2)) (b (* 2 z)) (c (* 2 z 3))
             (d (* (make-rectangular 3 0.0) 2)))
        (list (= (real-part a) (* n 2)) (exact? (real-part a))
              (= (real-part b) (* n 2)) (= (real-part c) (* n 6))
              (eqv? (real-part d) 6) (inexact? (imag-part d)))))
(test "multiplication by pure imaginary values preserves components"
      '(-2.0 -2.0 2.0 -4.0 #t #t)
      (let ((z (make-rectangular 0 2.0))
            (a (make-rectangular +inf.0 1.0))
            (b (make-rectangular 1.0 +inf.0)))
        (list (real-part (* a z)) (real-part (* z a))
              (imag-part (* b z)) (real-part (* z 2.0 a))
              (infinite? (* (make-rectangular 0 1.0)
                            (make-rectangular 0 +inf.0)))
              (nan? (* (make-rectangular 0 +inf.0)
                        (make-rectangular 0 1.0))))))
(test "huge exact real factors preserve pure imaginary products"
      '(0 0 #t #t)
      (let* ((huge (expt 2 2000)) (z (make-rectangular 0 1.0))
             (a (* huge z)) (b (* z huge)))
        (list (real-part a) (real-part b)
              (infinite? (imag-part a)) (infinite? (imag-part b)))))
(test "pure imaginary complex factors preserve huge exact components"
      '(#t #t #t #t #t)
      (let* ((n (expt 2 2000)) (z (make-rectangular n 1.0))
             (j (make-rectangular 0 2)) (a (* z j)) (b (* j z))
             (c (* z j 3)))
        (list (= (real-part a) -2.0) (= (imag-part a) (* n 2))
              (exact? (imag-part a)) (= (imag-part b) (* n 2))
              (= (imag-part c) (* n 6)))))
(test "pure imaginary factors produce a real intermediate product"
      '(-2.0 -6.0)
      (let ((i (make-rectangular 0 1.0)) (two-i (make-rectangular 0 2.0))
            (z (make-rectangular +inf.0 1.0)))
        (list (imag-part (* i two-i z)) (imag-part (* i two-i 3.0 z)))))
(test "complex multiplication rounds products before combining them"
      '(#t #t)
      (let ((z (* (make-rectangular 1e308 1e308)
                  (make-rectangular 1e308 -1e308))))
        (list (infinite? (real-part z)) (nan? (imag-part z)))))
(test "exact zero division handles NaN and exact zero divisors"
      '(#t #t #t #t #t #t #t 0 0)
      (list (nan? (/ 0 +nan.0))
            (nan? (/ 0 +inf.0 0))
            (nan? (/ 0 0 1.0 +inf.0))
            (nan? (/ 0 0 1.0 +nan.0))
            (nan? (/ 0 1e300 1e300 0))
            (guard (e (#t #t)) (/ 0 1.0 0) #f)
            (guard (e (#t #t)) (/ 0 0.0 0) #f)
            (/ 0 +inf.0) (/ 0 0.0)))
(test "multi-argument division multiplies divisors before dividing"
      '(#t #t #t #t #t)
      (list (guard (e (#t #t)) (/ 1 0 1.0) #f)
            (guard (e (#t #t)) (/ 1 1.0 0) #f)
            (= (/ 1.0 1.0 0) +inf.0)
            (= (/ 1e300 1e300 1e300) 0.0)
            (= (/ 1e-300 1e-300 1e-300) +inf.0)))
(test "complex division propagates NaN components"
      '(#t #t #t #t)
      (list (nan? (/ 0.0 (make-rectangular 1.0 +nan.0)))
            (nan? (/ (make-rectangular +nan.0 0.0) 1.0))
            (nan? (/ 0.0 (make-rectangular +inf.0 +nan.0)))
            (nan? (/ (make-rectangular +nan.0 0.0)
                     (make-rectangular 1.0 2.0)))))
(test "complex division handles infinite divisor components"
      '(#t #t #f #f)
      (let ((numerator (make-rectangular 1.0 2.0)))
        (list (nan? (/ numerator (make-rectangular +inf.0 +inf.0)))
              (nan? (/ 0.0 (make-rectangular +inf.0 +inf.0)))
              (nan? (/ numerator (make-rectangular +inf.0 1.0)))
              (nan? (/ numerator (make-rectangular 1.0 +inf.0))))))
(test "complex division by a real preserves unaffected components"
      '(#t 0.5 #t -0.5 #t)
      (let ((a (/ (make-rectangular +inf.0 1.0) 2.0))
            (b (/ (make-rectangular 1.0 +inf.0) -2.0))
            (c (/ (make-rectangular +nan.0 1.0) 2.0)))
        (list (infinite? (real-part a)) (imag-part a)
              (and (infinite? (imag-part b)) (negative? (imag-part b)))
              (real-part b) (= (imag-part c) 0.5))))
(test "complex division by real values preserves exact components"
      '(#t #t 0.5 #t #t #t)
      (let* ((n (expt 2 2000)) (a (/ (make-rectangular n 1.0) 2))
             (b (/ (make-rectangular 3 -0.0) 2))
             (c (/ (make-rectangular 0 1.0) 0.0)))
        (list (= (real-part a) (/ n 2)) (exact? (real-part a)) (imag-part a)
              (eqv? (real-part b) 3/2)
              (and (inexact? (imag-part b)) (negative? (/ 1.0 (imag-part b))))
              (and (eqv? (real-part c) 0) (infinite? (imag-part c))))))
(test "complex division by exact zero rejects exact components"
      #t (guard (e (#t #t)) (/ (make-rectangular 1 1.0) 0) #f))
(test "complex division by a pure imaginary preserves unaffected components"
      '(0.5 #t #t 0.5 0.5 #t #t)
      (let ((a (/ (make-rectangular +inf.0 1.0) (make-rectangular 0 2.0)))
            (b (/ (make-rectangular 1.0 +inf.0) (make-rectangular 0 -2.0)))
            (c (/ (make-rectangular +nan.0 1.0) (make-rectangular 0 2.0)))
            (d (/ (make-rectangular 1.0 2.0) (make-rectangular 0 -0.0))))
        (list (real-part a) (and (infinite? (imag-part a)) (negative? (imag-part a)))
              (and (infinite? (real-part b)) (negative? (real-part b))) (imag-part b)
              (real-part c) (and (infinite? (real-part d)) (negative? (real-part d)))
              (and (infinite? (imag-part d)) (positive? (imag-part d))))))
(test "pure imaginary division preserves exact components"
      '(#t #t #t #t #t #t)
      (let* ((n (expt 2 2000))
             (a (/ 1 (make-rectangular 0 2.0)))
             (b (/ 1 (make-rectangular 0 +nan.0)))
             (c (/ (make-rectangular n 1.0) (make-rectangular 0 2)))
             (d (/ (make-rectangular 0 2.0))))
        (list (eqv? (real-part a) 0) (= (imag-part a) -0.5)
              (and (eqv? (real-part b) 0) (nan? (imag-part b)))
              (= (imag-part c) (- (/ n 2))) (exact? (imag-part c))
              (eqv? (real-part d) 0))))
(test "exact zero divided by pure imaginary values stays exact"
      '(0 0 0 0 #t #t)
      (list (/ 0 (make-rectangular 0 1.0))
            (/ 0 (make-rectangular 0 -1.0))
            (/ 0 (make-rectangular 0 0.0))
            (/ 0 (make-rectangular 0 +inf.0))
            (nan? (/ 0 (make-rectangular 0 +nan.0)))
            (eqv? (real-part (/ 0 (make-rectangular 0 +nan.0))) 0)))
(test "complex division preserves small representable components"
      #t
      (let* ((z (/ (make-rectangular 1e200 0.0)
                   (make-rectangular 1e-200 1e150)))
             (small (real-part z)))
        (and (< (abs (- (/ small 1e-300) 1.0)) 1e-12)
             (< (abs (- (/ (imag-part z) -1e50) 1.0)) 1e-12))))
(test "complex division preserves product cancellation"
      #t
      (let* ((z (/ (make-rectangular 1.9488787820374163 1.3396338709983568)
                   (make-rectangular 1.948878782037416 1.3396338709983568)))
             (small (imag-part z)))
        (< (abs (- (/ small -5.3186466603311876e-17) 1.0)) 1e-12)))


(test "string concatenates display forms of any objects (MIT 12)" '("" "ab" "12" "abc1.5(1 x)")
      (list (string) (string #\a #\b) (string 1 2) (string "a" 'b #\c 1.5 '(1 "x"))))

(test "file output ports buffer until flush or close (MIT 12)"
      (list #t "hello" '("hello" "abc x1"))
      (let* ((path (temporary-file-path))
             (out (open-output-file path)))
        (write 'hello out)
        (newline out)
        (let* ((before (call-with-input-file path read-line))
               (after (begin (flush-output out)
                             (call-with-input-file path read-line))))
          (write-string "abc" out)
          (write-char #\space out)
          (display 'x1 out)
          (close-port out)
          (let ((lines (call-with-input-file path
                         (lambda (in)
                           (let loop ((acc '()))
                             (let ((line (read-line in)))
                               (if (eof-object? line)
                                   (reverse acc)
                                   (loop (cons line acc)))))))))
            (delete-file path)
            (list (eof-object? before) after lines)))))

(test "textual I/O on binary file ports is refused, also after others close"
      '(#t #t "ok")
      (let* ((path (temporary-file-path))
             (bout (open-binary-output-file path))
             (refused-write
              (guard (e (#t (string-search-forward
                             "not a textual port" (condition/report-string e) 0)))
                (write-char #\a bout)
                #f)))
        (write-u8 65 bout)
        (close-port bout)
        (let* ((bin (open-binary-input-file path))
               (refused-read
                (guard (e (#t (string-search-forward
                               "not a textual port" (condition/report-string e) 0)))
                  (read-char bin)
                  #f)))
          (close-port bin)
          (let ((out (open-output-file path)))
            (write-string "ok" out)
            (close-port out))
          (let ((text (call-with-input-file path read-line)))
            (delete-file path)
            (list (and refused-write #t) (and refused-read #t) text)))))

(test "atoms written to string ports match write-to-string and display"
      '()
      (let loop ((xs (list 0 -7 4611686018427387903 -4611686018427387904
                           (expt 2 62) 1.5 -0.0 (/ 0. 0.) (/ -1. 0.) 1e300
                           #\a #\space #\newline #\x7f #\x1b #\null #\x80 #\xe9
                           #\x3bb #\x200B #\" #\\ #\|
                           'abc '|hello world| (string->symbol "")
                           (string->symbol "#foo") (string->symbol "1abc")
                           '... (string->symbol ".") '|a\|b| (string->symbol "Λ")
                           (string->symbol "#t") #t #f '()))
                 (bad '()))
        (if (null? xs)
            (reverse bad)
            (let* ((x (car xs))
                   (written (call-with-output-string (lambda (p) (write x p))))
                   (shared (call-with-output-string (lambda (p) (write-shared x p))))
                   (simple (call-with-output-string (lambda (p) (write-simple x p))))
                   (displayed
                    (if (eqv? x #\null)
                        ""
                        (call-with-output-string (lambda (p) (display x p)))))
                   (expected-display
                    (cond ((eqv? x #\null) "")
                          ((char? x) (string x))
                          ((symbol? x) (symbol->string x))
                          (else (write-to-string x)))))
              (loop (cdr xs)
                    (if (and (string=? written (write-to-string x))
                             (string=? shared written)
                             (string=? simple written)
                             (string=? displayed expected-display))
                        bad
                        (cons (list x written displayed) bad)))))))
;; Both engines read a loaded file through one reader helper.
(test "load retries a missing name with .scm appended, as MIT does" '(42 43)
      (let* ((base (temporary-file-path))
             (path (string-append base ".scm")))
        (call-with-output-file path
          (lambda (p) (write '(define load-scm-fallback 42) p)
                      (write 'load-scm-fallback p)))
        (let ((r (load base)))
          (delete-file path)
          (list r (+ load-scm-fallback 1)))))
(test "load of an empty file and a missing file in both engines" '(#t "load: cannot open file: /nonexistent/vesper-none")
      (let ((path (temporary-file-path)))
        (call-with-output-file path (lambda (p) #t))
        (load path)
        (delete-file path)
        (list #t (arity-test-message (lambda () (load "/nonexistent/vesper-none"))))))
(test "control primitives check their counts from the primitive table"
      (list (arity-message "call-with-values" "1 argument" "exactly 2 arguments")
            (arity-message "interaction-environment" "1 argument"
                           "exactly 0 arguments")
            (arity-message "eval" "1 argument" "exactly 2 arguments")
            (arity-message "load" "2 arguments" "exactly 1 argument")
            (arity-message "gc-flip" "2 arguments" "exactly 0 arguments")
            "The object 1, passed as an argument to load, is not the correct type.")
      (map arity-test-normalized
           (list (lambda () (call-with-values 1))
                 (lambda () (interaction-environment 1)) (lambda () (eval 1))
                 (lambda () (load "a" "b")) (lambda () (gc-flip 1 2))
                 (lambda () (load 1)))))
(test "closure arity errors name the procedure in both engines"
      '("arity-two] has been called with 1 argument; it requires exactly 2 arguments."
        "arity-rest] has been called with 0 arguments; it requires at least 1 argument.")
      (let ()
        (define (arity-two a b) a)
        (define (arity-rest a . r) a)
        (map (lambda (thunk)
               ;; From the name on: the hash number depends on what ran before.
               (let ((m (arity-test-message thunk)))
                 (substring m (string-search-forward "arity-" m 0)
                            (string-length m))))
             (list (lambda () (arity-two 1)) (lambda () (arity-rest))))))
(test "load skips a directory of the given name for NAME.scm, as MIT does" 'dir-scm
      (let* ((base (temporary-file-path))
             (path (string-append base ".scm")))
        (make-directory base)
        (call-with-output-file path (lambda (p) (write ''dir-scm p)))
        (let ((r (load base)))
          (delete-file path)
          (delete-directory base)
          r)))
(test "load of an empty file returns the unspecific object in both engines" #t
      (let ((path (temporary-file-path)))
        (call-with-output-file path (lambda (p) #t))
        (let ((r (load path)))
          (delete-file path)
          (eq? r (if #f #f)))))
(test "apply with only a procedure calls it with no arguments, as in MIT"
      (list '() 7 '(1 . #f)
            (arity-message "apply" "0 arguments" "at least 1 argument"))
      (list (apply list) (apply (lambda () 7)) (procedure-arity apply)
            (arity-test-normalized (lambda () (apply)))))
(test "#!optional arity: procedure-arity and both arity errors in both engines"
      '((1 . 2)
        "has been called with 3 arguments; it requires between 1 and 2 arguments."
        "has been called with 0 arguments; it requires between 1 and 2 arguments.")
      (let ()
        (define (arity-opt a #!optional b) a)
        (cons (procedure-arity arity-opt)
              (map (lambda (thunk)
                     (let ((m (arity-test-message thunk)))
                       (substring m (string-search-forward "has been" m 0)
                                  (string-length m))))
                   (list (lambda () (arity-opt 1 2 3))
                         (lambda () (arity-opt)))))))

;;; ============================================================================
;;; The unspecific object (MIT)
;;; ============================================================================

(test "one-armed if, cond and case yield #!unspecific"
      '(#!unspecific #!unspecific #!unspecific #!unspecific #!unspecific)
      (list (if #f #f) (cond (#f 1)) (case 1 ((2) 3)) (when #f 1) (begin)))
(test "#!unspecific reads as the unspecific object"
      '(#t #f #f #f)
      (list (eq? '#!unspecific (if #f #f)) (null? (if #f #f))
            (boolean? (if #f #f)) (symbol? (if #f #f))))
(test "mutators and output procedures return #!unspecific"
      '(#!unspecific #!unspecific #!unspecific #!unspecific #!unspecific
        #!unspecific #!unspecific #!unspecific)
      (let ((p (list 1)) (v (vector 1)) (s (make-string 1 #\a))
            (h (make-equal-hash-table)) (out (open-output-string)))
        (list (set-car! p 2) (set-cdr! p '()) (vector-set! v 0 2)
              (string-set! s 0 #\b) (hash-table-set! h 1 2)
              (display "x" out) (newline out) (for-each car '()))))
(test "vector-set! and set-car! still store their values"
      '((2) #(3))
      (let ((p (list 1)) (v (vector 1)))
        (set-car! p 2) (vector-set! v 0 3) (list p v)))
(test "#!unspecific writes as itself"
      "(#!unspecific)"
      (call-with-output-string (lambda (port) (write (list (if #f #f)) port))))
(test "set! returns the previous value, as in MIT"
      '(1 1 2)
      (let ((x 1))
        (define (local y) (set! y 5))
        (list (set! x 2) (local 1) x)))
(test "set! of an unassigned variable returns #!unspecific"
      #!unspecific
      (letrec ((f (lambda () (set! g 1))) (g (f))) (f)))
(test "do with no result expressions returns its test value"
      '((2) #t 5)
      (list (do ((i 0 (+ i 1))) ((memv i '(2))))
            (do ((i 0 (+ i 1))) ((= i 3)))
            (do ((i 0 (+ i 1))) ((= i 5) i))))
(test "named let still calls its loop procedure"
      10
      (let loop ((i 0) (acc 0)) (if (= i 5) acc (loop (+ i 1) (+ acc i)))))
(test "hash-table-delete! counts the entries it removed"
      '(1 0)
      (let ((h (make-equal-hash-table)))
        (hash-table-set! h 'a 1)
        (list (hash-table-delete! h 'a) (hash-table-delete! h 'a))))
(test "bytevector-copy! returns the index past the copied bytes"
      3
      (bytevector-copy! (make-bytevector 4 0) 1 (bytevector 1 2)))
(test "MIT character names"
      '(27 10 0 12 127 65 #t)
      (list (char->integer #\altmode) (char->integer #\linefeed)
            (char->integer #\nul) (char->integer #\page)
            (char->integer #\rubout) (char->integer #\U+41)
            (char=? (name->char "U+41") #\A)))
(test "control characters write in lower-case hex"
      "#\\x1"
      (call-with-output-string (lambda (p) (write (integer->char 1) p))))
(test "ports and hash tables print as MIT's do"
      '(#t #t #t)
      (list (string-prefix? "#[textual-input-port "
                            (write-to-string (open-input-string "x")))
            (string-suffix? " from string]"
                            (write-to-string (open-input-string "x")))
            (string-prefix? "#[hash-table "
                            (write-to-string (make-equal-hash-table)))))
(test "substring-fill! fills a range"
      "abbd"
      (let ((s (string-copy "abcd"))) (substring-fill! s 1 3 #\b) s))

(test "string escapes use MIT's lower-case hex and escape format characters"
      "\"\\x1;\\x1b;\\x7f;λ\\x200b;　\\x85;\""
      (write-to-string
       (string (integer->char 1) (integer->char 27) (integer->char 127) #\λ
               (integer->char #x200B) (integer->char #x3000)
               (integer->char #x85))))
(test "make-vector fills with #f by default, as in MIT" #(#f #f) (make-vector 2))
(test "equal? and structural tables distinguish separate NaNs"
      '(#t #f #f #t #f found missing 2)
      (let* ((a (string->number "+nan.0")) (b (string->number "+nan.0"))
             (h (make-equal-hash-table)))
        (hash-table-set! h (list a) 'found)
        (list (equal? a a) (equal? a b) (equal? (vector a) (vector b))
              (equal? (list a) (list a)) (equal? 0.0 -0.0)
              (hash-table-ref/default h (list a) 'missing)
              (hash-table-ref/default h (list b) 'missing)
              (length (delete-duplicates (list a b a))))))
(test "distinct NaNs are not eqv?, the same NaN object is"
      '(#f #t #f)
      (let ((x (/ 0. 0.)))
        (list (eqv? x (- x)) (eqv? x x) (eqv? 0. -0.))))

(test "fresh-line starts a new line only when needed"
      "a\nb\n"
      (call-with-output-string
       (lambda (p)
         (fresh-line p) (display "a" p) (fresh-line p) (fresh-line p)
         (write-string "b\n" p) (fresh-line p))))
(test "fresh-line on a bytevector port"
      #u8(97 10)
      (let ((p (open-output-bytevector)))
        (fresh-line p) (display "a" p) (fresh-line p) (fresh-line p)
        (get-output-bytevector p)))
(test "fresh-line returns unspecific" #!unspecific
      (fresh-line (open-output-string)))

;;; Port input: the reader tracks a file port's offset without ftell, and
;;; reads a string port's buffer in place
(test "read-char, peek-char, unread-char, read-line, read-string and read mix on a file port"
      '(#\a #\b b #\space cd " tail" (x y) #\newline #\newline z "" "line"
        "λé " (ü) " rest" #t)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (o)
            (write-string "ab cd tail\n(X y)\nZ\nline\nλé (ü) rest" o)))
        (let* ((p (open-input-file path))
               (c1 (read-char p))
               (pk (peek-char p))
               (d1 (read p))
               (c2 (read-char p))
               (u (unread-char c2 p))
               (d2 (read p))
               (l1 (read-line p))
               (d3 (read p))
               (c3 (read-char p))
               (u2 (unread-char c3 p))
               (c4 (read-char p))
               (d4 (read p))
               (l2 (read-line p))
               (l3 (read-line p))
               (s1 (read-string 3 p))
               (d5 (read p))
               (l4 (read-line p))
               (e (read p)))
          (close-port p)
          (delete-file path)
          (list c1 pk d1 c2 d2 l1 d3 c3 c4 d4 l2 l3 s1 d5 l4 (eof-object? e)))))
(test "#!no-fold-case on a file port survives read-char between reads"
      '(|FOO| #\space |BAR|)
      (let ((path (temporary-file-path)))
        (call-with-output-file path
          (lambda (o) (write-string "#!no-fold-case FOO BAR" o)))
        (let* ((p (open-input-file path))
               (a (read p))
               (c (read-char p))
               (b (read p)))
          (close-port p)
          (delete-file path)
          (list a c b))))
(test "read-u8, peek-u8 and read-bytevector interleave on a binary file"
      '(0 1 #u8(1 2 3) 4 5 #u8(5 6 7 8 9) #t)
      (let ((path (temporary-file-path)))
        (call-with-binary-output-file path
          (lambda (o) (write-bytevector (bytevector 0 1 2 3 4 5 6 7 8 9) o)))
        (let* ((b (open-binary-input-file path))
               (a (read-u8 b)) (pk (peek-u8 b)) (bv (read-bytevector 3 b))
               (c (read-u8 b)) (pk2 (peek-u8 b)) (bv2 (read-bytevector 10 b))
               (e (read-u8 b)))
          (close-port b)
          (delete-file path)
          (list a pk bv c pk2 bv2 (eof-object? e)))))
(test "successive reads from a string port keep its position in characters"
      '(λx "é" (ü) abc #\space "rest" "next" #t)
      (let* ((q (open-input-string "λx \"é\" (ü) ABC rest\nnext"))
             (d1 (read q)) (d2 (read q)) (d3 (read q)) (d4 (read q))
             (c (read-char q)) (l1 (read-line q)) (l2 (read-line q))
             (e (read q)))
        (list d1 d2 d3 d4 c l1 l2 (eof-object? e))))
(test "string port read leaves a peeked delimiter unread"
      '(abc #\( (1 2) #t)
      (let* ((q (open-input-string "abc(1 2)"))
             (a (read q)) (c (peek-char q)) (b (read q)))
        (list a c b (eof-object? (read q)))))
(test "a string port read error moves past the bad datum"
      '("a dot must be followed by an object" 42 #t)
      (let* ((r (open-input-string "(1 . ) 42"))
             (msg (guard (e (#t (condition/report-string e))) (read r)))
             (n (read r)))
        (list msg n (eof-object? (read r)))))
(test "#!fold-case state persists across string port reads with read-char between"
      '(|FOO| #\space |BAR| baz)
      (let* ((q (open-input-string "#!no-fold-case FOO BAR #!fold-case BAZ"))
             (a (read q)) (c (read-char q)) (b (read q)) (z (read q)))
        (list a c b z)))
;;; Primitive guards skip their lookup until the name is defined or assigned
(define (guarded-exp x) (exp x))
(define guarded-exp-orig exp)
(define guarded-results (list (guarded-exp 0)))
(define (exp x) 'redefined)
(set! guarded-results (cons (guarded-exp 0) guarded-results))
(set! exp guarded-exp-orig)
(set! guarded-results (cons (guarded-exp 0) guarded-results))
(test "guarded primitive calls see a top-level redefinition and set!"
      '(1 redefined 1) (reverse guarded-results))
(define (guarded-downcase c) (char-downcase c))
(test "assigning through a renamed import reaches guarded calls of the name"
      '(#\a #\Z #\a)
      (let ((orig char-downcase) (before (guarded-downcase #\A)))
        (set! builtin-char:char-downcase (lambda (c) #\Z))
        (let ((during (guarded-downcase #\A)))
          (set! builtin-char:char-downcase orig)
          (list before during (guarded-downcase #\A)))))
(define-syntax guarded-def (syntax-rules () ((_ n v) (define n v))))
(define (guarded-vref v) (vector-ref v 0))
(define (guarded-shadow v)
  (guarded-def vector-ref (lambda (v i) 'shadowed))
  (vector-ref v 0))
(test "a macro's internal definition shadows a guarded primitive locally"
      '(shadowed 1 local 1)
      (list (guarded-shadow (vector 1)) (guarded-vref (vector 1))
            (let ((vector-ref (lambda (v i) 'local))) (vector-ref (vector 1) 0))
            (guarded-vref (vector 1))))
(define guarded-round-orig round)
(begin (define (guarded-round x) (round x))
       (define round (lambda (x) 'same-form))
       (define guarded-round-result (guarded-round 1.5)))
(set! round guarded-round-orig)
(test "a guard compiled before its name's definition in the same form"
      '(same-form 2.) (list guarded-round-result (guarded-round 1.5)))
(define (guarded-gcd a b) (gcd a b))
(test "eval of a definition reaches guarded calls" '(6 evaled 6)
      (let ((orig gcd) (before (guarded-gcd 12 18)))
        (eval '(define gcd (lambda (a b) 'evaled)) system-global-environment)
        (let ((during (guarded-gcd 12 18)))
          (set! gcd orig)
          (list before during (guarded-gcd 12 18)))))
(define (guarded-lcm a b) (lcm a b))
(test "fluid-let of a guarded primitive" '(fluid 6)
      (list (fluid-let ((lcm (lambda (a b) 'fluid))) (guarded-lcm 2 3))
            (guarded-lcm 2 3)))

;;; Fixnum arguments stay unboxed in a stack-local procedure's slots
(define (fixnum-params a b) (list (eq? a b) (eqv? a 5) (+ a b) (* a b)))
(test "fixnum arguments to stack-local procedures" '((#t #t 10 25) (#f #f 7 12))
      (list (fixnum-params 5 5) (fixnum-params 3 4)))
(define (fixnum-reentry a b)
  (let ((r (call-with-current-continuation (lambda (c) (set! fixnum-k c) 0))))
    (+ a b r)))
(define fixnum-k #f)
(test "re-entering a continuation captured with fixnum parameters" '(3 4 5)
      (let ((out '()))
        (let ((v (fixnum-reentry 1 2)))
          (set! out (cons v out))
          (if (< v 5) (fixnum-k (- v 2)) (reverse out)))))

;;; Stack-local prediction over several parameters; macro pattern registry
(test "closures and assignments pick out single parameters" '(2 8 (1 2 30) (0 5 0))
      (let ((capture-middle (lambda (a b c) (lambda () b)))
            (capture-last (lambda (a b c d e f g h) (lambda () h)))
            (assign-last (lambda (a b c) (set! c (* c 10)) (list a b c)))
            (counter (lambda (a b c)
                       (let ((k (lambda () (set! b (+ b 5)))))
                         (k)
                         (list a b c)))))
        (list ((capture-middle 1 2 3)) ((capture-last 1 2 3 4 5 6 7 8))
              (assign-last 1 2 3) (counter 0 0 0))))
(test "a let of more than 64 bindings captures and assigns late ones" '(2 66 167 69)
      (let ((r ((lambda (n)
                  (let ((x0 0) (x1 1) (x2 2) (x3 3) (x4 4) (x5 5) (x6 6) (x7 7) (x8 8) (x9 9)
                        (x10 10) (x11 11) (x12 12) (x13 13) (x14 14) (x15 15) (x16 16) (x17 17)
                        (x18 18) (x19 19) (x20 20) (x21 21) (x22 22) (x23 23) (x24 24) (x25 25)
                        (x26 26) (x27 27) (x28 28) (x29 29) (x30 30) (x31 31) (x32 32) (x33 33)
                        (x34 34) (x35 35) (x36 36) (x37 37) (x38 38) (x39 39) (x40 40) (x41 41)
                        (x42 42) (x43 43) (x44 44) (x45 45) (x46 46) (x47 47) (x48 48) (x49 49)
                        (x50 50) (x51 51) (x52 52) (x53 53) (x54 54) (x55 55) (x56 56) (x57 57)
                        (x58 58) (x59 59) (x60 60) (x61 61) (x62 62) (x63 63) (x64 64) (x65 65)
                        (x66 66) (x67 67) (x68 68) (x69 69))
                    (set! x67 (+ x67 n))
                    (list (lambda () x2) (lambda () x66) x67 x69)))
                100)))
        (list ((car r)) ((cadr r)) (caddr r) (cadddr r))))
(test "macros stay usable after many definitions and redefinitions" '(3 (1 2 3) 7)
      (let loop ((i 0))
        (if (< i 300)
            (begin
              (eval '(define-syntax registry-probe
                       (syntax-rules () ((_ a) a) ((_ a b) (+ a b)) ((_ a b c) (list a b c))))
                    system-global-environment)
              (loop (+ i 1)))
            (list (eval '(registry-probe 1 2) system-global-environment)
                  (eval '(registry-probe 1 2 3) system-global-environment)
                  (eval '(let-syntax ((seven (syntax-rules () ((_) 7)))) (seven))
                        system-global-environment)))))
;; Standard library fast paths: the traversals test pairs inline and call
;; null-list? only at the end, map and the folds have two-list loops, and
;; the multi-list paths no longer call the public map per element. Errors
;; and end conditions must be unchanged.
(define (%report thunk)
  (guard (e (#t (list 'error (condition/report-string e)))) (thunk)))
(test "single-list traversals still report an improper tail"
      '((1 2) (error "The object 3, passed as an argument to for-each, is not the correct type.")
        (error "The object 2, passed as an argument to fold, is not the correct type.")
        (error "The object 2, passed as an argument to fold, is not the correct type.")
        (error "The object (1 . 2), passed as an argument to count, is not the correct type.")
        (error "The object 2, passed as an argument to any, is not the correct type."))
      (let ((seen '()))
        (list (begin (%report (lambda () (for-each (lambda (x) (set! seen (cons x seen)))
                                                    '(1 2 . 3))))
                     (reverse seen))
              (%report (lambda () (for-each (lambda (x) x) '(1 2 . 3))))
              (%report (lambda () (fold + 0 '(1 . 2))))
              (%report (lambda () (fold-left + 0 '(1 . 2))))
              (%report (lambda () (count odd? '(1 . 2))))
              (%report (lambda () (there-exists? '(1 . 2) even?))))))
(test "a procedure that cuts the list mid-walk meets the end check"
      '((error "The object end, passed as an argument to for-each, is not the correct type.")
        (error "The object end, passed as an argument to fold, is not the correct type.")
        (error "The object end, passed as an argument to fold, is not the correct type."))
      (list (let ((xs (list 1 2 3)))
              (%report (lambda () (for-each (lambda (x) (set-cdr! xs 'end)) xs))))
            (let ((xs (list 1 2 3)))
              (%report (lambda () (fold (lambda (x acc) (set-cdr! xs 'end) acc) 0 xs))))
            (let ((xs (list 1 2 3)))
              (%report (lambda () (fold-left (lambda (acc x) (set-cdr! xs 'end) acc) 0 xs))))))
(test "two-list map, for-each and folds stop at the shorter list"
      '((2 4) (11 22) (2 4) 6 (3 b 2 a 1) ((1 2 a) 3 b) (1 2 3) (5 7 9)
        (a 1 b 2))
      (let ((seen '()))
        (list (map + '(1 2 3) '(1 2))
              (map + '(1 2) (circular-list 10 20))
              (map + '(1 2) '(1 2 . tail))
              (fold + 0 '(1 2) '(1 2 3))
              (fold cons* '(1) '(2 3) '(a b c))
              (fold-left list '1 '(2 3) '(a b c))
              (begin (for-each (lambda (a b) (set! seen (cons (+ a b) seen)))
                               '(0 1 2) (circular-list 1))
                     (reverse seen))
              (map + '(1 2 3) '(1 1 1) '(3 4 5 6))
              (append-map list '(a b) '(1 2)))))
(test "two-list traversals report an improper tail they reach"
      '((error "The object tail, passed as an argument to map, is not the correct type.")
        (error "The object tail, passed as an argument to for-each, is not the correct type.")
        (error "The object tail, passed as an argument to fold, is not the correct type.")
        (error "The object tail, passed as an argument to fold, is not the correct type."))
      (list (%report (lambda () (map + '(1 2) '(1 . tail))))
            (%report (lambda () (for-each + '(1 . tail) '(1 2))))
            ; The folds check every tail at the end, as MIT does.
            (%report (lambda () (fold + 0 '(1) '(1 . tail))))
            (%report (lambda () (fold-left + 0 '(1) '(1 . tail))))))
(test "multi-list folds and searches agree with their one-element calls"
      '(21 (1 a x 2 b y init) #t 3 (5 7 9) 2 (5 9) ((1 4) (2 5)))
      (list (fold + 0 '(1 2) '(3 4) '(5 6 7))
            (fold-right cons* '(init) '(1 2) '(a b) '(x y))
            (every < '(1 2) '(2 3) '(3 4))
            (any (lambda (a b c) (and (= (+ a b) c) c)) '(1 2) '(0 1) '(9 3))
            (filter-map (lambda (a b) (and (odd? (+ a b)) (+ a b))) '(1 2 3 4) '(4 5 5 5))
            (count < '(1 5 2) '(2 3 4))
            (pair-fold-right (lambda (a b acc) (cons (+ (car a) (car b)) acc)) '()
                             '(1 4) '(4 5))
            (let ((acc '()))
              (pair-for-each (lambda (a b) (set! acc (cons (list (car a) (car b)) acc)))
                             '(1 2) '(4 5 6))
              (reverse acc))))
(test "re-entering a two-list map returns fresh lists"
      '((1 2 3) (1 9 3))
      (let ((k #f) (results '()))
        (let ((r (map (lambda (a b)
                        (if (= a 2) (call/cc (lambda (c) (set! k c) (* a b))) a))
                      '(1 2 3) '(1 1 1))))
          (set! results (cons r results))
          (if (= (length results) 1) (k 9))
          (reverse results))))
(test "lset operations with the standard and other equivalences"
      '((2 3 2) (1 4) (5 1 2 3 4) (a b) ("y" "x") (1 2 3) #t #f #t (1.0) (2.0 3.0) (2 3) (c a b))
      (list (lset-intersection eqv? '(1 2 3 2 4) '(2 3) '(3 2 5))
            (lset-difference eq? '(1 2 3 4) '(2) '(3))
            (lset-union eqv? '(1 2 3 4) '(5 1) '(4))
            (lset-intersection equal? '(a b) '(a b))
            (lset-union equal? (list "x") (list "y" (string #\x)))
            (lset-adjoin eqv? '(1 2 3) 2 3)
            (lset= eq? '(a b) '(b a))
            (lset<= eqv? '(1 2) '(2))
            (lset<= equal? '("a") '("b" "a"))
            ; = sees 1 and 1.0 as equal, unlike eqv?
            (lset-difference = '(1.0 2.0 3.0) '(2 3))
            (lset-intersection = '(1.0 2.0 3.0) '(2 3))
            ; A non-symmetric elt= still receives (element-of-first other).
            (lset-intersection (lambda (a b) (> a b)) '(1 2 3) '(1))
            (lset-adjoin (lambda (a b) (eq? a b)) '(a b) 'c 'a)))
(test "finite-list checks of proper, dotted and circular lists"
      '(3 2 (1 2) #f #t #f #f (1 2 . 3) (error "last: circular list"))
      (list (last '(1 2 3)) (last '(1 2 . 3)) (except-last-pair! (list 1 2 3))
            (dotted-list? '(1 2)) (dotted-list? '(1 . 2)) (dotted-list? (circular-list 1))
            (dotted-list? '())
            (append! (list 1) '(2 . 3))
            (%report (lambda () (last (circular-list 1 2))))))
(test "digit-value and char->digit, ASCII and beyond"
      '((0 9 #f #f) (9 3) (7 #f 15 35 35 #f #f) 9 #f #f)
      (list (map digit-value (list #\0 #\9 #\a #\x))
            (list (digit-value (integer->char #x669)) (digit-value (integer->char #xFF13)))
            (list (char->digit #\7) (char->digit #\8 8) (char->digit #\f 16)
                  (char->digit #\Z 36) (char->digit #\z 36) (char->digit #\z 35)
                  (char->digit #\@ 36))
            (char->digit (integer->char #x669) 10)
            (char->digit (integer->char #x669) 9)
            (char->digit #\space)))
(test "string-builder joins characters and strings in order"
      '("abcdxyz" 7 "" #t "q" "qr" #t (error "string: character cannot be stored in a string"))
      (let ((b (string-builder)) (s (string-copy "cd")))
        (b #\a) (b #\b) (b s) (b "") (b #\x) (b "yz")
        (string-set! s 0 #\!)
        (list (b) (b 'count)
              (begin (b 'reset!) (b)) (b 'empty?)
              (begin (b #\q) (b 'immutable))
              (begin (b #\r) (b 'mutable))
              (not (eq? (b) (b)))
              (%report (lambda () (b #\null))))))
(test "string-map, string-for-each and two-sequence vector traversals"
      '("ABC" (#\a #\b) "ad" #(5 7) (1 3) "λ𝄞X" (error "string-map: expected character"))
      (list (string-map char-upcase "abc")
            (let ((seen '())) (string-for-each (lambda (c) (set! seen (cons c seen))) "ba") seen)
            (string-map (lambda (a b) (if (char<? a b) a b)) "axe" "dd")
            (vector-map + #(1 2 3) #(4 5))
            (let ((seen '()))
              (vector-for-each (lambda (a b) (set! seen (cons (+ a b) seen))) #(0 1) #(1 2 3))
              (reverse seen))
            (string-map (lambda (c) (if (char=? c #\x) #\X c)) "λ𝄞x")
            (%report (lambda () (string-map (lambda (c) 1) "ab")))))
(test "native string sorts are stable and match the general sort"
      '(#t #t ("a" "b" "c") #("a" "b") ("b" "a" 1) ("c" "a" "b"))
      (let* ((strings (map (lambda (i) (number->string (modulo (* i 7) 5))) (iota 40)))
             (same? (lambda (a b) (and (= (length a) (length b)) (every eq? a b)))))
        (list (same? (sort strings string<?) (sort strings (lambda (a b) (string<? a b))))
              (same? (sort strings string>?) (sort strings (lambda (a b) (string>? a b))))
              (sort (list "c" "a" "b") string<?)
              (let ((v (vector "b" "a"))) (sort! v string<?) v)
              (sort (list "b" "a" 1) (lambda (a b) #f))
              (sort (list "c" "a" "b") string<? (lambda (s) (if (string=? s "c") "" s))))))
(test "max and min over long and mixed argument lists"
      '(999 0 5.0 1.0 1/2 -1/3 1e30 +inf.0 (error "The object x, passed as an argument to max, is not the correct type."))
      (list (apply max (iota 1000)) (apply min (iota 1000))
            (max 1 2 3 4 5.) (min 5 4 3 2 1.)
            (max 1/3 1/2 -1) (min 1/3 1/2 -1/3)
            (max (expt 10 29) 1e30 -inf.0) (max 1 +nan.0 +inf.0)
            (%report (lambda () (max 1 2 'x 3)))))
(test "named let binds the loop name only around its body"
      '((1 2 3) 5 (3 2 1) 7)
      (let ((loop 3))
        (list (let loop ((i loop) (acc '())) (if (= i 0) acc (loop (- i 1) (cons i acc))))
              (let loop () 5)
              (let ((r '()))
                (let lp ((i 1) (keep (lambda (x) x)))
                  (if (<= i 3) (begin (set! r (cons (keep i) r)) (lp (+ i 1) keep))))
                r)
              (let f ((n 7)) (if (procedure? f) n 0)))))

;;; string-set! that changes a character's UTF-8 width splices in place
(test "width-changing string-set! agrees with a vector model"
      '(60 #t #t #t)
      (let* ((chars (vector #\a #\x3bb #\x96ea #\x1d11e #\z #\xe9))
             (n 60) (s (make-string n #\-)) (m (make-vector n #\-)) (ok #t))
        (do ((k 0 (+ k 1))) ((= k 3000))
          (let ((i (modulo (* k 7919) n))
                (c (vector-ref chars (modulo (* k 31) (vector-length chars))))
                (j (modulo (* k 13) n)))
            (string-set! s i c)
            (vector-set! m i c)
            (if (not (char=? (string-ref s j) (vector-ref m j)))
                (set! ok #f))))
        (list (string-length s) ok
              (string=? s (list->string (vector->list m)))
              (string=? (substring s 3 9)
                        (list->string (vector->list (subvector m 3 9)))))))
(test "filling a string with wide characters and narrowing it back"
      '(#t 2000 #t "abaa" "ABAA" (1) #t)
      (let ((s (make-string 2000 #\a)) (t (make-string 4 #\a)))
        (do ((i 0 (+ i 1))) ((= i 2000)) (string-set! s i #\x3bb))
        (let ((wide (string=? s (make-string 2000 #\x3bb))))
          (do ((i 0 (+ i 1))) ((= i 2000)) (string-set! s i #\a))
          (string-set! t 1 #\x3bb)
          (string-set! t 1 #\b)
          (list wide (string-length s) (string=? s (make-string 2000 #\a))
                t (string-upcase t) (string-search-all "b" t)
                (string-ci=? t "AbAA")))))
(test "interleaved width changes keep nested slices and their ports current"
      '(#\a #t #t #\𝄞 #\b #t #t #t)
      (let* ((s (make-string 514 #\a))
             (outer (string-slice s 1 513))
             (inner (string-slice outer 1 511))
             (other (make-string 512 #\x))
             (port (open-input-string inner 255 258))
             (first (read-char port)))
        (do ((i 0 (+ i 1))) ((= i 512))
          (string-set! outer i #\𝄞)
          (string-set! other i #\雪))
        (let ((wide (string=? inner (make-string 510 #\𝄞)))
              (snow (string=? other (make-string 512 #\雪)))
              (middle (read-char port)))
          (do ((i 511 (- i 1))) ((< i 0))
            (string-set! s (+ i 1) #\b)
            (string-set! other i #\λ))
          (list first wide snow middle (read-char port)
                (string=? (string-upcase inner) (make-string 510 #\B))
                (string=? s (string-append "a" (make-string 512 #\b) "a"))
                (string=? other (make-string 512 #\λ))))))
(test "width-changing string-set! through parents, slices and ports"
      '(("λb雪def" "b雪d" 3) ("λ雪Ωxef" "雪Ωx" #\雪 #\Ω) ("λ雪yxef" "雪yx")
        (#\λ #\l #\Ω #\o) "λa")
      (let* ((s (string-copy "abcdef")) (v (string-slice s 1 4))
             (first (begin (string-set! s 0 #\λ) (string-set! s 2 #\雪)
                           (list (string-copy s) (string-copy v)
                                 (string-length v))))
             (second (begin (string-set! v 0 #\雪) (string-set! v 1 #\Ω)
                            (string-set! v 2 #\x)
                            (list (string-copy s) (string-copy v)
                                  (string-ref s 1) (string-ref v 1))))
             (third (begin (string-set! v 1 #\y)
                           (list (string-copy s) (string-copy v))))
             (h (string-copy "hello")) (p (open-input-string h)))
        (read-char p)
        (string-set! h 1 #\λ)
        (string-set! h 3 #\Ω)
        (let* ((a (read-char p)) (b (read-char p)) (c (read-char p))
               (d (read-char p)))
          (list first second third (list a b c d)
                (begin (string-set! s 1 #\a) (substring s 0 2))))))
(test "range edits refresh ports on the parent and slice"
      '(#\雪 #\雪 #\雪 #\雪 "a雪雪efggh" "雪雪efgg" 8)
      (let* ((s (string-copy "abcdefgh")) (p (open-input-string s))
              (v (string-slice s 1 7)) (q (open-input-string v)))
         (read-char p)
         (string-fill! v #\雪 0 3)
         (let* ((a (read-char p)) (b (read-char q)))
            (string-copy! s 2 s 3 7)
            (gc-flip)
            (let* ((c (read-char p)) (d (read-char q)))
              (list a b c d s v (string-length s))))))
(test "width-changing string-set! still rejects literals" 'error
      (call-with-current-continuation
       (lambda (k)
         (with-exception-handler (lambda (e) (k 'error))
           (lambda () (string-set! "abc" 0 #\λ) 'no-error)))))
;;; #!default is a distinct self-evaluating object, and #!optional / #!rest
;;; are lambda-list marker objects rather than symbols, as in MIT.
(define (default-probe #!optional o) o)
(define (default-probe-2 #!optional o) (if (default-object? o) 'dflt o))
(test "an unsupplied optional is the default object, not a symbol"
      '(#t #f #t "#!default")
      (list (eq? (default-probe) #!default) (symbol? (default-probe))
            (default-object? (default-probe))
            (write-to-string (default-probe))))
(test "#!default evaluates to itself and can be passed explicitly"
      '(#!default dflt dflt 3 #t #f)
      (list #!default (default-probe-2) (default-probe-2 #!default)
            (default-probe-2 3) (default-object? #!default)
            (default-object? 'x)))
(test "the symbol |#!default| is an ordinary symbol"
      '(#f |#!default| #t)
      (let ((s (string->symbol "#!default")))
        (list (default-object? s) (default-probe-2 s) (symbol? s))))
(test "lambda-list markers and #!default are not symbols"
      '(#f #f #f #f)
      (map symbol? '(#!optional #!rest #!default #!unspecific)))
(test "lambda-list markers and #!default write without bars"
      "(#!optional #!rest #!default)"
      (write-to-string '(#!optional #!rest #!default)))
(test "lambda-list markers evaluate to themselves"
      '(#t #t)
      (list (eq? #!optional '#!optional) (eq? #!rest '#!rest)))
(test "#!optional lambda lists keep their arity"
      '((1 . 2) (1 . #f) (3 . 3))
      (list (procedure-arity (lambda (a #!optional b) a))
            (procedure-arity (lambda (a #!optional b #!rest c) a))
            ;; A symbol spelled like a marker is an ordinary parameter.
            (procedure-arity
             (eval (list 'lambda (list 'a (string->symbol "#!optional") 'b) 'b)
                   (interaction-environment)))))
(test "eval of a constructed #!optional lambda list"
      '(#!default 2)
      (let ((p (eval (list 'lambda (list 'a '#!optional 'b) 'b)
                     (interaction-environment))))
        (list (p 1) (p 1 2))))
;;; The writer: streams, multiple values, uninterned symbols, symbol bars (MIT)
(test "a pair whose cdr is a promise writes as a stream"
      '("{1 ...}" "{0 1 2 3 ...}" "{1 2}" "{1 . 2}" "{1 . 5}" "{1 . (2 . 3)}"
        "{1 2 . 3}" "{1 . #(1 2)}" "{{1}}")
      (list (write-to-string (stream 1 2))
            (let ((s (let loop ((n 0)) (cons-stream n (loop (+ n 1))))))
              (stream-head s 3)
              (write-to-string s))
            (let ((s (stream 1 2))) (stream->list s) (write-to-string s))
            (let ((p (cons 1 (delay 2)))) (force (cdr p)) (write-to-string p))
            (write-to-string (cons 1 (make-promise 5)))
            (let ((s (cons-stream 1 (cons 2 3)))) (stream-cdr s) (write-to-string s))
            (write-to-string (cons 1 (make-promise (cons 2 (make-promise 3)))))
            (let ((s (cons-stream 1 (vector 1 2)))) (stream-cdr s) (write-to-string s))
            (write-to-string (cons (cons 1 (make-promise '())) (make-promise '())))))
(test "streams inside data, under display, and promise records"
      '("(1 {2 ...})" "#({1 ...})" "({1 ...} . 2)" "{a ...}" "{\"a\" ...}"
        "(1 2 . #[promise" "{1 . #[promise")
      (list (write-to-string (list 1 (cons-stream 2 3)))
            (write-to-string (vector (stream 1 2)))
            (write-to-string (cons (stream 1) 2))
            (call-with-output-string (lambda (p) (display (cons-stream "a" '()) p)))
            (write-to-string (cons-stream "a" '()))
            ;; Only a pair whose own cdr is a promise starts a stream.
            (string-head (write-to-string (cons 1 (cons 2 (delay 3)))) 16)
            ;; A forced value that is itself a promise ends the stream.
            (let ((s (cons-stream 1 (delay 5))))
              (stream-cdr s)
              (string-head (write-to-string s) 14))))
(test "cyclic and shared streams terminate with datum labels"
      '("#0={1 . #0#}" "#0={1 2 . #0#}" "#0={1 . #0#}" "#0={#0# ...}"
        "(#0={1 2 ...} #0#)" "((1 . #0={2 ...}) #0#)" error)
      (letrec ((s (cons-stream 1 s))
               (t (cons-stream 1 (cons-stream 2 t))))
        (stream-ref s 3)
        (stream-ref t 5)
        (list (write-to-string s)
              (write-to-string t)
              (call-with-output-string (lambda (p) (display s p)))
              (let ((u (cons-stream 1 2))) (set-car! u u) (write-to-string u))
              (let ((u (cons-stream 1 (cons-stream 2 '()))))
                (stream-cdr u)
                (call-with-output-string (lambda (p) (write-shared (list u u) p))))
              (let ((u (cons-stream 2 3)))
                (call-with-output-string
                  (lambda (p) (write-shared (list (cons 1 u) u) p))))
              (call-with-current-continuation
                (lambda (k)
                  (with-exception-handler
                    (lambda (e) (k 'error))
                    (lambda ()
                      (call-with-output-string (lambda (p) (write-simple s p))))))))))
(test "write-simple writes acyclic streams" "{1 2 3}"
      (let ((s (stream 1 2 3)))
        (stream->list s)
        (call-with-output-string (lambda (p) (write-simple s p)))))
(test "a long forced stream writes without deep recursion" '(588891 "{0 1 2" "99999}")
      (let ((s (let loop ((i 0)) (if (= i 100000) '() (cons-stream i (loop (+ i 1)))))))
        (stream->list s)
        (let ((text (write-to-string s)))
          (list (string-length text) (string-head text 6)
                (string-tail text (- (string-length text) 6))))))
(test "multiple values kept as an object write as #[multi-values N]"
      '("(#[multi-values" "#(#[multi-values" " 3)" (1 2))
      (let ((two (write-to-string (list (values 1 2) 3))))
        (list (string-head two 15)
              (string-head (write-to-string (vector (values))) 16)
              (string-tail two (- (string-length two) 3))
              (call-with-values (lambda () (values 1 2)) list))))
(test "multiple values in an error message stay on one line" #f
      (let ((message (call-with-current-continuation
                       (lambda (k)
                         (with-exception-handler
                           (lambda (e) (k (condition/report-string e)))
                           (lambda () (vector-ref (values 1 2) 0)))))))
        (and (string-search-forward (string #\newline) message 0) #t)))
(test "uninterned symbols write as #[uninterned-symbol N name]"
      '("#[uninterned-symbol " " foo])" " |A b|]" #t #t "(#[uninterned-symbol")
      (let* ((u (string->uninterned-symbol "foo"))
             (text (write-to-string (list u)))
             (shared (call-with-output-string (lambda (p) (write-shared (list u u) p)))))
        (list (string-head (write-to-string u) 20)
              (string-tail text (- (string-length text) 6))
              (let ((d (call-with-output-string
                         (lambda (p) (display (string->uninterned-symbol "A b") p)))))
                (string-tail d (- (string-length d) 7)))
              ;; One symbol keeps one number.
              (string=? (string-head shared (quotient (string-length shared) 2))
                        (string-append "(" (write-to-string u)))
              (string-prefix? "#[uninterned-symbol " (write-to-string (generate-uninterned-symbol)))
              (string-head (call-with-output-string
                             (lambda (p) (display (list (string->uninterned-symbol "x")) p)))
                           20))))
(test "symbols that write bars around their names, as MIT"
      '("|a#|" "|a#b|" "|#a|" "|a[b|" "|a]b|" "|a{b|" "|a}b|" "|x\x3000;y|" "|a\xa0;b|"
        "|.|" "||" "|1+|" "|-1|" "|+.5|" "|+i|" "|-inf.0|" "|+1/2|" "|-1e5|" "|+1@2|"
        "|+1+2i|" "|-1i|" "|.5|" "|.5a|" "|A|" "|a b|")
      (map (lambda (name) (write-to-string (string->symbol name)))
           '("a#" "a#b" "#a" "a[b" "a]b" "a{b" "a}b" "x\x3000;y" "a\xa0;b"
             "." "" "1+" "-1" "+.5" "+i" "-inf.0" "+1/2" "-1e5" "+1@2"
             "+1+2i" "-1i" ".5" ".5a" "A" "a b")))
(test "symbols that write bare, as MIT"
      '("-1+" ".a" ".." "..." "+1a" "+5x" "+.a" "-.a" "+e" "+." "-1@x" "+1e" "+i5"
        "abc." "@a" "a.b" "+" "-" "λ" "-inf.0x")
      (map (lambda (name) (write-to-string (string->symbol name)))
           '("-1+" ".a" ".." "..." "+1a" "+5x" "+.a" "-.a" "+e" "+." "-1@x" "+1e" "+i5"
             "abc." "@a" "a.b" "+" "-" "λ" "-inf.0x")))
(test "string, symbol and symbol-append take an uninterned symbol's name"
      '("foo{1 ...}" ax1sc |aQ| "(#[uninterned-symbol" "#tA b")
      (list (string (string->uninterned-symbol "foo") (stream 1 2))
            (symbol 'a (string->uninterned-symbol "x") 1 "s" #\c)
            (symbol-append 'a (string->uninterned-symbol "Q"))
            (string-head (string (list (string->uninterned-symbol "x"))) 20)
            (string #t (string->symbol "A b"))))
(test "symbols written bare read back as themselves" #t
      (let ((names '("-1+" ".a" ".." "+1a" "+5x" "+.a" "+e" "+." "-1@x" "+1e" "+i5"
                     "a.b" "+1/0x" "-1e+" "+1.5.5" "+i+")))
        (let loop ((ns names))
          (or (null? ns)
              (let ((sym (read (open-input-string (write-to-string (string->symbol (car ns)))))))
                (and (symbol? sym) (string=? (symbol->string sym) (car ns))
                     (loop (cdr ns))))))))
;;; Control and syntax: MIT behaviour
(test "a handler returning from raise passes the original object outward"
      '((outer inner) (outer "inner 1") (h2 h1 x))
      (list (guard (e (#t (list 'outer e)))
              (with-exception-handler (lambda (e) 'ignored)
                (lambda () (raise 'inner))))
            (guard (e (#t (list 'outer (condition/report-string e))))
              (with-exception-handler (lambda (e) 'ignored)
                (lambda () (error "inner" 1))))
            (let ((log '()))
              (guard (e (#t (reverse (cons e log))))
                (with-exception-handler (lambda (e) (set! log (cons 'h1 log)))
                  (lambda ()
                    (with-exception-handler (lambda (e) (set! log (cons 'h2 log)))
                      (lambda () (raise 'x)))))))))
(define (nested-guards n) (if (> n 0) (guard (e (#t e)) (nested-guards (- n 1))) 'done))
(test "guard returns normally without escaping, keeping values and winds"
      '(done (1 2) (a b guard) 11)
      (list (nested-guards 3000)
            (call-with-values (lambda () (guard (e (#t 0)) (values 1 2))) list)
            (let ((log '()))
              (guard (e (#t (set! log (cons 'guard log))))
                (dynamic-wind (lambda () (set! log (cons 'a log)))
                              (lambda () (raise 'x))
                              (lambda () (set! log (cons 'b log)))))
              (reverse log))
            (with-exception-handler (lambda (e) 10)
              (lambda () (+ 1 (guard (e (#f 0)) (raise-continuable 'c)))))))
(test "guard bypasses a rebound apply except in explicit user calls"
      '(normal caught user)
      (fluid-let ((apply (lambda args 'user)))
        (list (guard (e (#t e)) 'normal)
              (guard (e (#t e)) (raise 'caught))
              (guard (e (#t (apply list (list e)))) (raise 'caught)))))
(test "fluid-let of car, cdr, list, set-car! and dynamic-wind"
      '((2) 1 3 (2) 7 #t)
      (let* ((a (fluid-let ((car cdr)) (car (list 1 2))))
             (b (car (list 1 2)))
             (c (fluid-let ((set-car! 0) (cdr 1) (list 2)) (+ cdr list)))
             (d (cdr (list 1 2)))
             (e (fluid-let ((dynamic-wind 7)) dynamic-wind))
             (f (procedure? dynamic-wind)))
        (list a b c d e f)))
(test "fluid-let swaps again when a continuation reenters it"
      '((6 1) (7 1) (10 20) (1 2))
      (let ((x 1) (y 2) (k #f) (n 0) (log '()))
        (let ((v (fluid-let ((x 5)) (call/cc (lambda (c) (set! k c))) (set! x (+ x 1)) x)))
          (set! log (cons (list v x) log))
          (set! n (+ n 1))
          (if (< n 2)
              (k #f)
              (append (reverse log)
                      (list (fluid-let ((x 10) (y 20)) (list x y)) (list x y)))))))
(declare (usual-integrations))
(test "declare is accepted and ignored" '(6 5)
      (list (let () (define (f x) (declare (integrate x)) (define y 2) (* x y)) (f 3))
            (let () (declare (integrate-operator g)) 5)))
(test "only settable parameters accept a value"
      '(arity arity 50 1 arity)
      (map (lambda (thunk) (guard (e ((error-object? e) 'arity)) (thunk)))
           (list (lambda () (let ((p (make-parameter 1))) (p 5) (p)))
                 (lambda () (let ((p (make-unsettable-parameter 1))) (p 5) (p)))
                 (lambda () (let ((p (make-settable-parameter 1 (lambda (x) (* x 10))))) (p 5) (p)))
                 (lambda () (let ((p (make-settable-parameter 1))) (parameterize ((p 2)) (p 3)) (p)))
                 (lambda () (let ((p (make-settable-parameter 1))) (p 1 2))))))
(test "parameter? and parameterize*"
      '((#t #f #t #t #f) (50 10) wrong-type)
      (list (list (parameter? (make-parameter 1)) (parameter? car)
                  (parameter? current-output-port) (parameter? (make-settable-parameter 1))
                  (parameter? 5))
            (let ((p (make-parameter 1 (lambda (x) (* x 10)))))
              (list (parameterize* (list (cons p 5)) (lambda () (p))) (p)))
            (guard (e ((error-object? e) 'wrong-type)) (parameterize ((5 1)) 2))))
(test "1D tables" '(((a . 4) (b . 2) (c . 3)) 4 none (found 4) nf gone ((b . 2) (c . 3)) ((b 2) (c 3)) #t #f)
      (let ((t (make-1d-table)) (seen '()))
        (1d-table/put! t 'a 1) (1d-table/put! t 'b 2) (1d-table/put! t 'c 3) (1d-table/put! t 'a 4)
        (let* ((al (1d-table/alist t))
               (a (1d-table/get t 'a #f))
               (z (1d-table/get t 'z 'none))
               (l1 (1d-table/lookup t 'a (lambda (v) (list 'found v)) (lambda () 'nf)))
               (l2 (1d-table/lookup t 'q (lambda (v) (list 'found v)) (lambda () 'nf))))
          (1d-table/remove! t 'a)
          (let* ((g (1d-table/get t 'a 'gone)) (al2 (1d-table/alist t)))
            (1d-table/for-each (lambda (k v) (set! seen (cons (list k v) seen))) t)
            (list al a z l1 l2 g al2 (reverse seen) (1d-table? t) (1d-table? '()))))))
(test "2D association tables and association-procedure"
      '(5 #f ((q . 9) (z . 6) (y . 5)) ((w . 7) (x . 5)) #f ((q . 9) (z . 6)) () (2 b) #f)
      (begin
        (2d-put! 'x 'y 5) (2d-put! 'x 'z 6) (2d-put! 'w 'y 7) (2d-put! 'x 'q 9)
        (let* ((a (2d-get 'x 'y)) (b (2d-get 'x 'nope))
               (c (2d-get-alist-x 'x)) (d (2d-get-alist-y 'y)))
          (2d-remove! 'x 'y)
          (list a b c d (2d-get 'x 'y) (2d-get-alist-x 'x) (2d-get-alist-x 'none)
                ((association-procedure eqv? car) 2 '((1 a) (2 b)))
                ((association-procedure eqv? car) 9 '((1 a)))))))
(test "promise-forced?, promise-value and make-unforced-promise"
      '(#f 3 #t 3 #t "Promise not yet forced:" 3 1)
      (let* ((p (delay (+ 1 2)))
             (before (promise-forced? p))
             (v (force p))
             (n 0)
             (u (make-unforced-promise (lambda () (set! n (+ n 1)) (delay 3)))))
        (list before v (promise-forced? p) (promise-value p) (promise-forced? (make-promise 5))
              (guard (e ((error-object? e) (error-object-message e))) (promise-value (delay 1)))
              (force u) (begin (force u) n))))
(test "within-continuation runs the thunk in the continuation's dynamic state"
      '(11 (1 2) (in out2 thunk out) #t #f)
      (list (+ 1 (call/cc (lambda (k) (within-continuation k (lambda () 10)))))
            (call-with-values (lambda () (call/cc (lambda (k) (within-continuation k (lambda () (values 1 2)))))) list)
            (let ((log '()))
              (dynamic-wind
               (lambda () (set! log (cons 'in log)))
               (lambda ()
                 (call/cc (lambda (k)
                            (dynamic-wind (lambda () #f)
                                          (lambda () (within-continuation k (lambda () (set! log (cons 'thunk log)) 1)))
                                          (lambda () (set! log (cons 'out2 log)))))))
               (lambda () (set! log (cons 'out log))))
              (reverse log))
            (call/cc continuation?)
            (continuation? car)))
(test "int: aliases" '(3. 1 #t #f) (list (int:->flonum 3) (int:modulo -7 2) (int:integer? 3) (int:integer? 3.)))
(test "define-record-type names its accessors and modifiers"
      '(#t #t)
      (let ()
        (define-record-type tp (make-tp a) tp? (a tp-a set-tp-a!))
        (list (number? (string-search-forward " tp-a]" (write-to-string tp-a) 0))
              (number? (string-search-forward " set-tp-a!]" (write-to-string set-tp-a!) 0)))))
(test "define-structure's value is the name MIT's expansion defines last"
      '(ship? set-s1-x! cp-s4 rtd:s8)
      (map (lambda (form) (eval form system-global-environment))
           '((define-structure ship x y)
             (define-structure (s1 (predicate nil)) x)
             (define-structure (s4 (conc-name nil) (copier cp-s4)) x)
             (define-structure (s8 (constructor nil) (predicate nil) (copier nil))))))
(test "an internal procedure keeps its name when its body is expanded"
      #t
      (let ()
        (define (inner-named . v) (if (pair? v) (let ((t 1)) t) 2))
        (number? (string-search-forward " inner-named]" (write-to-string inner-named) 0))))

;;; MIT 12 hash-table API
(define (ht-sorted table)
  (sort (hash-table->alist table) (lambda (a b) (< (car a) (car b)))))
(define (ht-report thunk)
  (call/cc (lambda (k) (with-exception-handler
                        (lambda (e) (k (condition/report-string e))) thunk))))
(test "hash-table-fold takes SRFI 69 and SRFI 125 argument orders" '(10 10)
      (let ((t (alist->hash-table '((1 . 2) (3 . 4)))))
        (list (hash-table-fold t (lambda (k v acc) (+ k v acc)) 0)
              (hash-table-fold (lambda (k v acc) (+ k v acc)) 0 t))))
(test "make-hash-table takes an equivalence and optional hash"
      '(1 2 3 4 5 #t)
      (let ((s (make-hash-table string=?)) (e (make-hash-table equal? equal-hash))
            (q (make-hash-table eq?)) (v (make-hash-table eqv?)) (i (make-hash-table int:=)))
        (hash-table-set! s (string #\a) 1)
        (hash-table-set! e (list 1) 2)
        (hash-table-set! q 'x 3)
        (hash-table-set! v 1.5 4)
        (hash-table-set! i 7 5)
        (list (hash-table-ref s "a") (hash-table-ref e '(1)) (hash-table-ref q 'x)
              (hash-table-ref v 1.5) (hash-table-ref i 7)
              (hash-table? (make-hash-table 10)))))
(test "make-hash-table rejects other equivalences"
      '("The object foo, passed as an argument to make-hash-table, is not in the correct range."
        "The object (#f), passed as an argument to make-hash-table, is not the correct type.")
      (list (ht-report (lambda () (make-hash-table 'foo)))
            (ht-report (lambda () (make-hash-table string=? #f)))))
(test "string tables report their equivalence"
      (list string=? string-ci=? eqv? eq?)
      (map hash-table-equivalence-function
           (list (make-string-hash-table) (make-string-ci-hash-table)
                 (make-key-weak-eqv-hash-table) (make-symbol-hash-table))))
(test "string-ci table keeps the original key and folds lookups"
      '(2 ("Ab") 1 1 0 #t)
      (let ((t (make-string-ci-hash-table)) (u (make-hash-table string-ci=? string-ci-hash)))
        (hash-table-set! t "Ab" 1)
        (hash-table-set! t "AB" 2)
        (hash-table-set! u "Straße" 1)
        (list (hash-table-ref/default t "aB" #f) (hash-table-keys t)
              (hash-table-ref/default u "STRASSE" #f)
              (hash-table-delete! t "ab") (hash-table-size t)
              (= ((hash-table-hash-function t) "Ab") ((hash-table-hash-function t) "aB")))))
(test "string tables reject non-string keys"
      '("The object a, passed as an argument to string->nfc, is not the correct type."
        "The object 1, passed as an argument to string-length, is not the correct type."
        "The object x, passed as an argument to string->nfc, is not the correct type."
        "The object x, passed as an argument to string-length, is not the correct type."
        0)
      (let ((t (make-string-hash-table)))
        (hash-table-set! t "a" 1 "b" 2)
        (list (ht-report (lambda () (hash-table-set! (make-string-hash-table) 'a 1)))
              (ht-report (lambda () (hash-table-ref/default (make-string-ci-hash-table) 1 #f)))
              ;; MIT removes the keys before the bad one, then fails.
              (ht-report (lambda () (hash-table-delete! t "a" "b" 'x)))
              (ht-report (lambda () (hash-table-contains? (make-string-ci-hash-table) 'x)))
              (hash-table-size t))))
(test "alist->hash-table takes string=? and string-ci=? with a hash"
      '(1 2)
      (list (hash-table-ref/default (alist->hash-table '(("a" . 1)) string=? string-hash) "a" #f)
            (hash-table-ref/default (alist->hash-table '(("A" . 2)) string-ci=?) "a" #f)))
(test "variadic hash-table-set! and hash-table-delete!"
      '(((1 . 2) (3 . 4) (5 . 6)) 2 1 0 ((3 . 4))
        "The object (7), passed as an argument to hash-table-set!, is not in the correct range.")
      (let ((t (make-equal-hash-table)))
        (hash-table-set! t 1 2 3 4 5 6)
        (let ((before (ht-sorted t)))
          (list before (hash-table-delete! t 1 5 9) (hash-table-delete! t 3 3)
                (begin (hash-table-set! t 3 4) (hash-table-delete! t))
                (ht-sorted t)
                (ht-report (lambda () (hash-table-set! t 7)))))))
(test "hash-table-copy takes a mutable? flag"
      '(((1 . 2) (5 . 6)) ((1 . 2)) "Immutable hash tables not supported.")
      (let* ((t (alist->hash-table '((1 . 2)))) (c (hash-table-copy t #t)))
        (hash-table-set! c 5 6)
        (list (ht-sorted c) (ht-sorted t) (ht-report (lambda () (hash-table-copy t #f))))))
(test "a missing key is hash-table-ref's bad-range error"
      '("The object 1, passed as an argument to hash-table-ref, is not in the correct range."
        "The object 1, passed as an argument to hash-table-ref, is not in the correct range.")
      (list (ht-report (lambda () (hash-table-ref (make-equal-hash-table) 1)))
            (ht-report (lambda () (hash-table-update! (make-equal-hash-table) 1 list)))))
(test "SRFI 125 constructors and queries"
      '(((1 . 2) (3 . 4)) ((0 . 0) (1 . 1) (2 . 4)) 1 ((1) (2)) #t 0 #t (1 2 0))
      (let ((t (hash-table equal? 1 2 3 4)))
        (list (ht-sorted t)
              (ht-sorted (hash-table-unfold (lambda (i) (> i 2)) (lambda (i) (values i (* i i)))
                                            (lambda (i) (+ i 1)) 0 eqv?))
              (hash-table-count (lambda (k v) (> k 2)) t)
              (call-with-values (lambda () (hash-table-entries (hash-table eqv? 1 2))) list)
              (hash-table-mutable? t)
              (hash-table-size (hash-table-empty-copy t))
              (eq? eqv? (hash-table-equivalence-function
                         (hash-table-empty-copy (make-strong-eqv-hash-table))))
              (let ((p (hash-table eqv? 1 2)))
                (call-with-values (lambda () (hash-table-pop! p))
                  (lambda (k v) (list k v (hash-table-size p))))))))
(test "empty table enumeration after deletion, clear and reuse"
      '(() () () (() ()) () (7 99))
      (let ((h (make-strong-eqv-hash-table 1024)))
        (hash-table-set! h 3 4)
        (hash-table-delete! h 3)
        (hash-table-clear! h)
        (let* ((keys (hash-table-keys h))
               (vals (hash-table-values h))
               (alist (hash-table->alist h))
               (entries (call-with-values (lambda () (hash-table-entries h)) list))
               (mapped (hash-table-map->list cons h)))
          (hash-table-set! h 7 99)
          (list keys vals alist entries mapped
                (call-with-values (lambda () (hash-table-pop! h)) list)))))
(test "hash-table-pop! on an empty table"
      '(#t #t)
      (let ((message (ht-report (lambda () (hash-table-pop! (make-equal-hash-table))))))
        (list (string-prefix? "The object #[hash-table " message)
              (string-suffix? ", passed as an argument to hash-table-pop!, is not in the correct range."
                              message))))
(test "hash iteration agrees with alist order and paired entries" #t
      (let* ((t (hash-table eqv? 1 'a 2 'b 3 'c))
             (entries (hash-table->alist t))
             (seen '()))
        (hash-table-walk t (lambda (k v) (set! seen (cons (cons k v) seen))))
        (and (equal? entries (reverse seen))
             (equal? entries (hash-table-map cons t))
             (equal? entries (hash-table-map->list cons t))
             (equal? entries (call-with-values (lambda () (hash-table-entries t))
                               (lambda (keys vals) (map cons keys vals))))
             (equal? (car entries) (hash-table-find cons t (lambda () #f)))
             (equal? (car entries)
                     (call-with-values (lambda () (hash-table-pop! t)) cons)))))
(test "hash-table-fold keeps original keys and values across clear, growth and GC"
      '((0 . 10) (1 . 11) (2 . 12))
      (let ((t (make-strong-eq-hash-table)))
        (do ((i 0 (+ i 1))) ((= i 3))
          (hash-table-set! t (vector i) (list (+ i 10))))
        (sort (hash-table-fold t
                (lambda (k v acc)
                  (if (null? acc)
                      (begin
                        (hash-table-clear! t)
                        (do ((i 0 (+ i 1))) ((= i 100))
                          (hash-table-set! t i i))
                        (gc-flip)))
                  (cons (cons (vector-ref k 0) (car v)) acc))
                '())
              (lambda (a b) (< (car a) (car b))))))
(test "pop skips deleted buckets and handles inserts and GC during a drain" #t
      (let ((t (make-strong-eq-hash-table)))
        (do ((i 0 (+ i 1))) ((= i 100))
          (hash-table-set! t (vector i) (list i)))
        (hash-table-delete! t (car (hash-table-keys t)))
        (let loop ((left 99))
          (if (= left 0)
              (hash-table-empty? t)
              (call-with-values (lambda () (hash-table-pop! t))
                (lambda (k v)
                  (and (= (vector-ref k 0) (car v))
                       (not (hash-table-contains? t k))
                       (= (hash-table-size t) (- left 1))
                       (or (not (= left 50))
                           (begin
                             (hash-table-set! t k v)
                             (gc-flip)
                             (= 1 (hash-table-delete! t k))))
                       (loop (- left 1)))))))))
(test "pop keeps the original key and supports sparse table reuse"
      #t
      (let* ((t (make-string-ci-hash-table 4096))
             (key (string #\A)))
        (hash-table-set! t key #f "a" 'updated)
        (let ((entry (call-with-values (lambda () (hash-table-pop! t)) cons)))
          (hash-table-set! t "b" #f)
          (and (eq? (car entry) key)
               (eq? (cdr entry) 'updated)
               (equal? (call-with-values (lambda () (hash-table-pop! t)) cons)
                       '("b" . #f))
               (hash-table-empty? t)))))
(test "hash-table-map continuation retains its snapshot and previous result"
      '((first next next) (again next next))
      (let ((t (hash-table eqv? 1 'next 2 'next 3 'next))
            (resume #f) (previous #f))
        (let ((result (hash-table-map
                       (lambda (k v)
                         (if resume v
                             (call/cc (lambda (k) (set! resume k) 'first))))
                       t)))
          (if previous
              (list previous result)
              (begin
                (set! previous result)
                (hash-table-clear! t)
                (gc-flip)
                (resume 'again))))))
(test "hash-table-every and hash-table=?" '(#t #f 22 #t #t #f #f)
      (let ((a (alist->hash-table '((1 . 10) (2 . 20)))))
        (list (hash-table-every (lambda (k v) (> v k)) a)
              (hash-table-every (lambda (k v) (> v 15)) a)
              (hash-table-every (lambda (k v) (if (= k 2) 22 #t)) (alist->hash-table '((2 . 0))))
              (hash-table-every (lambda (k v) #f) (make-equal-hash-table))
              (hash-table=? equal? a (alist->hash-table '((2 . 20) (1 . 10))))
              (hash-table=? equal? a (alist->hash-table '((1 . 10) (2 . 21))))
              (hash-table=? equal? a (alist->hash-table '((1 . 10)))))))
(test "hash-table set operations and map!"
      '(((1 . a) (2 . b) (3 . y)) ((2 . b)) ((1 . a)) ((1 . a) (3 . y)) ((1 . 11) (2 . 22)))
      (let ((mk (lambda () (alist->hash-table '((1 . a) (2 . b)))))
            (other (alist->hash-table '((2 . x) (3 . y))))
            (m (alist->hash-table '((1 . 10) (2 . 20)))))
        (hash-table-map! (lambda (k v) (+ k v)) m)
        (list (ht-sorted (hash-table-union! (mk) other))
              (ht-sorted (hash-table-intersection! (mk) other))
              (ht-sorted (hash-table-difference! (mk) other))
              (ht-sorted (hash-table-xor! (mk) other))
              (ht-sorted m))))
(test "MIT hash-table/intern!, /lookup and /modify!"
      '(a a (found 2) missing 102 100 ((1 . 102) (5 . 100)))
      (let* ((t (make-equal-hash-table))
             (first (hash-table/intern! t 'k (lambda () 'a)))
             (second (hash-table/intern! t 'k (lambda () 'b)))
             (u (alist->hash-table '((1 . 2)))))
        (let* ((found (hash-table/lookup u 1 (lambda (v) (list 'found v)) (lambda () 'missing)))
               (missing (hash-table/lookup u 9 (lambda (v) (list 'found v)) (lambda () 'missing)))
               (m1 (hash-table/modify! u 1 0 (lambda (v) (+ v 100))))
               (m2 (hash-table/modify! u 5 0 (lambda (v) (+ v 100)))))
          (list first second found missing m1 m2 (ht-sorted u)))))
(test "odd hash-table-set! stores the complete pairs first"
      '("The object (5), passed as an argument to hash-table-set!, is not in the correct range."
        ((1 . 2) (3 . 4)))
      (let ((t (make-equal-hash-table)))
        (list (ht-report (lambda () (hash-table-set! t 1 2 3 4 5)))
              (ht-sorted t))))
(test "make-hash-table takes int:= but not ="
      '(#t #t "bad-range")
      (list (hash-table? (make-hash-table int:=))
            (eq? (hash-table-equivalence-function (make-hash-table int:=)) eqv?)
            (let ((r (ht-report (lambda () (make-hash-table =)))))
              (if (string-search-forward "is not in the correct range" r 0)
                  "bad-range"
                  r))))
(test "error:wrong-type-argument takes object, expected and caller"
      '("The object 5, passed as an argument to foo, is not the correct type."
        "The object 5, passed as an argument to foo, is not a list."
        "The object 5, passed as an argument to foo, is not an exact integer."
        "The object 5 is not the correct type."
        "The object 5 is not an integer."
        "The object 5 is not in the correct range."
        "The object 5 is not in the correct range.")
      (list (ht-report (lambda () (error:wrong-type-argument 5 'integer 'foo)))
            (ht-report (lambda () (error:wrong-type-argument 5 "list" 'foo)))
            (ht-report (lambda () (error:wrong-type-argument 5 "exact integer" 'foo)))
            (ht-report (lambda () (error:wrong-type-argument 5 'integer #f)))
            (ht-report (lambda () (error:wrong-type-argument 5 "integer" "foo")))
            (ht-report (lambda () (error:bad-range-argument 5 #f)))
            (ht-report (lambda () (error:bad-range-argument 5 "foo")))))
(define (nested-lists n)
  (let loop ((i 0) (acc '())) (if (= i n) acc (loop (+ i 1) (list acc)))))
(test "read takes back the nesting write produces" '(#t #t #t)
      (map (lambda (n)
             (let* ((d (nested-lists n))
                    (s (call-with-output-string (lambda (p) (write d p)))))
               (equal? d (read (open-input-string s)))))
           '(1100 5000 9999)))
(test "read still bounds nesting" "reader nesting too deep"
      (guard (e (#t (condition/report-string e)))
        (read (open-input-string (make-string 20000 #\()))))
(test "huge make-string, make-bytevector and shifts fail fast"
      '("make-string: length too large" "make-bytevector: length too large"
        "arithmetic-shift: count too large" "arithmetic-shift: count too large")
      (map (lambda (thunk) (guard (e (#t (condition/report-string e))) (thunk)))
           (list (lambda () (make-string (expt 2 40)))
                 (lambda () (make-bytevector (expt 2 40)))
                 (lambda () (arithmetic-shift 1 (expt 2 40)))
                 (lambda () (shift-left -1 (expt 2 40))))))
(test "large but sane sizes still allocate" '(100000000 1000000 0 -1 1000001)
      (list (string-length (make-string 100000000 #\a))
            (bytevector-length (make-bytevector 1000000 7))
            (arithmetic-shift 0 (expt 2 40))
            (arithmetic-shift -1 (- (expt 2 40)))
            (integer-length (arithmetic-shift 1 1000000))))
(test "console-i/o-port is a procedure returning the console port" '(#t #t #t #f)
      (list (procedure? console-i/o-port)
            (output-port? (console-i/o-port))
            (eq? (console-i/o-port) (current-output-port))
            (parameterize ((current-output-port (open-output-string)))
              (eq? (console-i/o-port) (current-output-port)))))

;;; ============================================================================
;;; MIT error text: improper lists, indices, arity, signallers, reports
;;; ============================================================================

(define (mit-report thunk)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler
        (lambda (e)
          (k (if (error-object? e) (condition/report-string e) (list 'raised e))))
        thunk))))

(test "list traversals name the procedure called and the improper tail"
      '("The object 3, passed as an argument to for-each, is not the correct type."
        "The object 2, passed as an argument to fold, is not the correct type."
        "The object 2, passed as an argument to fold, is not the correct type."
        "The object 5, passed as an argument to any, is not the correct type."
        "The object 2, passed as an argument to map, is not the correct type."
        "The object 2, passed as an argument to filter-map, is not the correct type."
        "The object 3, passed as an argument to any, is not the correct type."
        "The object 5 is not the correct type."
        "The object 5, passed as an argument to foo, is not the correct type.")
      (map mit-report
           (list (lambda () (for-each (lambda (x) x) '(1 2 . 3)))
                 (lambda () (fold + 0 '(1 . 2)))
                 (lambda () (fold-left + 0 '(1 . 2)))
                 (lambda () (any odd? 5))
                 (lambda () (map (lambda (x y) x) '(1 . 2) '(1 2)))
                 (lambda () (filter-map odd? '(1 . 2)))
                 (lambda () (there-exists? '(2 . 3) odd?))
                 (lambda () (null-list? 5))
                 (lambda () (null-list? 5 'foo)))))
(test "searches and builders report the improper tail"
      '("The object c, passed as an argument to memq, is not the correct type."
        "The object (b), passed as an argument to assq, is not the correct type."
        "The object 3, passed as an argument to append, is not the correct type."
        "The object 2, passed as an argument to append-reverse, is not the correct type."
        "The object 2, passed as an argument to filter, is not the correct type."
        "The object 2, passed as an argument to delete, is not the correct type."
        "The object 3, passed as an argument to find-tail, is not the correct type."
        "The object 2, passed as an argument to length+, is not the correct type."
        "apply: Improper argument list (1 2 . 3)"
        "apply: Improper argument list 5")
      (map mit-report
           (list (lambda () (memq 'c '(a b . c)))
                 (lambda () (assq 'b '((a 1) b)))
                 (lambda () (append '(1 2 . 3) '(4)))
                 (lambda () (reverse '(1 . 2)))
                 (lambda () (remove odd? '(1 . 2)))
                 (lambda () (delete 1 '(1 . 2)))
                 (lambda () (find odd? '(2 . 3)))
                 (lambda () (length+ '(1 . 2)))
                 (lambda () (apply + 1 2 3))
                 (lambda () (apply + 5)))))
(test "a list that runs out fails in car or cdr, as MIT's take and drop do"
      '("The object (), passed as the first argument to car, is not the correct type."
        "The object (), passed as the first argument to cdr, is not the correct type."
        "The object x, passed as the first argument to car, is not the correct type."
        "The object -1, passed as an argument to take, is not the correct type."
        "The object (), passed as an argument to last-pair, is not the correct type.")
      (map mit-report
           (list (lambda () (take '(1 2) 5))
                 (lambda () (drop '(1 2) 5))
                 (lambda () (list-head '(1 2 . x) 5))
                 (lambda () (sublist '(1 2 3) 2 1))
                 (lambda () (last '())))))
(test "negative string and list indices are the wrong type; vector ones are out of range"
      '("The object -1, passed as an argument to string-ref, is not the correct type."
        "The object -1, passed as an argument to substring, is not the correct type."
        "The object -1, passed as an argument to make-string, is not the correct type."
        "The object -1, passed as an argument to make-list, is not the correct type."
        "The object -1, passed as the second argument to vector-ref, is not in the correct range."
        "The object -1, passed as the second argument to subvector->list, is not in the correct range.")
      (map mit-report
           (list (lambda () (string-ref "abc" -1))
                 (lambda () (string-head "abc" -1))
                 (lambda () (make-string -1))
                 (lambda () (make-list -1))
                 (lambda () (vector-ref (vector 1) -1))
                 (lambda () (vector->list (vector 1 2) -1)))))
(test "vector, bytevector and string range errors name the bad argument"
      '("The object 9, passed as an argument to subvector, is not in the correct range."
        "The object 1, passed as an argument to vector-grow, is not in the correct range."
        "The object (2), passed as an argument to vector-append, is not the correct type."
        "The object 3, passed as the third argument to subvector->list, is not in the correct range."
        "The object 256, passed as the third argument to bytevector-u8-set!, is not in the correct range."
        "The object 3, passed as the third argument to bytevector-copy, is not in the correct range."
        "The object 1, passed as an argument to list->string, is not the correct type."
        "The object \"abc\", passed as an argument to string-set!, is not the correct type."
        "The object 10, passed as an argument to string-search-forward, is not in the correct range."
        "The object 11, passed as an argument to digit->char, is not in the correct range.")
      (map mit-report
           (list (lambda () (subvector (vector 1 2 3 4) 1 9))
                 (lambda () (vector-grow (vector 1 2) 1))
                 (lambda () (vector-append (vector 1) '(2)))
                 (lambda () (vector->list (vector 1 2) 1 3))
                 (lambda () (bytevector 256))
                 (lambda () (bytevector-copy (bytevector 1 2) 0 3))
                 (lambda () (list->string '(#\a 1)))
                 (lambda () (string-set! "abc" 0 #\x))
                 (lambda () (string-search-forward "l" "hello" 10))
                 (lambda () (digit->char 11 10)))))
(test "builtins report a wrong argument count in MIT's words, in both engines"
      '("] has been called with 2 arguments; it requires exactly 1 argument."
        "] has been called with 0 arguments; it requires between 1 and 2 arguments."
        "] has been called with 0 arguments; it requires at least 1 argument."
        "] has been called with 1 argument; it requires at least 2 arguments."
        "] has been called with 0 arguments; it requires exactly 2 arguments."
        "] has been called with 0 arguments; it requires exactly 1 argument.")
      (map (lambda (thunk)
             (let ((s (mit-report thunk)))
               (substring s (string-search-forward "] has been called" s 0)
                          (string-length s))))
           (list (lambda () (car 1 2))
                 (lambda () (make-vector))
                 (lambda () (-))
                 (lambda () (char<? #\a))
                 (lambda () (eval))
                 (lambda () (apply car)))))
(test "output procedures with an optional port report a wrong count as MIT does"
      '("] has been called with 3 arguments; it requires between 0 and 1 arguments."
        "] has been called with 3 arguments; it requires between 1 and 2 arguments.")
      (map (lambda (thunk)
             (let ((s (mit-report thunk)))
               (substring s (string-search-forward "] has been called" s 0)
                          (string-length s))))
           (list (lambda () (newline 1 2 3))
                 (lambda () (display 1 2 3)))))
(test "set! of an unbound variable says so, as a reference does"
      '("Unbound variable: %mit-errors-unbound" "Unbound variable: %mit-errors-unbound")
      (list (mit-report (lambda () (set! %mit-errors-unbound 1)))
            (mit-report (lambda () (let ((x 1)) (set! %mit-errors-unbound x))))))
(test "MIT's error signallers"
      '("The object 5 is not in the correct range."
        "The object 5, passed as an argument to foo, is not in the correct range."
        "The object 5, passed as an argument to foo, is not an integer."
        "The object 5 is not a list."
        "The object 5, passed as an argument to foo, is not the correct type."
        "The object 5, passed as an argument to foo, is not the correct type."
        "The object 5 is not the correct type."
        "The object 5 is not in the correct range."
        "The object 5 is not an integer."
        "Division by zero signalled by /.")
      (map mit-report
           (list (lambda () (error:bad-range-argument 5 #f))
                 (lambda () (error:bad-range-argument 5 'foo))
                 (lambda () (error:wrong-type-argument 5 "integer" 'foo))
                 (lambda () (error:wrong-type-argument 5 "list" #f))
                 (lambda () (error:wrong-type-argument 5 'x 'foo))
                 (lambda () (error:not-a list? 5 'foo))
                 (lambda () (error:not-a list? 5))
                 (lambda () (error:datum-out-of-range 5))
                 (lambda () (error:wrong-type-datum 5 "integer"))
                 (lambda () (error:divide-by-zero '/ '(1 0))))))
(test "ignore-errors returns a value, returns an error's condition, raises others on"
      '(42 #t "x 1" (raised oops))
      (list (ignore-errors (lambda () 42))
            (condition? (ignore-errors (lambda () (car 1))))
            (condition/report-string (ignore-errors (lambda () (error "x" 1))))
            (mit-report (lambda () (ignore-errors (lambda () (raise 'oops)))))))
(test "reports write a non-string message after a space and display noise"
      '(" foo \"bar\"" " 42" " (a \"b\") 1" "foo bar 1" "foobar 1" "foo 1 bar 2"
        " msg 1 \"s\"" "msg")
      (list (mit-report (lambda () (error 'foo "bar")))
            (mit-report (lambda () (error 42)))
            (mit-report (lambda () (error '(a "b") 1)))
            (mit-report (lambda () (error "foo" (error-irritant/noise " bar") 1)))
            (mit-report (lambda () (error "foo" (error-irritant/noise "bar") 1)))
            (mit-report (lambda () (error "foo" 1 (error-irritant/noise " bar") 2)))
            (call-with-output-string
             (lambda (port) (format-error-message 'msg '(1 "s") port)))
            (call-with-output-string
             (lambda (port) (format-error-message "msg" '() port)))))
(test "MIT list, char-set and bytevector names"
      '((b c) (2 3) (b) (b 2) #f (b) ((b 2)) ((a b) (c a b)) (3 2 1 4) (1 2 3)
        (#t #f #t) (513 258 67305985 16909060) #u8(1 2 4 3 2 1))
      (list (delq 'a '(a b a c))
            (delv 1 '(1 2 1 3))
            (delq! 'a (list 'a 'b 'a))
            ((association-procedure eq? car) 'b '((a 1) (b 2)))
            ((association-procedure eq? car) 'z '((a 1) (b 2)))
            ((delete-member-procedure list-deletor eq?) 'a '(a b a))
            ((delete-association-procedure list-deletor eq? car)
             'a '((a 1) (b 2) (a 3)))
            (list ((add-member-procedure eq?) 'b '(a b))
                  ((add-member-procedure eq?) 'c '(a b)))
            (reverse* '(1 2 3) '(4))
            (cons-last! 3 (list 1 2))
            (list (char-set-empty? (char-set)) (char-set-empty? (char-set #\a))
                  (char-set-member? (char-set #\a) #\a))
            (list (bytevector-u16le-ref (bytevector 1 2) 0)
                  (bytevector-u16be-ref (bytevector 1 2) 0)
                  (bytevector-u32le-ref (bytevector 1 2 3 4) 0)
                  (bytevector-u32be-ref (bytevector 1 2 3 4) 0))
            (let ((b (make-bytevector 6 0)))
              (bytevector-u16le-set! b 0 513)
              (bytevector-u32be-set! b 2 67305985)
              b)))
(test "burst-string splits on a predicate"
      '("a" "b" "c")
      (burst-string "a b\tc" char-whitespace? #f))
(test "lset-xor orders its result as SRFI-1's reference and MIT do"
      '((c a) (e a) (u o i b c d) (a a))
      (list (lset-xor eq? '(a b) '(b c))
            (lset-xor eq? '(a b) '(b c) '(c e))
            (lset-xor eq? '(a b c d e) '(a e i o u))
            (lset-xor eq? '(a a b) '(b))))

;; Each expected string below is mit-scheme 12's report for the same call.
(define (mit-object-report object where complaint)
  (string-append "The object " object ", passed as " where ", is not "
                 complaint "."))
(test "string and utf8 indices are index fixnums: a bignum is the wrong type"
      (list (mit-object-report "10000000000000000000000"
                               "an argument to string-ref" "the correct type")
            (mit-object-report "10000000000000000000000"
                               "an argument to make-string" "the correct type")
            (mit-object-report "-1" "an argument to utf8->string"
                               "the correct type")
            (mit-object-report "10000000000000000000000"
                               "an argument to utf8->string" "the correct type")
            (mit-object-report "5" "an argument to utf8->string"
                               "in the correct range"))
      (list (mit-report (lambda () (string-ref "abc" 10000000000000000000000)))
            (mit-report (lambda () (make-string 10000000000000000000000)))
            (mit-report (lambda () (utf8->string (bytevector 65) -1)))
            (mit-report
             (lambda () (utf8->string (bytevector 65) 10000000000000000000000)))
            (mit-report (lambda () (utf8->string (bytevector 65) 0 5)))))
(test "bytevector indices are named as the argument they are"
      (list (mit-object-report "-1" "the second argument to bytevector-u8-ref"
                               "in the correct range")
            (mit-object-report "a" "the second argument to bytevector-u8-ref"
                               "the correct type")
            (mit-object-report "1" "the second argument to bytevector-u8-set!"
                               "in the correct range")
            (mit-object-report "3" "the second argument to bytevector-copy!"
                               "in the correct range")
            (mit-object-report "-1" "the second argument to bytevector-copy!"
                               "in the correct range")
            (mit-object-report "1" "the fifth argument to bytevector-copy!"
                               "in the correct range"))
      (list (mit-report (lambda () (bytevector-u8-ref (bytevector 1) -1)))
            (mit-report (lambda () (bytevector-u8-ref (bytevector 1) 'a)))
            (mit-report (lambda () (bytevector-u8-set! (bytevector 1) 1 0)))
            (mit-report
             (lambda () (bytevector-copy! (bytevector 1 2) 3 (bytevector 1 2 3) 0 0)))
            (mit-report
             (lambda () (bytevector-copy! (bytevector 1 2) -1 (bytevector 1 2 3))))
            (mit-report
             (lambda () (bytevector-copy! (bytevector 1 2) 2 (bytevector 1 2 3) 0 1)))))
(test "bytevector port ranges are reported under the port procedure"
      (list (mit-object-report "5" "an argument to write-bytevector"
                               "in the correct range")
            (mit-object-report "-1" "an argument to write-bytevector"
                               "the correct type")
            (mit-object-report "5" "an argument to read-bytevector!"
                               "in the correct range")
            (mit-object-report "-1" "an argument to read-bytevector!"
                               "the correct type")
            (mit-object-report "2" "an argument to read-bytevector!"
                               "in the correct range"))
      (list (mit-report
             (lambda ()
               (write-bytevector (bytevector 1 2) (open-output-bytevector) 0 5)))
            (mit-report
             (lambda ()
               (write-bytevector (bytevector 1 2) (open-output-bytevector) -1)))
            (mit-report
             (lambda ()
               (read-bytevector! (make-bytevector 2)
                                 (open-input-bytevector (bytevector 1 2)) 0 5)))
            (mit-report
             (lambda ()
               (read-bytevector! (make-bytevector 2)
                                 (open-input-bytevector (bytevector 1 2)) -1)))
            (mit-report
             (lambda ()
               (read-bytevector! (make-bytevector 2)
                                 (open-input-bytevector (bytevector 1 2)) 2 1)))))
(test "16- and 32-bit bytevector accessors check the index as MIT does"
      (list (mit-object-report "a" "an argument to bytevector-u16le-ref"
                               "in the correct range")
            (mit-object-report "1.5" "an argument to bytevector-u16le-ref"
                               "in the correct range")
            (mit-object-report "-1" "the second argument to bytevector-u8-ref"
                               "in the correct range")
            (mit-object-report "a" "an argument to bytevector-u16le-ref"
                               "in the correct range")
            (mit-object-report "b" "an argument to bytevector-u16le-set!"
                               "the correct type")
            (mit-object-report "a" "an argument to bytevector-u32be-ref"
                               "in the correct range"))
      (list (mit-report (lambda () (bytevector-u16le-ref (bytevector 1 2) 'a)))
            (mit-report (lambda () (bytevector-u16le-ref (bytevector 1 2) 1.5)))
            (mit-report (lambda () (bytevector-u16le-ref (bytevector 1 2) -1)))
            (mit-report
             (lambda () (bytevector-u16le-set! (bytevector 1 2) 'a 'b)))
            (mit-report (lambda () (bytevector-u16le-set! (bytevector 1 2) 0 'b)))
            (mit-report (lambda () (bytevector-u32be-ref (bytevector 1 2) 'a)))))
(test "string-copy! checks its range before the destination's mutability"
      (list (mit-object-report "\"abc\"" "an argument to string-copy!"
                               "in the correct range")
            (mit-object-report "5" "an argument to string-copy!"
                               "in the correct range")
            "xa")
      (list (mit-report (lambda () (string-copy! "abc" 0 "x")))
            (mit-report (lambda () (string-copy! "abc" 5 "x")))
            (let ((s (make-string 2 #\a))) (string-copy! s 0 "x") s)))
(test "add-member-procedure names the improper tail, and no procedure"
      '("The object 5 is not the correct type."
        "The object 5 is not the correct type."
        (b . 5))
      (list (mit-report (lambda () ((add-member-procedure eq?) 'a 5)))
            (mit-report (lambda () ((add-member-procedure eq?) 'a '(b . 5))))
            ((add-member-procedure eq?) 'b '(b . 5))))
(test "a port argument that is not a port is the wrong type"
      (list (mit-object-report "5" "an argument to write-char" "the correct type")
            (mit-object-report "5" "an argument to write-char" "the correct type")
            (mit-object-report "5" "an argument to display" "the correct type")
            (mit-object-report "5" "an argument to read-char" "the correct type"))
      (list (mit-report (lambda () (write-char #\a 5)))
            (mit-report (lambda () (format-error-message 5 5 5)))
            (mit-report (lambda () (display "a" 5)))
            (mit-report (lambda () (read-char 5)))))
(test "write-string reports its indices as MIT does"
      (list (mit-object-report "2" "an argument to write-string"
                               "in the correct range")
            (mit-object-report "-1" "an argument to write-string"
                               "the correct type")
            (mit-object-report "5" "an argument to write-string"
                               "in the correct range")
            "bc")
      (let ((port (open-output-string)))
        (list (mit-report (lambda () (write-string "abc" port 2 1)))
              (mit-report (lambda () (write-string "abc" port -1)))
              (mit-report (lambda () (write-string "abc" port 0 5)))
              (begin (write-string "abc" port 1 3)
                     (get-output-string port)))))
(test "apply reports every argument it spreads, a dotted list as an irritant"
      (list "apply: Improper argument list" '((1 2 . 3))
            "apply: Improper argument list (1 2 . 3)"
            "The object (1 . #0=(1 2 . #0#)), passed as the second argument to apply, is not in the correct range.")
      (let ((e (call-with-current-continuation
                 (lambda (k)
                   (with-exception-handler k (lambda () (apply + 1 '(2 . 3))))))))
        (list (error-object-message e) (error-object-irritants e)
              (condition/report-string e)
              (mit-report (lambda ()
                            (let ((l (list 1 2)))
                              (set-cdr! (cdr l) l)
                              (apply + 1 l)))))))
(test "vector-copy! and subvector-move-left! report as MIT's subvector-move-left!"
      (list (mit-object-report "0" "the fifth argument to subvector-move-left!"
                               "in the correct range")
            (mit-object-report "2" "the second argument to subvector-move-left!"
                               "in the correct range")
            (mit-object-report "4" "the third argument to subvector-move-left!"
                               "in the correct range")
            (mit-object-report "5" "the fourth argument to subvector-move-left!"
                               "the correct type")
            (mit-object-report "5" "the first argument to vector-length"
                               "the correct type")
            (mit-object-report "a" "the second argument to subvector-move-left!"
                               "the correct type")
            (mit-object-report "c" "the fifth argument to subvector-move-left!"
                               "the correct type")
            (mit-object-report "0" "the fifth argument to subvector-move-right!"
                               "in the correct range"))
      (map mit-report
           (list (lambda () (vector-copy! (make-vector 2) 0 (vector 1 2 3)))
                 (lambda () (vector-copy! (make-vector 5) 0 (vector 1 2 3) 2 1))
                 (lambda () (vector-copy! (make-vector 5) 0 (vector 1 2 3) 5 4))
                 (lambda () (vector-copy! 5 9 (vector 1 2 3) 7))
                 (lambda () (vector-copy! (make-vector 5) 0 5))
                 (lambda () (subvector-move-left! (vector 1 2 3) 'a 9 (make-vector 5) 0))
                 (lambda () (subvector-move-left! (vector 1 2 3) 2 1 (make-vector 5) 'c))
                 (lambda () (subvector-move-right! (vector 1 2 3) 0 3 (make-vector 2) 0)))))
(test "string-fill!, string-pad and port procedures name what MIT names"
      (list (mit-object-report "\"abc\"" "an argument to string-fill"
                               "the correct type")
            (mit-object-report "5" "an argument to string-fill"
                               "the correct type")
            (mit-object-report "5" "an argument to string-fill!"
                               "the correct type")
            (mit-object-report "100000000000000000000000"
                               "an argument to string-padder" "the correct type")
            (mit-object-report "5" "an argument to read-char" "the correct type")
            (mit-object-report "5" "an argument to write-char" "the correct type")
            (mit-object-report "a" "an argument to flush-output-port"
                               "the correct type")
            (mit-object-report "\"s\"" "an argument to close-port"
                               "the correct type")
            (mit-object-report "5" "an argument to close-input-port"
                               "the correct type"))
      (map mit-report
           (list (lambda () (string-fill! "abc" #\x))
                 (lambda () (string-fill! 5 #\a))
                 (lambda () (string-fill! (make-string 3) 5))
                 (lambda () (string-pad-left "abc" 100000000000000000000000))
                 (lambda () (peek-char 5))
                 (lambda () (newline 5))
                 (lambda () (flush-output 'a))
                 (lambda () (close-port "s"))
                 (lambda () (close-input-port 5)))))

;;; ============================================================================
;;; User and system environments
;;; ============================================================================

;; As in MIT, user code runs in user-initial-environment, a child of the
;; standard library's system-global-environment. A user define of a name
;; the library uses shadows it for user code only; the library keeps its own.
;; Each test restores what it shadowed with set!, which now changes only the
;; user's binding.
(section "User and system environments")

(define envsep-saved-filter filter)
(define envsep-saved-any any)
(define envsep-saved-every every)
(define (filter seq pred)
  (cond ((null? seq) '())
        ((pred (car seq)) (cons (car seq) (filter (cdr seq) pred)))
        (else (filter (cdr seq) pred))))
(define (any x) x)
(define (every x) x)
(test "a user define of filter, any and every leaves the stdlib alone"
      '((1 4) ((b . 2)) (b a) (2) 7)
      (list (delete 3 '(1 3 4)) (del-assq 'a '((a . 1) (b . 2)))
            (lset-union eq? '(a) '(b)) (filter '(1 2 3) even?) (any 7)))
(set! filter envsep-saved-filter)
(set! any envsep-saved-any)
(set! every envsep-saved-every)

(define envsep-saved-car car)
(define (car x) 'mine)
(define envsep-car-result
  (list (car '(1 2)) (assq 'b '((a 1) (b 2))) (list-tail '(1 2 3) 1)
        (map cadr '((1 2) (3 4)))))
(set! car envsep-saved-car)
(test "a user define of car leaves assq, list-tail and cadr alone"
      '(mine (b 2) (2 3) (2 4)) envsep-car-result)

(define (not x) 'user-not)
(define (list . x) 'user-list)
(define envsep-list-result
  (vector (vector-map + #(1 2) #(10 20))
          (let ((p (make-parameter 1))) (parameterize ((p 2)) (p)))
          (call-with-output-string (lambda (port) (write 'ok port)))))
(define (list . x) x)
(define (not x) (if x #f #t))
(test "a user define of list and not leaves parameterize and ports alone"
      '#(#(11 22) 2 "ok") envsep-list-result)

(define *current-exception-handler* (lambda (e) 'hijacked))
(define *wind-stack* 'hijacked)
(test "a user define of the exception state leaves errors and dynamic-wind alone"
      '("boom: 1" (in out))
      (list (guard (e (#t (condition/report-string e))) (error "boom:" 1))
            (let ((trace '()))
              (dynamic-wind (lambda () (set! trace (cons 'in trace)))
                            (lambda () 'body)
                            (lambda () (set! trace (cons 'out trace))))
              (reverse trace))))

(test "user-initial-environment is the interaction environment, below the system one"
      '(#t #f #f)
      (list (eq? user-initial-environment (interaction-environment))
            (eq? user-initial-environment system-global-environment)
            (eq? system-global-environment (interaction-environment))))

(define envsep-user-only 5)
(test "a user definition is not visible in system-global-environment"
      "Unbound variable: envsep-user-only"
      (guard (e (#t (condition/report-string e)))
        (eval 'envsep-user-only system-global-environment)))

(eval '(define envsep-sys-y 42) system-global-environment)
(define envsep-before envsep-sys-y)
(define envsep-sys-y 'mine)
(test "a system definition is visible to user code until the user shadows it"
      '(42 mine 42)
      (list envsep-before envsep-sys-y
            (eval 'envsep-sys-y system-global-environment)))

(define envsep-saved-ca char-ascii?)
(set! char-ascii? (lambda (c) 'assigned))
(define envsep-assigned
  (list (char-ascii? #\a) (eval '(char-ascii? #\a) system-global-environment)))
(set! char-ascii? envsep-saved-ca)
(test "set! of a stdlib name the user has not defined reaches the stdlib"
      '(assigned assigned #t)
      (append envsep-assigned (list (char-ascii? #\a))))

(define envsep-saved-li list-index)
(define (list-index . args) 'user-list-index)
(set! list-index (lambda args 'user-set))
(test "set! after a user define changes only the user's binding"
      '(user-set 1)
      (list (list-index 1)
            (eval '(list-index even? '(1 2)) system-global-environment)))
(set! list-index envsep-saved-li)

(define else #f)
(define => #f)
(test "else and => stay keywords after a top-level define of them"
      '(b b caught 6 b)
      (list (case 3 ((1) 'a) (else 'b))
            (cond (#f 'a) (else 'b))
            (guard (e (else 'caught)) (raise 'x))
            (case 2 ((2) => (lambda (x) (* x 3))) (else 0))
            (eval '(cond (#f 'a) (else 'b)) (interaction-environment))))
(test "a local binding of else still shadows the keyword"
      (if #f #f)
      (let ((else #f)) (cond (#f 'a) (else 'b))))

(define-syntax envsep-pm (er-macro-transformer (lambda (f r c) (envsep-helper (cadr f)))))
(define (envsep-helper x) (list 'quote (list 'helped x)))
(test "an er transformer calls a helper defined in the user environment"
      '(helped 1) (envsep-pm 1))

(define envsep-g 'global)
(define-syntax envsep-ref (er-macro-transformer (lambda (f r c) (r 'envsep-g))))
(define-syntax envsep-sc (sc-macro-transformer (lambda (f e) 'envsep-g)))
(test "er and sc macros rename a user global past a local shadow"
      '(global global)
      (let ((envsep-g 'local)) (list (envsep-ref) (envsep-sc))))

;; Unlike MIT, whose syntaxer looks a system macro's free names up where the
;; macro is used, a stdlib macro's expansion keeps naming the stdlib's
;; bindings however the user shadows them.
(define envsep-saved-mlp %make-lazy-promise)
(define (%make-lazy-promise . args) 'mine)
(test "a stdlib macro's expansion keeps the stdlib's bindings"
      3 (force (delay 3)))
(set! %make-lazy-promise envsep-saved-mlp)

;; The same source compiled in each top-level environment finds that
;; environment's bindings, through the VM's lookup caches as well.
(define envsep-src '(define (envsep-probe) (list envsep-v (length '(1 2)))))
(eval '(define envsep-v 'sys) system-global-environment)
(define envsep-v 'user)
(eval envsep-src system-global-environment)
(eval envsep-src user-initial-environment)
(define envsep-r7rs (scheme-report-environment 5))
(eval '(define envsep-v 'r7rs) envsep-r7rs)
(eval envsep-src envsep-r7rs)
(test "the same source runs against each top-level environment's bindings"
      '((sys 2) (user 2) (r7rs 2) (sys 2) (user 2) (r7rs 2))
      (let loop ((i 0) (acc '()))
        (if (= i 2)
            (reverse acc)
            (loop (+ i 1)
                  (append (reverse
                           (list (eval '(envsep-probe) system-global-environment)
                                 (envsep-probe)
                                 (eval '(envsep-probe) envsep-r7rs)))
                          acc)))))

;; A user macro's free names are the user environment's variables. One that
;; reaches a stdlib binding when the macro is defined follows a later
;; top-level user define of the name - in expansions written before it too -
;; as in MIT, while a local at the use site still cannot capture it.
(define-syntax envsep-xc (syntax-rules () ((_ x) (xcons x 'tail))))
(define (envsep-use-xc) (envsep-xc 1))
(define envsep-xc-before
  (list (envsep-xc 1) (envsep-use-xc) (let ((xcons list)) (envsep-xc 1))))
(define envsep-saved-xcons xcons)
(define (xcons a b) 'user-xcons)
(test "a user macro's free name follows a later top-level user define"
      '((tail . 1) (tail . 1) (tail . 1) user-xcons user-xcons user-xcons)
      (append envsep-xc-before
              (list (envsep-xc 1) (envsep-use-xc)
                    (let ((xcons list)) (envsep-xc 1)))))
(set! xcons envsep-saved-xcons)

(define (envsep-inner-macro)
  (define-syntax m (syntax-rules () ((_ x) (fifth x))))
  (m '(1 2 3 4 5)))
(define envsep-inner-before (envsep-inner-macro))
(define envsep-saved-fifth fifth)
(define (fifth x) 'user-fifth)
(test "an internal macro's free name follows a later top-level user define"
      '(5 user-fifth) (list envsep-inner-before (envsep-inner-macro)))
(set! fifth envsep-saved-fifth)

(eval '(define-syntax envsep-sysm
         (syntax-rules (envsep-lit) ((_ envsep-lit) 'matched) ((_ x) 'nope)))
      system-global-environment)
(define envsep-lit 1)
(test "a system macro's unbound literal matches a top-level user binding of it"
      '(matched nope)
      (list (eval '(envsep-sysm envsep-lit) user-initial-environment)
            (eval '(let ((envsep-lit 2)) (envsep-sysm envsep-lit))
                  user-initial-environment)))

(define (<> . x) 'diamond)
(define (<...> . x) 'dots)
(test "cut and cute keep their slots after a top-level define of <> and <...>"
      '((1 . 2) (1 . 2) (1 2 3))
      (guard (e (#t 'error))
        (list ((cut cons <> 2) 1) ((cute cons 1 <>) 2)
              ((cut list 1 <...>) 2 3))))

(define export 5)
(test "define-library still parses after a top-level define of export"
      'h-ok
      (guard (e (#t 'error))
        (eval '(define-library (envsep lib)
                 (export envsep-lib-h)
                 (import (scheme base))
                 (begin (define (envsep-lib-h) 'h-ok)))
              (interaction-environment))
        (eval '(import (envsep lib)) (interaction-environment))
        (eval '(envsep-lib-h) (interaction-environment))))

(define envsep-saved-cu char-upcase)
(define (char-upcase c) 'mine)
(import (rename (scheme char) (char-upcase envsep-cu)))
(test "a renamed import from a built-in library is the library's binding"
      '(#\A mine) (list (envsep-cu #\a) (char-upcase #\a)))
(set! char-upcase envsep-saved-cu)

;;; ============================================================================
;;; Integrated primitives
;;; ============================================================================

;; As MIT compiles its runtime with its primitives integrated, the standard
;; library refers to the primitives it neither defines nor assigns as they
;; were when it loaded: neither a user define nor a user set! of car, cdr,
;; null?, not ... reaches map, for-each, length or filter. A set! still
;; reaches user code, and (eval ... system-global-environment). The earlier
;; sections defined car and not in the user environment, so their set!
;; tests go through system-global-environment.
(section "Integrated primitives")

(define integ-saved-null? null?)
(define integ-saved-cdr cdr)
(define integ-saved-pair? pair?)
(set! null? (lambda (x) #f))
(set! cdr (lambda (x) '()))
(set! pair? (lambda (x) #f))
(define integ-set-result
  (list (length (list 1 2))
        (map (lambda (x) (* x 2)) '(1 2 3))
        (with-output-to-string (lambda () (for-each display (list 1 2))))
        (filter odd? '(1 2 3))
        (assq 'b '((a 1) (b 2)))
        (reverse '(1 2 3))
        (null? '())
        (cdr '(1 2))
        (eval '(pair? '(1)) system-global-environment)))
(set! null? integ-saved-null?)
(set! cdr integ-saved-cdr)
(set! pair? integ-saved-pair?)
(test "set! of null?, cdr and pair? reaches user code but not the stdlib"
      '(2 (2 4 6) "12" (1 3) (b 2) (3 2 1) #f () #f)
      integ-set-result)

(eval '(define integ-saved-sys-car car) system-global-environment)
(eval '(set! car (lambda (x) 'z)) system-global-environment)
(define integ-car-result
  (list (with-output-to-string (lambda () (for-each display (list 1 2))))
        (eval '(car '(1)) system-global-environment)
        (vector-ref (vector-map (lambda (x) x) #(5)) 0)))
(eval '(set! car integ-saved-sys-car) system-global-environment)
(test "set! of the system car reaches eval there, not for-each"
      '("12" z 5) integ-car-result)

(define integ-saved-user-car car)
(define (car x) 'mine)
(define integ-define-car
  (with-output-to-string (lambda () (for-each display '(1 2 3)))))
(set! car integ-saved-user-car)
(define (null? x) #f)
(define integ-define-null (length (list 1 2)))
(define null? integ-saved-null?)
(define integ-saved-not not)
(define (not x) 1)
(define integ-define-not (filter odd? '(1 2 3)))
(set! not integ-saved-not)
(define integ-saved-vector-ref vector-ref)
(define integ-saved-plus +)
(define (vector-ref v i) 'mine)
(define (+ . args) 'mine)
(define integ-define-vr
  (list (vector-map (lambda (x) x) #(1 2)) (reduce max 0 '(1 5 2))
        (vector->list #(1 2 3) 1) (string-pad-left "7" 3)))
(set! vector-ref integ-saved-vector-ref)
(set! + integ-saved-plus)
(test "a user define of car, null?, not, vector-ref and + leaves the stdlib alone"
      '("123" 2 (1 3) (#(1 2) 5 (2 3) "  7"))
      (list integ-define-car integ-define-null integ-define-not
            integ-define-vr))

;; The stdlib's own macros name primitives too: dynamic-wind's unless calls
;; not, and the case in access-condition, record-constructor, import and pp
;; calls memv. Where the stdlib expands them it keeps the primitives, in the
;; compiler (whose expansion reaches them through aliases of the system
;; bindings) as in the interpreter.
(define-record-type integ-point (make-integ-point x y) integ-point?
  (x integ-point-x) (y integ-point-y))
(eval '(define integ-saved-sys-not not) system-global-environment)
(eval '(define integ-saved-sys-memv memv) system-global-environment)
(eval '(set! not (lambda (x) x)) system-global-environment)
(eval '(set! memv (lambda (k l) #f)) system-global-environment)
(define integ-macro-result
  (let* ((out '())
         (wind (call/cc
                (lambda (k)
                  (dynamic-wind (lambda () (set! out (cons 'in out)))
                                (lambda () (k 'esc))
                                (lambda () (set! out (cons 'out out)))))))
         (message (call/cc
                   (lambda (k)
                     (with-exception-handler
                      (lambda (e) (k (access-condition e 'message)))
                      (lambda () (error "boom" 1))))))
         (point ((record-constructor integ-point) 1 2))
         (imported (let () (import (only (scheme base) caar)) (caar '((5)))))
         (printed (with-output-to-string (lambda () (pp ''a)))))
    (list wind (reverse out) message (integ-point-y point) imported printed)))
(eval '(set! not integ-saved-sys-not) system-global-environment)
(eval '(set! memv integ-saved-sys-memv) system-global-environment)
(test "set! of not and memv does not reach the stdlib's unless and case"
      '(esc (in out) "boom" 2 5 "'a\n")
      integ-macro-result)

;; set! reports a variable it cannot assign as the interpreter does, from
;; compiled code too.
(define (integ-set-report thunk)
  (call/cc
   (lambda (k)
     (with-exception-handler (lambda (c) (k (condition/report-string c)))
                             thunk))))
(define integ-immutable-env (environment '(scheme base)))
(define integ-set-car (eval '(lambda (v) (set! car v)) integ-immutable-env))
(test "set! of an unbound variable or an immutable binding reports it"
      '("Unbound variable: integ-never-defined"
        "set!: environment is immutable")
      (list (integ-set-report
             (lambda () (set! integ-never-defined 1)))
            (integ-set-report (lambda () (integ-set-car 1)))))

;;; ============================================================================
;;; The VM's fast paths (vm.c, vm_run_fast) against the general operations
;;; ============================================================================

;; Each procedure runs often enough to be in its fast path, then meets an
;; operand that is not the common case.
(define (fast-warm f . args) (do ((i 0 (+ i 1))) ((= i 20)) (apply f args)))
(define (fast-add a b) (+ a b))
(define (fast-sub a b) (- a b))
(define (fast-mul a b) (* a b))
(define (fast-div a b) (/ a b))
(define (fast-mod a b) (modulo a b))
(define (fast-inc a) (+ a 1))
(define (fast-dec a) (- a 1))
(define (fast-cmp a b)
  (list (if (< a b) 1 0) (if (> a b) 1 0) (if (<= a b) 1 0) (if (>= a b) 1 0)
        (if (= a b) 1 0) (< a b) (not (= a b))))
(fast-warm fast-add 1 2)
(fast-warm fast-sub 1 2)
(fast-warm fast-mul 3 2)
(fast-warm fast-mod 7 2)
(fast-warm fast-inc 7)
(fast-warm fast-dec 7)
(fast-warm fast-cmp 1 2)
(define fast-max 1073741823) ; the VM's fixnums are 31 bits wide
(define fast-min -1073741824)

(test "arithmetic carries past the fixnum range and back"
      '(1073741824 -1073741825 1073741823 -1073741824 2147483646 -2147483648
        1152921502459363329 1152921504606846976 1073741824 1073741824
        -1073741825)
      (list (fast-inc fast-max) (fast-dec fast-min)
            (fast-dec (fast-inc fast-max)) (fast-inc (fast-dec fast-min))
            (fast-add fast-max fast-max) (fast-add fast-min fast-min)
            (fast-mul fast-max fast-max) (fast-mul fast-min fast-min)
            (fast-sub 0 fast-min) (fast-mul fast-min -1)
            (fast-sub fast-min 1)))
(test "arithmetic past 64 bits after a warm loop"
      '(9223372036854775808 -9223372036854775809 4611686018427387904)
      (list (fast-inc 9223372036854775807) (fast-dec -9223372036854775808)
            (fast-mul 2147483648 2147483648)))
(test "flonum and mixed operands"
      '(3.5 -.5 3. .5 .25 -1.5 2.5)
      (list (fast-add 1 2.5) (fast-sub 2 2.5) (fast-mul 1.5 2) (fast-div 1. 2)
            (fast-div 1 4.) (fast-dec -.5) (fast-inc 1.5)))
(test "exact zero with a flonum operand"
      (list (+ 0 -0.) (- 0 0.) (* 0 1.5) (* 1.5 0) (/ 0 1.5))
      (list (fast-add 0 -0.) (fast-sub 0 0.) (fast-mul 0 1.5)
            (fast-mul 1.5 0) (fast-div 0 1.5)))
(test "comparisons of mixed operands"
      '((1 0 1 0 0 #t #t) (0 1 0 1 0 #f #t) (0 0 1 1 1 #f #f)
        (1 0 1 0 0 #t #t) (0 0 0 0 0 #f #t) (1 0 1 0 0 #t #t))
      (list (fast-cmp 0 .5) (fast-cmp 2 1.5) (fast-cmp 2. 2)
            (fast-cmp fast-max 1e10) (fast-cmp (/ 0. 0.) 1)
            (fast-cmp 9007199254740992. 9007199254740993)))
(test "modulo signs" '(1 1 -1 -1 0 0)
      (list (fast-mod 7 2) (fast-mod -7 2) (fast-mod 7 -2) (fast-mod -7 -2)
            (fast-mod 6 -2) (fast-mod 0 5)))

(define (fast-message thunk)
  (call/cc (lambda (k)
             (with-exception-handler
              (lambda (e) (k (condition/report-string e))) thunk))))
(define (fast-kinds v i) (vector-ref v i))
(define (fast-walk l) (car (cdr l)))
(define (fast-two a b) (list a b))
(fast-warm fast-kinds (vector 1 2) 1)
(fast-warm fast-walk '(1 2))
(fast-warm fast-two 1 2)
(test "a warm instruction still reports a bad operand"
      '("The object (), passed as the first argument to cdr, is not the correct type."
        "The object 2, passed as the second argument to vector-ref, is not in the correct range."
        "The object -1, passed as the second argument to vector-ref, is not in the correct range."
        "The object a, passed as the first argument to integer-add, is not the correct type."
        "The object 0, passed as the second argument to integer-remainder, is not in the correct range.")
      (list (fast-message (lambda () (fast-walk '())))
            (fast-message (lambda () (fast-kinds (vector 1 2) 2)))
            (fast-message (lambda () (fast-kinds (vector 1 2) -1)))
            (fast-message (lambda () (fast-inc 'a)))
            (fast-message (lambda () (fast-mod 1 0)))))
(test "a warm call still checks the argument count" 'caught
      (call/cc (lambda (k)
                 (with-exception-handler
                  (lambda (e) (k 'caught))
                  (lambda () (apply fast-two '(1 2 3)))))))

;; Locals, captured variables and accumulators through deep recursion.
(define (fast-depth n) (if (= n 0) 0 (+ 1 (fast-depth (- n 1)))))
(test "recursion beyond the initial stacks" 50000 (fast-depth 50000))
(define (fast-build n) (if (= n 0) '() (cons (* n 1.5) (fast-build (- n 1)))))
(test "a list built across collections" 30000150000.
      (begin (fast-build 200000) (fold-left + 0. (fast-build 200000))))

;; A name redefined while the code calling it is warm.
(define (fast-callee x) (* x 2))
(define (fast-caller n)
  (let loop ((i 0) (acc '()))
    (cond ((= i n) (reverse acc))
          (else
           (if (= i 3) (set! fast-callee (lambda (x) (list x))))
           (loop (+ i 1) (cons (fast-callee i) acc))))))
(test "a procedure assigned inside a warm loop" '(0 2 4 (3) (4))
      (fast-caller 5))

;; The guard of an integrated primitive whose name was reassigned keeps the
;; call's argument count, whatever it is, while it fills its lookup cache.
(define (fast-guards)
  (list (+) (+ 1) (+ 1 2) (+ 1 2 3) (+ 1 2 3 4) (+ 1 2 3 4 5)
        (+ 1 2 3 4 5 6) (+ 1 2 3 4 5 6 7)
        (vector) (vector 1) (vector 1 2) (vector 1 2 3) (vector 1 2 3 4)
        (append) (append '(1)) (append '(1) '(2)) (append '(1) '(2) '(3))
        (append '(1) '(2) '(3) '(4)) (append '(1) '(2) '(3) '(4) '(5))
        (string-append) (string-append "a") (string-append "a" "b")
        (string-append "a" "b" "c") (string-append "a" "b" "c" "d")))
(define fast-guards-plain (fast-guards))
(define fast-saved (list + vector append string-append))
(define (fast-tagged f) (lambda args (cons 'mine (apply f args))))
(set! + (lambda args (list 'mine (apply (car fast-saved) args))))
(set! append (lambda args (cons 'mine (apply (caddr fast-saved) args))))
(set! string-append
      (lambda args (list 'mine (apply (cadddr fast-saved) args))))
(define fast-guards-mine (list (fast-guards) (fast-guards)))
(set! + (car fast-saved))
(set! append (caddr fast-saved))
(set! string-append (cadddr fast-saved))
(test "guarded calls of a reassigned primitive keep their argument counts"
      '(#t #t #t
        ((mine 0) (mine 1) (mine 3) (mine 6) (mine 10) (mine 15) (mine 21)
         (mine 28) #() #(1) #(1 2) #(1 2 3) #(1 2 3 4)
         (mine) (mine 1) (mine 1 2) (mine 1 2 3) (mine 1 2 3 4)
         (mine 1 2 3 4 5)
         (mine "") (mine "a") (mine "ab") (mine "abc") (mine "abcd")))
      (list (equal? (fast-guards) fast-guards-plain)
            (equal? (fast-guards) fast-guards-plain)
            (equal? (car fast-guards-mine) (cadr fast-guards-mine))
            (car fast-guards-mine)))

(define (fast-rest a . r) (if (null? r) (list a) (cons a r)))
(define (fast-rest-loop n . r)
  (if (= n 0) r (apply fast-rest-loop (- n 1) n r)))
(define (fast-values n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (loop (+ i 1)
              (cons (call-with-values
                        (lambda () (if (even? i) (values i (* i i)) (values)))
                      (lambda r (apply + r)))
                    (cons (call-with-values (lambda () (values i 'x 2.5))
                            (lambda (a b c) (list c b a)))
                          acc))))))
(test "rest arguments and multiple values in warm code"
      '((1) (1 2) (1 2 3) (1 2 3 4 5) (2.5 x 3) 6 (2.5 x 2) (caught caught))
      (begin
        (fast-values 20)
        (let ((v (reverse (fast-values 4))))
          (list (fast-rest 1) (fast-rest 1 2) (fast-rest-loop 3)
                (fast-rest 1 2 3 4 5)
                (cadr v) (caddr v) (cadddr v)
                (map (lambda (thunk)
                       (call/cc (lambda (k)
                                  (with-exception-handler
                                   (lambda (e) (k 'caught)) thunk))))
                     (list (lambda ()
                             (call-with-values (lambda () (values 1 2))
                               (lambda (a) a)))
                           (lambda ()
                             (call-with-values (lambda () 1)
                               (lambda (a b) a)))))))))
(define (fast-inner n)
  (define a n)
  (define (even? k) (if (= k 0) #t (odd? (- k 1))))
  (define (odd? k) (if (= k 0) #f (even? (- k 1))))
  (define a2 (* a 2))
  (let* ((b (+ a2 1)) (c (lambda () (+ a b))))
    (set! a 100)
    (define d (c))
    (list a a2 b d (even? n) (odd? n))))
(test "internal definitions in warm code"
      '((100 14 15 115 #f #t) (100 16 17 117 #t #f))
      (begin (fast-warm fast-inner 5) (list (fast-inner 7) (fast-inner 8))))

;; apply, rest parameters some closure captures, and list walks.
(define (fast-report thunk)
  (call/cc (lambda (k)
             (with-exception-handler
              (lambda (e) (k (condition/report-string e))) thunk))))
(define (fast-captured a b . r) (lambda () (list a b r)))
(define (fast-captured-all . r) (lambda () (set! r (cons 'n r)) r))
(define (fast-apply f . args) (apply f args))
(define (fast-apply-mid f l) (apply f 1 2 l))
(define (fast-apply-tail n l)
  (if (= n 0) (apply list n l) (apply fast-apply-tail (- n 1) (list l))))
(define (fast-lists l) (list (length l) (reverse l) (list? l)))
(define fast-circle (let ((l (list 1 2 3))) (set-cdr! (cddr l) l) l))
(test "apply and rest parameters in warm code"
      '((1 2 ()) (1 2 (3 4)) (n) (n 1 2) (1 2 (3)) 6.5 (1 2) #(1 2 3 4)
        (n 1 2 7) (0 5 6) 499500)
      (let ((once (lambda ()
                    (list ((fast-captured 1 2)) ((fast-captured 1 2 3 4))
                          ((fast-captured-all)) ((fast-captured-all 1 2))
                          ((fast-apply fast-captured 1 2 3))
                          (fast-apply + 1 2 3.5)
                          (fast-apply-mid list '())
                          (fast-apply-mid vector '(3 4))
                          ((fast-apply-mid fast-captured-all '(7)))
                          (fast-apply-tail 1000 '(5 6))
                          (apply + (iota 1000))))))
        (fast-warm once)
        (once)))
(test "warm apply and list walks report improper lists"
      '("apply: Improper argument list (1 2 . 3)"
        "The object (1 . 2), passed as an argument to length, is not the correct type."
        #f #f)
      (begin
        (fast-warm fast-lists '(1 2 3))
        (list (fast-report (lambda () (fast-apply-mid list 3)))
              (fast-report (lambda () (length '(1 . 2))))
              (list? '(1 2 . 3))
              (list? fast-circle))))
(test "list walks of any length" '((3 (3 2 1) #t) (0 () #t) 5000 5000 #t)
      (let ((long (iota 5000)))
        (list (fast-lists '(1 2 3)) (fast-lists '())
              (length long) (+ 1 (car (reverse long))) (list? long))))
(define fast-cell 1)
(define (fast-exchange v) (set! fast-cell v))
(test "set! returns the old value from warm code" '(1 2 3)
      (begin (fast-warm fast-exchange 1)
             (let* ((a (fast-exchange 2)) (b (fast-exchange 3))
                    (c (fast-exchange 4)))
               (list a b c))))
(define (fast-abs x) (abs x))
(fast-warm fast-abs -1)
(test "abs of every kind of number" '(1 1073741824 1.5 1/2 9223372036854775808)
      (map fast-abs '(-1 -1073741824 -1.5 -1/2 -9223372036854775808)))

;;; ============================================================================
;;; Loops the compiler turns into jumps (compile.c, compile_loop_in_place),
;;; and ones that only look as if it could
;;; ============================================================================

(define (inplace-sum v)
  (let ((n (vector-length v)))
    (do ((i 0 (+ i 1)) (s 0 (+ s (vector-ref v i)))) ((= i n) s))))
(define (inplace-nested n)
  (+ 1 (let outer ((i 0) (acc 0))
         (if (= i n)
             acc
             (let inner ((j 0) (acc acc))
               (if (= j i)
                   (outer (+ i 1) acc)
                   (inner (+ j 1) (+ acc j))))))))
(define (inplace-swap a b n)
  (let loop ((a a) (b b) (n n)) (if (= n 0) (list a b) (loop b a (- n 1)))))
(define (inplace-frames n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        acc
        (let ((x (* i i)))
          (let ((f (lambda () x)))
            (if (even? i)
                (loop (+ i 1) (cons (f) acc))
                (loop (+ i 1) acc)))))))
(test "loops in place: do, nested, swapped variables, frames in the body"
      '(10 121 (2 1) (36 16 4 0))
      (list (inplace-sum (vector 1 2 3 4)) (inplace-nested 10)
            (inplace-swap 1 2 3) (inplace-frames 7)))

(define-syntax inplace-plus (syntax-rules () ((_ a b) (+ a b))))
(define-syntax inplace-thunk (syntax-rules () ((_ e) (lambda () e))))
(define-syntax inplace-assign (syntax-rules () ((_ v e) (set! v e))))
(define (inplace-hidden n)
  (let loop ((i 0)) (if (= i n) 0 (inplace-plus i (loop (+ i 1))))))
(define (inplace-hidden-capture n)
  (let loop ((i 0) (fs '()))
    (if (= i n)
        (map (lambda (f) (f)) fs)
        (loop (+ i 1) (cons (inplace-thunk (* i n)) fs)))))
(define (inplace-hidden-set n)
  (let loop ((i 0) (s 0))
    (if (= i n) s (begin (inplace-assign s (+ s i)) (loop (+ i 1) s)))))
(define (inplace-list n)
  (let loop ((i 0)) (if (= i n) '() (cons i (loop (+ i 1))))))
(define (inplace-value n)
  (let loop ((i 0)) (if (< i n) (apply loop (list (+ i 1))) i)))
(define (inplace-shadow n)
  (let loop ((i 0))
    (if (= i n)
        i
        (let ((loop (lambda (x) (list 'inner x)))) (loop (+ i 1))))))
(define (inplace-own-name x) (let loop ((loop x)) (+ loop 1)))
(define (inplace-assigned n)
  (let loop ((i 0))
    (if (= i 2) (set! loop (lambda (x) (list 'new x))))
    (if (< i n) (loop (+ i 1)) i)))
(define (inplace-arity n) (let loop ((i 0)) (if (< i n) (loop) i)))
(define (inplace-defines n)
  (let loop ((i 0) (acc 0))
    (define twice (* i 2))
    (if (= i n) acc (loop (+ i 1) (+ acc twice)))))
(test "loops that need a closure still get one"
      '(10 (20 15 10 5 0) 10 (0 1 2 3 4) 5 (inner 1) 6 (new 3) caught 20)
      (list (inplace-hidden 5) (inplace-hidden-capture 5)
            (inplace-hidden-set 5) (inplace-list 5) (inplace-value 5)
            (inplace-shadow 5) (inplace-own-name 5) (inplace-assigned 5)
            (call/cc (lambda (k)
                       (with-exception-handler (lambda (e) (k 'caught))
                                               (lambda () (inplace-arity 3)))))
            (inplace-defines 5)))

(define (inplace-reenter)
  (let ((k #f) (count 0) (out '()))
    (let loop ((i 0))
      (if (< i 3)
          (begin
            (call/cc (lambda (c) (if (= i 1) (set! k c))))
            (set! out (cons i out))
            (loop (+ i 1)))))
    (set! count (+ count 1))
    (if (< count 3) (k #f))
    (reverse out)))
(define (inplace-generator l)
  (define return #f)
  (define (next)
    (call/cc
     (lambda (r)
       (set! return r)
       (let loop ((l l))
         (if (pair? l)
             (begin (call/cc (lambda (k)
                               (set! next (lambda () (k #f)))
                               (return (car l))))
                    (loop (cdr l)))))
       (return 'done))))
  (lambda () (call/cc (lambda (r) (set! return r) (next)))))
(test "continuations taken inside a loop in place keep its variables"
      '((0 1 2 1 2 1 2) (a b c done))
      (list (inplace-reenter)
            (let* ((g (inplace-generator '(a b c))) (a (g)) (b (g)) (c (g))
                   (d (g)))
              (list a b c d))))

(define (inplace-in-cons l)
  (cond ((null? l) '())
        (else (cons (let loop ((i 0) (s 0))
                      (if (= i (car l)) s (loop (+ i 1) (+ s i))))
                    (inplace-in-cons (cdr l))))))
(define (inplace-around-self n acc)
  (if (= n 0)
      acc
      (let loop ((i 0) (acc acc))
        (if (= i 3) (inplace-around-self (- n 1) acc) (loop (+ i 1) (+ acc i))))))
(define (inplace-cases l)
  (let loop ((l l) (n 0))
    (cond ((null? l) n)
          ((symbol? (car l))
           (case (car l)
             ((a) (loop (cdr l) (+ n 1)))
             ((b) => (lambda (x) (list x n)))
             (else (when #t 'skip (loop (cdr l) n)))))
          ((assv (car l) '((1 . 10) (2 . 20)))
           => (lambda (p) (+ n (cdr p))))
          (else (or (and (eq? (car l) 5) 'five) (loop (cdr l) (+ n 100)))))))
(test "loops in place among other constructs"
      '((0 1 3 6) 60000 3 (b 1) 21 102 five)
      (list (inplace-in-cons '(1 2 3 4)) (inplace-around-self 20000 0)
            (inplace-cases '(a a c a)) (inplace-cases '(a b))
            (inplace-cases '(a 2)) (inplace-cases '(a 7 a))
            (inplace-cases '(a 5))))
(define (inplace-many-bans l)
  ;; Scopes that need a frame after others that do not, and the reverse.
  (let* ((a (let loop ((i 0)) (if (= i 3) i (inplace-plus 0 (loop (+ i 1))))))
         (b (let ((x a)) (let loop ((i x)) (if (= i 0) x (loop (- i 1))))))
         (c (let ((y b)) (inplace-thunk y)))
         (d (let loop ((i 0) (s 0)) (if (= i 4) s (loop (+ i 1) (+ s i)))))
         (e (let ((z d)) (inplace-assign z (+ z 1)) z)))
    (list a b (c) d e l)))
(test "each scope is compiled for its own needs" '(3 3 3 6 7 l)
      (inplace-many-bans 'l))
(define (inplace-huge-count n)
  (let loop ((i 0) (a 0) (b 1)) (if (= i n) a (loop (+ i 1) b (modulo (+ a b) 1000)))))
(test "a loop in place runs in constant space" 875 (inplace-huge-count 1000000))

;;; ============================================================================
;;; Translated code (vm_translate.c) leaves out the guards of primitives until
;;; one is redefined, which may happen while it runs
;;; ============================================================================

(define translated-saved-abs abs)
(define-syntax translated-abs (syntax-rules () ((_ x) (abs x))))
(define (translated-direct x) (abs x))
(define (translated-alias x) (translated-abs x))
(define (translated-both) (list (translated-direct -2) (translated-alias -2)))
(define (translated-redefine value)
  (set! abs (lambda (x) value)))
(define (translated-loop n change)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (begin
          (if (= i 3) (change))
          (loop (+ i 1) (cons (abs -1) acc))))))
(test "a primitive's calls before it is redefined" '((2 2) (2 2) (2 2))
      (let* ((a (translated-both)) (b (translated-both)))
        (list a b (translated-both))))
(test "assigning a primitive's name in a running loop" '(1 1 1 new new)
      (begin (translated-loop 5 (lambda () #f))
             (translated-loop 5 (lambda () #f))
             (translated-loop 5 (lambda () (translated-redefine 'new)))))
(test "redefinition reaches code already translated" '(new new)
      (translated-both))
(set! abs translated-saved-abs)
(test "and so does putting the primitive back" '((2 2) (1 1 1 1 1))
      (list (translated-both) (translated-loop 5 (lambda () #f))))

;; From a procedure that a primitive calls, and by a new definition.
(define (translated-table-loop table n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (begin
          (hash-table-update! table 'k
                              (lambda (x)
                                (if (= x 3) (translated-redefine 'new))
                                (+ x 1))
                              (lambda () 0))
          (loop (+ i 1) (cons (abs -2) acc))))))
(define translated-table (make-equal-hash-table))
(test "a primitive's name assigned from inside another primitive"
      '((2 2) (2 new new))
      (let ((a (translated-table-loop translated-table 2)))
        (list a (translated-table-loop translated-table 3))))
(set! abs translated-saved-abs)
(define translated-saved-min min)
(define (translated-min a b) (min a b))
(test "a primitive before a new definition of it" '(1 1 1)
      (let* ((a (translated-min 1 2)) (b (translated-min 1 2)))
        (list a b (translated-min 1 2))))
(define (min a b) (list 'min a b))
(test "a new definition of a primitive" '(min 1 2) (translated-min 1 2))
(set! min translated-saved-min)

;;; Primitives that translated code has instructions for, called in every shape:
;;; on variables, constants and results, for a value and for a branch
(define (translated-string-chars s)
  (let loop ((i (- (string-length s) 1)) (acc '()))
    (if (< i 0) acc (loop (- i 1) (cons (string-ref s i) acc)))))
(define (translated-string-first s) (string-ref (string-append s "") 0))
(define (translated-string-of i) (string-ref "h\xe9;\x3bb;\x1d11e;z" i))
(define (translated-char-tests a b)
  (list (char=? a b) (if (char=? a b) 'same 'different) (char<? a b)
        (if (not (char<? a b)) 'not-less 'less) (char=? a #\b) (char=? a a b)
        (char->integer a)))
(define (translated-divide a b)
  (list (quotient a b) (remainder a b) (quotient a 7) (remainder a 7)))
(define (translated-condition procedure . args)
  (guard (e (#t (condition/report-string e))) (apply procedure args)))
(define (translated-thrice thunk)
  (let* ((a (thunk)) (b (thunk)) (c (thunk)))
    (if (and (equal? a b) (equal? b c)) a (list 'differ a b c))))
(test "strings in translated code"
      '((#\a #\b #\c) () (#\h #\xe9 #\x3bb #\x1d11e #\z) (#\c #\d #\e) #\q #\x3bb #\z)
      (translated-thrice
       (lambda ()
         (list (translated-string-chars "abc") (translated-string-chars "")
               (translated-string-chars "h\xe9;\x3bb;\x1d11e;z")
               (translated-string-chars (substring "abcdef" 2 5))
               (translated-string-first "q") (translated-string-of 2)
               (translated-string-of 4)))))
(test "a string changed between reads" '((#\a #\b) (#\x3bb #\b) (#\x3bb #\c) (#\a #\c))
      (translated-thrice
       (lambda ()
         (let* ((s (string-copy "ab")) (a (translated-string-chars s))
                (b (begin (string-set! s 0 #\x3bb) (translated-string-chars s)))
                (c (begin (string-set! s 1 #\c) (translated-string-chars s))))
           (string-set! s 0 #\a)
           (list a b c (translated-string-chars s))))))
(test "characters in translated code"
      '((#t same #f not-less #f #t 97) (#f different #t less #f #f 97)
        (#f different #f not-less #t #f 98) (#f different #f not-less #f #f 955))
      (translated-thrice
       (lambda ()
         (map translated-char-tests '(#\a #\a #\b #\x3bb) '(#\a #\b #\a #\a)))))
(test "integer division in translated code"
      '((3 2 2 3) (-3 -2 -2 -3) (-3 2 2 3) (1073741824 0 -153391689 -1)
        (9223372036854775808 0 -1317624576693539401 -1)
        (100000000000000000000 0 14285714285714285714 2) (3. 2. 2. 3.))
      (translated-thrice
       (lambda ()
         (map translated-divide
              '(17 -17 17 -1073741824 -9223372036854775808 100000000000000000000 17.)
              '(5 5 -5 -1 -1 1 5)))))
(test "errors from those primitives in translated code"
      '("The object 3, passed as an argument to string-ref, is not in the correct range."
        "The object -1, passed as an argument to string-ref, is not the correct type."
        "The object abc, passed as an argument to string-length, is not the correct type."
        "The object 5, passed as the first argument to char->integer, is not the correct type."
        "The object 0, passed as the second argument to integer-quotient, is not in the correct range.")
      (translated-thrice
       (lambda ()
         (list (translated-condition (lambda (s i) (string-ref s i)) "abc" 3)
               (translated-condition (lambda (s i) (string-ref s i)) "abc" -1)
               (translated-condition translated-string-chars 'abc)
               (translated-condition (lambda (a b) (char=? a b)) 5 #\a)
               (translated-condition (lambda (a b) (quotient a b)) 5 0)))))

;;; ============================================================================
;;; Calls remember which procedure their variable holds, until it is assigned
;;; ============================================================================

(define (callee-f x) 'first)
(define (callee-set value) (set! callee-f (lambda (x) value)))
(define (callee-call) (callee-f 1))
(define (callee-tail-calls n acc)
  (if (= n 0)
      acc
      (begin
        (if (even? n) (callee-set n))
        (callee-tail-calls (- n 1) (cons (callee-f n) acc)))))
(test "a called variable assigned again and again" '(first first 1 2 3 3 4)
      (let* ((a (callee-call)) (b (callee-call))
             (c (begin (callee-set 1) (callee-call)))
             (d (begin (callee-set 2) (callee-call)))
             (e (begin (callee-set 3) (callee-call)))
             (f (callee-call))
             (g (begin (callee-set 4) (callee-call))))
        (list a b c d e f g)))
(test "a called variable assigned in the loop that calls it"
      '((2 2 4 4 6 6 8 8) (2 2 4 4 6 6 8 8))
      (let ((a (callee-tail-calls 8 '())))
        (list a (callee-tail-calls 8 '()))))

(define (callee-g x) (list 'old x))
(define (callee-g-call) (callee-g 1))
(test "a called variable before it is defined again" '((old 1) (old 1))
      (let ((a (callee-g-call))) (list a (callee-g-call))))
(define (callee-g x) (list 'new x))
(test "a called variable defined again" '(new 1) (callee-g-call))

;; Assigned under another name, by a macro.
(define (callee-h x) (list x))
(define-syntax callee-h-set! (syntax-rules () ((_ value) (set! callee-h value))))
(define (callee-h-calls n)
  (if (= n 0)
      '()
      (begin
        (if (= n 3) (callee-h-set! (lambda (x) 'assigned)))
        (let ((first (callee-h n)))
          (cons first (callee-h-calls (- n 1)))))))
(test "a called variable assigned by a macro" '((5) (4) assigned assigned assigned)
      (callee-h-calls 5))

;; A library procedure, once called, defined by the program.
(define (callee-library-call) (delete 1 '(1 2 3)))
(test "a library procedure" '((2 3) (2 3))
      (let ((a (callee-library-call))) (list a (callee-library-call))))
(define callee-saved-delete delete)
(define (delete item list) 'mine)
(test "a library procedure shadowed by a definition" 'mine (callee-library-call))
(set! delete callee-saved-delete)
(test "and assigned" '(2 3) (callee-library-call))

;; Assigned through an import of an import, both renamed.
(define-library (callee inner)
  (export (rename callee-i callee-i-once) callee-i-call)
  (import (scheme base))
  (begin (define (callee-i x) (list 'old x))
         (define (callee-i-call) (callee-i 0))))
(define-library (callee outer)
  (export (rename callee-i-once callee-i-twice))
  (import (scheme base) (callee inner)))
(import (callee inner) (callee outer))
(test "a library's procedure" '((old 0) (old 0) (old 0))
      (let* ((a (callee-i-call)) (b (callee-i-call))) (list a b (callee-i-call))))
(set! callee-i-twice (lambda (x) (list 'new x)))
(test "a library's procedure assigned by a program that imports it"
      '((new 0) (new 1)) (list (callee-i-call) (callee-i-once 1)))

;;; ============================================================================
;;; Summary
;;; ============================================================================

;;; An integer in a variable, a pair, a vector or a record is the same whether
;;; it was computed there or read from the source
(define (computed-three) (+ 1 2))
(define integer-global (computed-three))
(set! integer-global (- (+ integer-global 1) 1))
(define-record-type integer-box (make-integer-box value) integer-box?
  (value integer-box-value set-integer-box-value!))
(define integer-vector (make-vector 2 0))
(vector-set! integer-vector 0 (computed-three))
(vector-set! integer-vector 1 integer-global)
(define integer-places
  (let ((box (make-integer-box (computed-three)))
        (assigned (make-integer-box #f)))
    (set-integer-box-value! assigned (computed-three))
    (list integer-global
          (vector-ref integer-vector 0)
          (integer-box-value box)
          (integer-box-value assigned)
          ((lambda (x) ((lambda () x))) (computed-three))
          (car ((lambda rest rest) (computed-three)))
          (call-with-values (lambda () (values (computed-three) 4))
            (lambda (x y) x)))))
(test "computed integers" '(#t #t (3) (3 . b) d "3" 3. yes 8)
      (let ((results
             (map (lambda (x)
                    (list (eq? x 3) (equal? (vector x) '#(3)) (memv x '(1 2 3))
                          (assoc x '((3 . b))) (vector-ref '#(a b c d) x)
                          (number->string x) (exact->inexact x)
                          (case x ((3) 'yes) (else 'no)) (expt 2 x)))
                  integer-places)))
        (and (apply = integer-places)
             (every (lambda (r) (equal? r (car results))) results)
             (car results))))
(test "computed integers as hash table keys" '(2 3 3)
      (let ((table (make-equal-hash-table)))
        (for-each (lambda (x)
                    (hash-table-set! table x x)
                    (hash-table-set! table (vector x) x))
                  integer-places)
        (list (hash-table-size table)
              (hash-table-ref/default table 3 #f)
              (hash-table-ref/default table '#(3) #f))))

;;; A call of a record procedure is done without entering it, for as long as
;;; the variable holds that procedure
(define-record-type swap-thing (make-swap-thing a b) swap-thing?
  (a swap-thing-a set-swap-thing-a!)
  (b swap-thing-b))
(define-record-type swap-other (make-swap-other a) swap-other? (a swap-other-a))
(define (swap-get x) (swap-thing-a x))
(define (swap-put! x value) (set-swap-thing-a! x value))
(define (swap-is? x) (if (swap-thing? x) 'yes 'no))
(define (swap-fails? f . args)
  (call-with-current-continuation
   (lambda (k)
     (with-exception-handler
      (lambda (e) (k 'failed))
      (lambda () (apply f args))))))
(define swap-one (make-swap-thing 1 2))
(do ((i 0 (+ i 1))) ((= i 20))
  (swap-get swap-one) (swap-is? swap-one) (swap-put! swap-one i))
(test "record procedures" '(19 yes no no no)
      (cons (swap-get swap-one)
            (map swap-is? (list swap-one (make-swap-other 1) 5 (vector 1 2)))))
(test "record procedures of the wrong thing" '(failed failed failed failed 19)
      (list (swap-fails? swap-get 5)
            (swap-fails? swap-get (make-swap-other 1))
            (swap-fails? swap-put! 'x 1)
            (swap-fails? swap-put! (make-swap-other 1) 1)
            (swap-get swap-one)))
(define swap-old-a swap-thing-a)
(set! swap-thing-a (lambda (x) (list 'new (swap-old-a x))))
(test "record accessor assigned" '(new 19) (swap-get swap-one))
(set! swap-thing-a car)
(test "record accessor assigned a primitive" 1 (swap-get '(1 2)))
(set! swap-thing-a swap-old-a)
(test "record accessor assigned back" 19 (swap-get swap-one))
(set! swap-thing-a swap-thing-b)
(test "record accessor assigned another" 2 (swap-get swap-one))
(define swap-thing? pair?)
(test "record predicate defined again" '(no yes)
      (map swap-is? (list swap-one '(1))))
(define (swap-getter accessor) (lambda (x) (accessor x)))
(define swap-get-a (swap-getter swap-old-a))
(define swap-alone (list (swap-get-a swap-one) (swap-get-a swap-one)
                         (swap-get-a swap-one)))
(define swap-get-b (swap-getter swap-thing-b))
(test "one call with different accessors" '((19 19 19) 2 19 2 19)
      (list swap-alone (swap-get-b swap-one) (swap-get-a swap-one)
            (swap-get-b swap-one) (swap-get-a swap-one)))
(define (swap-local x)
  (define-record-type local (make-local v) local? (v local-v set-local-v!))
  (let ((p (make-local x)))
    (define (bump) (set-local-v! p (+ 1 (local-v p))))
    (bump) (bump) (bump)
    (list (local? p) (local? x) (local-v p) (lambda () (local-v p)) local-v)))
(define swap-locals (map swap-local '(1 2 3)))
(test "local record types" '((#t #f 4 4) (#t #f 5 5) (#t #f 6 6))
      (map (lambda (l)
             (list (car l) (cadr l) (caddr l) ((list-ref l 3))))
           swap-locals))
(define swap-new (make-swap-thing 1 2))
(gc-flip)
(swap-put! swap-new (list 1 2 3))
(do ((i 0 (+ i 1))) ((= i 200000)) (cons i i))
(test "new value in an old record" '(1 2 3) (swap-old-a swap-new))

;;; Integers of up to twelve 64-bit digits, many of them all ones, a single bit
;;; or zero, put through every operation: a digest of the results, which MIT
;;; agrees with
(define digit-base (expt 2 64))
(define digit-seed 12345)
(define (next-digit)
  (set! digit-seed
        (modulo (+ (* digit-seed 6364136223846793005) 1442695040888963407)
                digit-base))
  (quotient digit-seed 65536))
(define (awkward-digit)
  (let ((r (next-digit)))
    (case (modulo r 6)
      ((0) 0)
      ((1) (- digit-base 1))
      ((2) (quotient digit-base 2))
      ((3) 1)
      (else (* r 65537)))))
(define (awkward-integer max-digits)
  (let loop ((i (modulo (next-digit) max-digits)) (r 0))
    (if (= i 0)
        (if (even? (next-digit)) r (- r))
        (loop (- i 1) (+ (* r digit-base) (modulo (awkward-digit) digit-base))))))
(define integer-digest 0)
(define (digest! . results)
  (for-each
   (lambda (x)
     (set! integer-digest
           (modulo (+ (* integer-digest 1000003)
                      (cond ((boolean? x) (if x 1 2))
                            ((string? x) (string-length x))
                            (else x)))
                   (- (expt 2 127) 1))))
   results))
(define (digest-operations a b s)
  (digest! (+ a b) (- a b) (* a b) (* a a) (gcd a b) (< a b))
  (digest! (arithmetic-shift a s) (arithmetic-shift a (- s))
           (bitwise-and a b) (bitwise-xor a b) (bitwise-not a))
  (digest! (number->string a 10) (string->number (number->string a 10))
           (number->string b 7) (string->number (number->string b 16) 16))
  (digest! (inexact->exact (exact->inexact a)) (< a (exact->inexact a)))
  (call-with-values (lambda () (exact-integer-sqrt (abs a))) digest!)
  (if (not (= b 0))
      (let ((q (/ a b)))
        (digest! (quotient a b) (remainder a b) (modulo a b))
        (digest! (numerator q) (denominator q) (numerator (+ q (/ s 7))))
        (digest! (round q) (floor q) (< q (/ (+ a 1) b))
                 (< q (/ a (+ 1 (abs b)))) (< q (exact->inexact a)))
        (digest! (numerator (inexact->exact (exact->inexact q)))))))
(test "arithmetic on awkward integers" 22551499813507472327339904314928179155
      (do ((i 0 (+ i 1)))
          ((= i 400) integer-digest)
        (let* ((a (awkward-integer 13))
               (b (awkward-integer 10))
               (s (modulo (next-digit) 300)))
          (digest-operations a b s))))
(define (floor-root n)
  (call-with-values (lambda () (exact-integer-sqrt n)) (lambda (root rest) root)))
(test "integer square roots around squares" '()
      (let loop ((bits 2) (wrong '()))
        (if (= bits 400)
            wrong
            (let* ((root (- (expt 2 bits) (modulo (next-digit) 3)))
                   (square (* root root)))
              (loop (+ bits 1)
                    (if (and (= root (floor-root square))
                             (= root (floor-root (+ square root root)))
                             (= (- root 1) (floor-root (- square 1)))
                             (= root (sqrt square)))
                        wrong
                        (cons bits wrong)))))))

;;; A continuation is entered through the before thunks of its extent, the
;;; outermost first, once the after thunks of the one left have run
(define wind-trace '())
(define (within-winds names thunk)
  (define (note! what)
    (set! wind-trace (cons (cons what (car names)) wind-trace)))
  (if (null? names)
      (thunk)
      (dynamic-wind (lambda () (note! 'in))
                    (lambda () (within-winds (cdr names) thunk))
                    (lambda () (note! 'out)))))
(define (winds-between shared from to)
  (let ((entry #f) (entered? #f))
    (within-winds shared
      (lambda ()
        (within-winds to
          (lambda ()
            (call-with-current-continuation (lambda (k) (set! entry k)))))
        (if (not entered?)
            (begin
              (set! entered? #t)
              (set! wind-trace '())
              (within-winds from (lambda () (entry #f))))
            (set! wind-trace (reverse wind-trace)))))
    wind-trace))
(test "winding to a deeper extent"
      '((in . a) (out . a) (in . b) (in . c) (out . c) (out . b))
      (winds-between '() '(a) '(b c)))
(test "winding to a shallower extent, within another"
      '((out . s) (in . a) (in . b) (out . b) (out . a) (in . c) (out . c))
      (winds-between '(s) '(a b) '(c)))
(test "winding between extents as deep"
      '((in . a) (in . b) (out . b) (out . a)
        (in . c) (in . d) (out . d) (out . c))
      (winds-between '() '(a b) '(c d)))

;;; One dynamic extent serves all the parameters of a parameterize
(define converted '())
(define (converting-parameter name value)
  (make-settable-parameter value
    (lambda (x) (set! converted (cons (list name x) converted)) x)))
(define param-a (converting-parameter 'a 0))
(define param-b (converting-parameter 'b 10))
(set! converted '())
(test "of two values for one parameter the first counts" 1
      (parameterize ((param-a 1) (param-a 2)) (param-a)))
(test "values are converted last to first" '((a 1) (a 2)) converted)
(test "both values are undone" '(0 10) (list (param-a) (param-b)))
(test "a parameter changed inside is changed again on reentry"
      '((1 2 3) 0 10)
      (let ((entry #f) (seen '()))
        (parameterize ((param-a 1) (param-b 20))
          (call-with-current-continuation (lambda (k) (set! entry k)))
          (set! seen (cons (param-a) seen))
          (param-a (+ (param-a) 1)))
        (if (< (length seen) 3) (entry #f))
        (list (reverse seen) (param-a) (param-b))))
(test "multiple values leave a dynamic extent" '(1 2)
      (call-with-values
        (lambda () (parameterize ((param-a 1)) (values (param-a) 2)))
        list))
(test "multiple values leave a guard" '(1 2)
      (call-with-values (lambda () (guard (e (#t 0)) (values 1 2))) list))
(test "a guard body may define" 3
      (guard (e (#t 0)) (define x 1) (define y 2) (+ x y)))

;;; Bit operations are done on machine words where they fit
(test "shifts around the size of a word"
      '(4611686018427387904 9223372036854775808 -9223372036854775808
        -18446744073709551616 0 -1 -1 0)
      (list (arithmetic-shift 1 62) (arithmetic-shift 1 63)
            (arithmetic-shift -1 63) (arithmetic-shift -1 64)
            (arithmetic-shift 5 -63) (arithmetic-shift -5 -63)
            (arithmetic-shift -5 (- (expt 2 80)))
            (arithmetic-shift 5 (- (expt 2 80)))))
(test "bit operations on small and big integers"
      '(18446744073709551615 -1 0 18446744073709551613 -18446744073709551617)
      (let ((big (- (expt 2 64) 1)))
        (list (bitwise-and -1 big -1) (bitwise-ior -1 big)
              (bitwise-xor 5 big 5 big) (bitwise-xor 2 big)
              (bitwise-not (+ big 1)))))
(test "gcd around the size of a word"
      (list (expt 2 63) (expt 2 63) 1 (expt 3 30) 6)
      (list (gcd (- (expt 2 63)) 0) (gcd (- (expt 2 63)) (expt 2 70))
            (gcd (expt 3 50) (expt 2 70)) (gcd (expt 3 30) (- (expt 3 60)))
            (gcd 12 -18)))

;;; Comparisons that go on for long, of circular and of shared structures
(define (circular-iota n)
  (let ((items (iota n)))
    (set-cdr! (last-pair items) items)
    items))
(define (shared-tree depth)
  (let loop ((i 0) (tree (list 1)))
    (if (= i depth) tree (loop (+ i 1) (cons tree tree)))))
(test "equal? of long, circular and shared structures" '(#t #f #t #f #t #f)
      (list (equal? (circular-iota 20000) (circular-iota 20000))
            (equal? (circular-iota 20000) (circular-iota 20001))
            (equal? (shared-tree 100) (shared-tree 100))
            (equal? (shared-tree 100) (shared-tree 101))
            (equal? (iota 50000) (iota 50000))
            (equal? (iota 50000) (append (iota 49999) '(x)))))

;;; Moving a part of a vector within it, in either direction
(define (moved move! start end at)
  (let ((v (vector 0 1 2 3 4 5 6 7)))
    (move! v start end v at)
    (vector->list v)))
(test "overlapping subvector moves"
      '((2 3 4 5 4 5 6 7) (0 1 0 1 0 1 6 7) (4 5 4 5 4 5 6 7) (0 1 0 1 2 3 6 7))
      (list (moved subvector-move-left! 2 6 0)
            (moved subvector-move-left! 0 4 2)
            (moved subvector-move-right! 2 6 0)
            (moved subvector-move-right! 0 4 2)))
(test "symbol<? orders by code points" '(#t #f #f #t)
      (list (symbol<? 'abc 'abd) (symbol<? 'abc 'abc) (symbol<? 'b 'abc)
            (symbol<? 'z 'λ)))

;;; Variables defined in a body, in stack slots where nothing captures or
;;; assigns them and else in a frame
(define (body-values n)
  (define k (+ n 1))
  (define (square x) (* x x))
  (define j (square k))
  (list n k j))
(define (body-captured n)
  (define k (+ n 1))
  (define (get) k)
  (define j (* k 2))
  (list (get) j))
(define (body-assigned n)
  (define k n)
  (define j 1)
  (set! k (+ k j))
  (list k j))
(define (body-shadows n)
  (define m (let () (define n 10) (define k (+ n 1)) (* n k)))
  (define k (let loop ((i 0)) (define next (+ i 1)) (if (= i n) next (loop next))))
  (list n m k))
(define (body-mutual n)
  (define (even i) (if (= i 0) #t (odd (- i 1))))
  (define (odd i) (if (= i 0) #f (even (- i 1))))
  (define answer (even n))
  answer)
(define (body-closures n)
  (let loop ((i 0) (made '()))
    (define double (* i 2))
    (if (= i n)
        (map (lambda (f) (f)) made)
        (loop (+ i 1) (cons (lambda () (+ double i)) made)))))
(define-syntax define-twice
  (syntax-rules () ((_ a b e) (begin (define a e) (define b e)))))
(define (body-macro n)
  (define k 1)
  (define-twice a b (+ n k))
  (list a b k n))
(define (body-late n)
  (define k n)
  (set-car! (list 1) k)
  (define j (+ k 1))
  (list k j))
(define (body-parameter n)
  (define m n)
  (let ((n 5)) (define n 6) (list m n)))
(test "variables defined in a body"
      '((3 4 16) (4 8) (4 1) (3 110 4) #f (6 3 0) (4 4 1 3) (3 4) (3 6))
      (let again ((times 3))
        (let ((results
               (map (lambda (f) (f 3))
                    (list body-values body-captured body-assigned
                          body-shadows body-mutual body-closures
                          body-macro body-late body-parameter))))
          (if (= times 0) results (again (- times 1))))))
(define (body-early-a) (define a b) (define b 2) a)
(define (body-early-b) (define a (+ a 1)) a)
(define (body-early-c) (define (f) b) (define a (f)) (define b 2) a)
(define (body-early-d) (begin (define a b) (define b 2)) a)
(test "a variable read before its definition has run is unassigned"
      '("Unassigned variable: b" "Unassigned variable: a"
        "Unassigned variable: b" "Unassigned variable: b")
      (map (lambda (f)
             (call-with-current-continuation
               (lambda (k)
                 (with-exception-handler
                   (lambda (e) (k (condition/report-string e)))
                   f))))
           (list body-early-a body-early-b body-early-c body-early-d)))
(test "a body reentered by a continuation keeps what was defined" '(3 (2 1 0) 7)
      (let ((entry #f) (seen '()) (count 0))
        (define (body n)
          (define before (+ n 1))
          (define got (call-with-current-continuation
                        (lambda (k) (set! entry k) 0)))
          (define after (+ before got))
          (set! seen (cons got seen))
          (set! count (+ count 1))
          (if (< count 3) (entry count))
          (- after got before -7))
        (let ((result (body 4)))
          (list count seen result))))

;;; Source nested deeply: compiling it takes time in proportion, more or less,
;;; whatever each level closes over or assigns
(define (nested-source n innermost wrap)
  (let loop ((i 0) (source innermost))
    (if (= i n)
        (eval (list 'lambda '(x) source) system-global-environment)
        (loop (+ i 1) (wrap (symbol-append 'v (string->symbol (number->string i))) source)))))
(define (nested-call-all f n)
  (if (= n 0) f (nested-call-all (f n) (- n 1))))
(test "nested lambdas" 11
      (nested-call-all
       ((nested-source 150 '(+ x v0) (lambda (v source) `(lambda (,v) ,source))) 10)
       150))
(test "nested lets" '(11 11 21)
      ((nested-source 300 '(list v299 v0 (+ v0 v299 -1))
                      (lambda (v source) `(let ((,v (+ x 1))) ,source)))
       10))
(test "nested lets closed over" '(12 12)
      ((nested-source 150 '(list v149 v0)
                      (lambda (v source)
                        `(let ((,v x))
                           ((lambda (set) (set (+ x 2))) (lambda (new) (set! ,v new)))
                           ,source)))
       10))
(test "nested loops" 60
      (((nested-source 60 '(lambda (hit) (hit v0))
                       (lambda (v source)
                         `(let next ((,v 0)) (if (< ,v 1) (next (+ ,v 1)) ,source))))
        10)
       (lambda (v) (* 60 v))))
(newline)
(display "========================================")
(newline)
(display "Tests: ")
(display test-count)
(display ", Passed: ")
(display pass-count)
(display ", Failed: ")
(display fail-count)
(newline)

;;; ============================================================================
;;; Summary
;;; ============================================================================

(if (= fail-count 0)
    (begin
      (display "All tests passed!")
      (newline))
    (begin
      (display "SOME TESTS FAILED!")
      (newline)
      ;; Exit non-zero so the build actually fails, matching property_tests.scm
      ;; and stress_tests.scm. Without this, `make test` reported success on a
      ;; failing suite: its recipe took grep's exit status, and the pattern
      ;; matches the PASS lines that are always present.
      (exit 1)))
