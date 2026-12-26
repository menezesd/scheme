; R3RS Standard Library
; This file is loaded automatically on startup

;;; ============================================================================
;;; Let forms as macros
;;; ============================================================================

; Note: letrec is built-in with proper call/cc semantics
; (continuation restoration when reinvoking captured continuations)

; let - parallel binding (named let uses built-in letrec)
(define-syntax let
  (syntax-rules ()
    ((let ((var val) ...) body ...)
     ((lambda (var ...) body ...) val ...))
    ; Named let - the R7RS expansion: the inits are evaluated outside
    ; name's scope and passed straight to the loop procedure.  Binding the
    ; variables in an outer lambda first would cost an environment frame
    ; and a definition per variable whenever they cannot live in stack
    ; slots, all of it dead once the loop starts.
    ((let name ((var val) ...) body ...)
     ((letrec ((name (lambda (var ...) body ...))) name) val ...))))

; let* - sequential binding (uses lambda directly)
(define-syntax let*
  (syntax-rules ()
    ((let* () body ...)
     (let () body ...))  ; Use let for proper scoping of internal defines
    ((let* ((var val) . more-bindings) body ...)
     ((lambda (var)
        (let* more-bindings body ...))
      val))))

;;; ============================================================================
;;; MIT Scheme compatibility functions
;;; ============================================================================

;; string-search-forward: find first occurrence of pattern in text
;; Returns index or #f
(define (string-search-forward pattern text . args)
  (if (> (length args) 2)
      (error "string-search-forward: expected at most start and end"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length text)))
        (plen (string-length pattern))
        (tlen (string-length text)))
    (if (= plen 0)
        (%bad-range "string-search-forward" plen)
        (begin
          (%require-index-range "string-search-forward" start end tlen)
          (%string-search-range pattern text start end #f)))))

;; string-search-backward: find last occurrence of pattern in text
(define (string-search-backward pattern text . args)
  (if (> (length args) 2)
      (error "string-search-backward: expected at most start and end"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length text)))
        (plen (string-length pattern))
        (tlen (string-length text)))
    (if (= plen 0)
        (%bad-range "string-search-backward" plen)
        (begin
          (%require-index-range "string-search-backward" start end tlen)
          (%string-search-range pattern text start end #t)))))

;; MIT: hash-table-contains? is the current name for hash-table-exists?.
(define (hash-table-contains? table key)
  (hash-table-exists? table key))

;; MIT: split string at each delimiter character. With allow-runs? true,
;; adjacent delimiters count as one, so no empty strings are produced.
(define (burst-string string delim allow-runs?)
  (if (not (string? string))
      (error "burst-string: expected a string" string))
  (let ((delimiter? (cond ((char? delim) (lambda (c) (char=? c delim)))
                          ((char-set? delim) (lambda (c) (char-in-set? c delim)))
                          ((procedure? delim) delim)
                          (else (%wrong-type "burst-string" delim))))
        (n (string-length string)))
    (let loop ((i 0) (start 0) (parts '()))
      (define (add)
        (if (and allow-runs? (= start i))
            parts
            (cons (substring string start i) parts)))
      (cond ((= i n) (reverse (add)))
            ((delimiter? (string-ref string i))
             (loop (+ i 1) (+ i 1) (add)))
            (else (loop (+ i 1) start parts))))))

(define (string-search-all pattern text . args)
  (if (> (length args) 2)
      (error "string-search-all: expected at most start and end"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length text)))
        (plen (string-length pattern))
        (tlen (string-length text)))
    (if (= plen 0)
        (%bad-range "string-search-all" plen)
        (begin
          (%require-index-range "string-search-all" start end tlen)
          (%string-search-range pattern text start end 'all)))))

(define (substring? pattern text)
  (if (= (string-length pattern) 0)
      (begin (string-length text) #t)
      (not (not (string-search-forward pattern text)))))

(define (string-match-forward string1 string2)
  (let ((limit (min (string-length string1) (string-length string2))))
    (let loop ((i 0))
      (if (and (< i limit)
               (char=? (string-ref string1 i) (string-ref string2 i)))
          (loop (+ i 1))
          i))))

(define (string-match-backward string1 string2)
  (let ((len1 (string-length string1))
        (len2 (string-length string2)))
    (let loop ((i 0))
      (if (and (< i len1)
               (< i len2)
               (char=? (string-ref string1 (- len1 i 1))
                       (string-ref string2 (- len2 i 1))))
          (loop (+ i 1))
          i))))

(define (string-find-next-char string char . args)
  (if (> (length args) 2)
      (error "string-find-next-char: expected at most start and end"))
  (if (not (char? char))
      (error "string-find-next-char: expected a character"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        ; Strings cannot contain NUL, which cannot be used as a string
        ; search pattern either.
        (if (char=? char #\null)
            #f
            (%string-search-range (make-string 1 char) string start end #f)))))

(define (string-find-next-char-ci string char . args)
  (if (> (length args) 2)
      (error "string-find-next-char-ci: expected at most start and end"))
  (if (not (char? char))
      (error "string-find-next-char-ci: expected a character"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        (let loop ((i start))
          (cond ((>= i end) #f)
                ((char-ci=? (string-ref string i) char) i)
                (else (loop (+ i 1))))))))

(define (string-find-previous-char string char . args)
  (if (> (length args) 2)
      (error "string-find-previous-char: expected at most start and end"))
  (if (not (char? char))
      (error "string-find-previous-char: expected a character"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        (if (char=? char #\null)
            #f
            (%string-search-range (make-string 1 char) string start end #t)))))

(define (string-find-previous-char-ci string char . args)
  (if (> (length args) 2)
      (error "string-find-previous-char-ci: expected at most start and end"))
  (if (not (char? char))
      (error "string-find-previous-char-ci: expected a character"))
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        (let loop ((i (- end 1)))
          (cond ((< i start) #f)
                ((char-ci=? (string-ref string i) char) i)
                (else (loop (- i 1))))))))

(define (string-find-next-char-in-set string set . args)
  (if (> (length args) 2)
      (error "string-find-next-char-in-set: expected at most start and end"))
  (%require-char-set "string-find-next-char-in-set" set)
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        (let loop ((i start))
          (cond ((>= i end) #f)
                ((char-in-set? (string-ref string i) set) i)
                (else (loop (+ i 1))))))))

(define (string-find-previous-char-in-set string set . args)
  (if (> (length args) 2)
      (error "string-find-previous-char-in-set: expected at most start and end"))
  (%require-char-set "string-find-previous-char-in-set" set)
  (let ((start (if (pair? args) (car args) 0))
        (end (if (and (pair? args) (pair? (cdr args)))
                 (cadr args)
                 (string-length string))))
    (%require-index-range "string-slice" start end (string-length string))
    (begin
        (let loop ((i (- end 1)))
          (cond ((< i start) #f)
                ((char-in-set? (string-ref string i) set) i)
                (else (loop (- i 1))))))))

(define (%string-predicate-search who string predicate start end reverse? skip?)
  (if (not (procedure? predicate))
      (error (string-append who ": expected a predicate")))
  (%require-index-range who start end (string-length string))
  (let ((matches? (lambda (index)
                    (let ((result (predicate (string-ref string index))))
                      (if skip? (not result) result)))))
    (if reverse?
        (let loop ((index (- end 1)))
          (cond ((< index start) #f)
                ((matches? index) index)
                (else (loop (- index 1)))))
        (let loop ((index start))
          (cond ((>= index end) #f)
                ((matches? index) index)
                (else (loop (+ index 1))))))))

(define (string-index string predicate . args)
  (if (> (length args) 2)
      (error "string-index: expected at most start and end"))
  (%string-predicate-search
   "string-index" string predicate
   (if (pair? args) (car args) 0)
   (if (and (pair? args) (pair? (cdr args)))
       (cadr args)
       (string-length string))
   #f #f))

(define (string-index-right string predicate . args)
  (if (> (length args) 2)
      (error "string-index-right: expected at most start and end"))
  (%string-predicate-search
   "string-index-right" string predicate
   (if (pair? args) (car args) 0)
   (if (and (pair? args) (pair? (cdr args)))
       (cadr args)
       (string-length string))
   #t #f))

(define (string-skip string predicate . args)
  (if (> (length args) 2)
      (error "string-skip: expected at most start and end"))
  (%string-predicate-search
   "string-skip" string predicate
   (if (pair? args) (car args) 0)
   (if (and (pair? args) (pair? (cdr args)))
       (cadr args)
       (string-length string))
   #f #t))

(define (string-skip-right string predicate . args)
  (if (> (length args) 2)
      (error "string-skip-right: expected at most start and end"))
  (%string-predicate-search
   "string-skip-right" string predicate
   (if (pair? args) (car args) 0)
   (if (and (pair? args) (pair? (cdr args)))
       (cadr args)
       (string-length string))
   #t #t))

(define (string-take string count)
  (%require-nonnegative-integer "string-take" count)
  (if (> count (string-length string))
      (error "string-take: count exceeds string length"))
  (substring string 0 count))

(define (string-drop string count)
  (%require-nonnegative-integer "string-drop" count)
  (if (> count (string-length string))
      (error "string-drop: count exceeds string length"))
  (substring string count))

(define (string-take-right string count)
  (%require-nonnegative-integer "string-take-right" count)
  (let ((length (string-length string)))
    (if (> count length)
        (error "string-take-right: count exceeds string length"))
    (substring string (- length count) length)))

(define (string-drop-right string count)
  (%require-nonnegative-integer "string-drop-right" count)
  (let ((length (string-length string)))
    (if (> count length)
        (error "string-drop-right: count exceeds string length"))
    (substring string 0 (- length count))))

(define (%string-contains-range who string start end)
  (if (or (not (exact-nonnegative-integer? start))
          (not (exact-nonnegative-integer? end))
          (> start end)
          (> end (string-length string)))
      (error (string-append who ": invalid string range")))
  #t)

(define (%string-contains who text pattern args backward?)
  (let ((n (length args)))
    (if (not (or (= n 0) (= n 2) (= n 4)))
        (error (string-append who ": expected zero, two, or four range arguments")))
    (let ((start (if (= n 0) 0 (car args)))
          (end (if (= n 0) (string-length text) (cadr args)))
          (from (if (= n 4) (caddr args) 0))
          (to (if (= n 4) (cadddr args) (string-length pattern))))
      (%string-contains-range who text start end)
      (%string-contains-range who pattern from to)
      (if (= from to)
          (if backward? end start)
          (%string-search-range
           (if (= n 4) (substring pattern from to) pattern)
           text start end backward?)))))

(define (string-contains string1 string2 . args)
  (%string-contains "string-contains" string1 string2 args #f))

(define (string-contains-right string1 string2 . args)
  (%string-contains "string-contains-right" string1 string2 args #t))

(define (string-find-first-index proc string . strings)
  (let ((all (cons string strings))
        (limit (%sequence-limit string-length string strings)))
    (let loop ((i 0))
      (if (= i limit)
          #f
          (if (apply proc (map (lambda (s) (string-ref s i)) all))
              i
              (loop (+ i 1)))))))

(define (string-find-last-index proc string . strings)
  (let* ((all (cons string strings))
         (limit (apply min (map string-length all))))
    (let loop ((i (- limit 1)))
      (if (< i 0)
          #f
          (if (apply proc (map (lambda (s) (string-ref s i)) all))
              i
              (loop (- i 1)))))))

;;; ============================================================================
;;; Bitwise helpers (MIT Scheme compatibility)
;;; ============================================================================

(define (%require-bit-index who bit-num)
  (if (not (and (integer? bit-num)
                (exact? bit-num)
                (>= bit-num 0)))
      (error (string-append who
                            ": expected a non-negative exact integer bit position")))
  bit-num)

(define (%require-bit-integer who value)
  (if (not (and (integer? value) (exact? value)))
      (error (string-append who ": expected an exact integer")))
  value)

(define (bit bit-num)
  (arithmetic-shift 1 (%require-bit-index "bit" bit-num)))

(define (bits first-bit last-bit)
  (let* ((first (%require-bit-index "bits" first-bit))
         (last (%require-bit-index "bits" last-bit))
         (low (min first last))
         (high (max first last)))
    (arithmetic-shift (- (arithmetic-shift 1 (+ (- high low) 1)) 1)
                      low)))

(define (set-bit bit-num value)
  (bitwise-ior (%require-bit-integer "set-bit" value)
               (bit bit-num)))

(define (clear-bit bit-num value)
  (bitwise-and (%require-bit-integer "clear-bit" value)
               (bitwise-not (bit bit-num))))

(define (toggle-bit bit-num value)
  (bitwise-xor (%require-bit-integer "toggle-bit" value)
               (bit bit-num)))

(define (bit-set? bit-num val)
  (not (= 0 (bitwise-and (%require-bit-integer "bit-set?" val)
                         (bit bit-num)))))

(define (extract-bit bit-num value)
  (if (bit-set? bit-num (%require-bit-integer "extract-bit" value)) 1 0))

(define (bit-clear? bit-num value)
  (not (bit-set? bit-num (%require-bit-integer "bit-clear?" value))))

(define (first-set-bit value)
  (let ((value (%require-bit-integer "first-set-bit" value)))
    (if (= value 0)
        -1
        (let loop ((bit-num 0))
          (if (bit-set? bit-num value)
              bit-num
              (loop (+ bit-num 1)))))))

(define (integer-length value)
  (%integer-length (%require-bit-integer "integer-length" value)))

(define (bitwise-andc1 first second)
  (bitwise-and (bitwise-not (%require-bit-integer "bitwise-andc1" first))
               (%require-bit-integer "bitwise-andc1" second)))

(define (bitwise-andc2 first second)
  (bitwise-and (%require-bit-integer "bitwise-andc2" first)
               (bitwise-not (%require-bit-integer "bitwise-andc2" second))))

(define (bitwise-orc1 first second)
  (bitwise-ior (bitwise-not (%require-bit-integer "bitwise-orc1" first))
               (%require-bit-integer "bitwise-orc1" second)))

(define (bitwise-orc2 first second)
  (bitwise-ior (%require-bit-integer "bitwise-orc2" first)
               (bitwise-not (%require-bit-integer "bitwise-orc2" second))))

(define (bitwise-nand first second)
  (bitwise-not
   (bitwise-and (%require-bit-integer "bitwise-nand" first)
                (%require-bit-integer "bitwise-nand" second))))

(define (bitwise-nor first second)
  (bitwise-not
   (bitwise-ior (%require-bit-integer "bitwise-nor" first)
                (%require-bit-integer "bitwise-nor" second))))

(define (bitwise-eqv . values)
  (if (null? values)
      -1
      (bitwise-not (apply bitwise-xor
                         (map (lambda (value)
                                (%require-bit-integer "bitwise-eqv" value))
                              values)))))

(define (shift-left value amount)
  (arithmetic-shift (%require-bit-integer "shift-left" value)
                    (%require-bit-index "shift-left" amount)))

(define (shift-right value amount)
  (arithmetic-shift (%require-bit-integer "shift-right" value)
                    (- (%require-bit-index "shift-right" amount))))

(define (bit-mask size position)
  (let ((size (%require-bit-index "bit-mask" size))
        (position (%require-bit-index "bit-mask" position)))
    (if (= size 0)
        0
        (arithmetic-shift (- (arithmetic-shift 1 size) 1) position))))

(define (bit-antimask size position)
  (bitwise-not (bit-mask size position)))

;; MIT Scheme compatibility aliases
; MIT: an inexact positive limit gives a real in [0, limit).
(define (random limit . state)
  (if (and (real? limit) (inexact? limit) (> limit 0))
      (* limit (random-real))
      (random-integer limit)))

(define (hash-table-empty? table)
  (= (hash-table-size table) 0))

;; R7RS binary I/O

;; Bytevector ports are records of these two types, so they are disjoint from
;; vectors and every other type, and only this file can make or change one.
;; The C port setters recognize them through the registration.
(define %binary-input-port-type
  (%make-record-type 'binary-input-port '(open? bytevector position end)
                     '(sealed)))
(define %binary-output-port-type
  (%make-record-type 'binary-output-port '(open? chunks) '(sealed)))
(%register-builtin-record-type! 'binary-input-port %binary-input-port-type)
(%register-builtin-record-type! 'binary-output-port %binary-output-port-type)

(define (bytevector-input-port? x)
  (%record-of? x %binary-input-port-type))
(define (bytevector-output-port? x)
  (%record-of? x %binary-output-port-type))
(define (bytevector-input-port-open? x)
  (and (bytevector-input-port? x)
       (%record-ref x %binary-input-port-type 0 'input-port-open?)))
(define (bytevector-output-port-open? x)
  (and (bytevector-output-port? x)
       (%record-ref x %binary-output-port-type 0 'output-port-open?)))
(define (%bvin-bytevector port)
  (%record-ref port %binary-input-port-type 1 'binary-input-port))
(define (%bvin-position port)
  (%record-ref port %binary-input-port-type 2 'binary-input-port))
(define (%bvin-end port)
  (%record-ref port %binary-input-port-type 3 'binary-input-port))
(define (%bvin-set-position! port position)
  (%record-set! port %binary-input-port-type 2 position 'binary-input-port))
(define (%bvout-chunks port)
  (%record-ref port %binary-output-port-type 1 'binary-output-port))
(define (%bvout-add-chunk! port chunk)
  (%record-set! port %binary-output-port-type 1
                (cons chunk (%bvout-chunks port)) 'binary-output-port))

; MIT's report of a call with the wrong number of arguments, for procedures
; that count their own optional arguments: "The procedure #[compound-
; procedure 12 newline] has been called with 3 arguments; it requires
; between 0 and 1 arguments." max #f means no upper bound.
(define (%arity-error procedure argc min max)
  (error (string-append
          "The procedure " (write-to-string procedure)
          " has been called with " (number->string argc)
          (if (= argc 1) " argument" " arguments")
          "; it requires "
          (cond ((eqv? min max)
                 (string-append "exactly " (number->string min)
                                (if (= min 1) " argument" " arguments")))
                ((not max)
                 (string-append "at least " (number->string min)
                                (if (= min 1) " argument" " arguments")))
                (else
                 (string-append "between " (number->string min) " and "
                                (number->string max) " arguments")))
          ".")))

(define (write-u8 byte . opt-port)
  (if (> (length opt-port) 1)
      (%arity-error write-u8 (+ 1 (length opt-port)) 1 2))
  (if (or (not (exact-integer? byte)) (< byte 0) (> byte 255))
      (%wrong-type "write-u8" byte))
  (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
    (cond
      ((bytevector-output-port-open? port)
       (%bvout-add-chunk! port (bytevector byte)))
      ((bytevector-output-port? port)
       (error "write-u8: port is closed"))
      ((binary-port? port)
       (%write-u8-file byte port))
      (else
       (error "write-u8: not a binary output port")))))

(define (read-u8 . opt-port)
  (if (> (length opt-port) 1)
      (%arity-error read-u8 (length opt-port) 0 1))
  (let ((port (if (pair? opt-port) (car opt-port) (current-input-port))))
    (cond
      ((bytevector-input-port-open? port)
       (let ((pos (%bvin-position port)))
         (if (>= pos (%bvin-end port))
             (eof-object)
             (begin
               (%bvin-set-position! port (+ pos 1))
               (bytevector-u8-ref (%bvin-bytevector port) pos)))))
      ((bytevector-input-port? port)
       (error "read-u8: port is closed"))
      ((binary-port? port)
       (%read-u8-file port))
      (else
       (error "read-u8: not a binary input port")))))

;; The C output primitives, before the wrappers below replace them. Error
;; reporting writes with these: unlike the wrappers, they look up no global
;; (length, car, pair?, current-output-port, ...) that a user might rebind.
(define %primitive-display display)
(define %primitive-write write)
(define %primitive-write-char write-char)
(define %primitive-newline newline)
(define %primitive-fresh-line fresh-line)

;; The C text-output primitives understand file and string ports.  Bytevector
;; ports are stdlib records, so route implicit and explicit
;; bytevector output through the binary wrappers after rendering objects into
;; a temporary string port.
(let ((primitive-display display)
      (primitive-write write)
      (primitive-write-shared write-shared)
      (primitive-write-simple write-simple)
      (primitive-write-char write-char)
      (primitive-newline newline)
      (primitive-fresh-line fresh-line))
  (define (write-byte-to-bytevector-port byte port)
    (if (bytevector-output-port-open? port)
        (%bvout-add-chunk! port (bytevector byte))
        (error "write-u8: port is closed")))
  (define (write-text-to-bytevector-port string port)
    (if (not (bytevector-output-port-open? port))
        (error "write-u8: port is closed"))
    (let ((end (string-length string)))
      (if (> end 0)
          (begin
            ;; Retain the single-byte chunks returned by later write-u8 calls.
            (let ((bytes (string->utf8 string 0 end)))
              (%record-set! port %binary-output-port-type 1
                            (%bytevector-prepend-chunks bytes (%bvout-chunks port))
                            'binary-output-port))))))
  (define (render-object-to-bytevector-port writer object port)
    (let ((temporary (open-output-string)))
      (writer object temporary)
      (write-text-to-bytevector-port (get-output-string temporary) port)))
  (set! display
    ; Named by the letrec, so it prints by its name.
    (letrec ((display
              (lambda (object . opt-port)
                (if (> (length opt-port) 1)
                    (%arity-error display (+ 1 (length opt-port)) 1 2))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (cond ((not (bytevector-output-port? port))
                         (primitive-display object port))
                        ((string? object)
                         (write-text-to-bytevector-port object port))
                        (else
                         (render-object-to-bytevector-port primitive-display object port)))))))
      display))
  (set! write
    ; Named by the letrec, so it prints by its name.
    (letrec ((write
              (lambda (object . opt-port)
                (if (> (length opt-port) 1)
                    (%arity-error write (+ 1 (length opt-port)) 1 2))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (render-object-to-bytevector-port primitive-write object port)
                      (primitive-write object port))))))
      write))
  (set! write-shared
    ; Named by the letrec, so it prints by its name.
    (letrec ((write-shared
              (lambda (object . opt-port)
                (if (> (length opt-port) 1)
                    (%arity-error write-shared (+ 1 (length opt-port)) 1 2))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (render-object-to-bytevector-port primitive-write-shared object port)
                      (primitive-write-shared object port))))))
      write-shared))
  (set! write-simple
    ; Named by the letrec, so it prints by its name.
    (letrec ((write-simple
              (lambda (object . opt-port)
                (if (> (length opt-port) 1)
                    (%arity-error write-simple (+ 1 (length opt-port)) 1 2))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (render-object-to-bytevector-port primitive-write-simple object port)
                      (primitive-write-simple object port))))))
      write-simple))
  (set! write-char
    ; Named by the letrec, so it prints by its name.
    (letrec ((write-char
              (lambda (char . opt-port)
                (if (> (length opt-port) 1)
                    (%arity-error write-char (+ 1 (length opt-port)) 1 2))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (let ((code (if (char? char) (char->integer char) 0)))
                        (if (< 0 code 128)
                            (write-byte-to-bytevector-port code port)
                            (write-text-to-bytevector-port (string char) port)))
                      (primitive-write-char char port))))))
      write-char))
  (set! newline
    ; Named by the letrec, so it prints by its name.
    (letrec ((newline
              (lambda opt-port
                (if (> (length opt-port) 1)
                    (%arity-error newline (length opt-port) 0 1))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (write-byte-to-bytevector-port 10 port)
                      (primitive-newline port))))))
      newline))
  ; The newest non-empty chunk holds the last byte written.
  (define (bytevector-port-mid-line? port)
    (let loop ((chunks (%bvout-chunks port)))
      (cond ((null? chunks) #f)
            ((= (bytevector-length (car chunks)) 0) (loop (cdr chunks)))
            (else (not (= (bytevector-u8-ref (car chunks)
                                             (- (bytevector-length (car chunks)) 1))
                          10))))))
  (set! fresh-line
    ; Named by the letrec, so it prints by its name.
    (letrec ((fresh-line
              (lambda opt-port
                (if (> (length opt-port) 1)
                    (%arity-error fresh-line (length opt-port) 0 1))
                (let ((port (if (pair? opt-port) (car opt-port) (current-output-port))))
                  (if (bytevector-output-port? port)
                      (if (bytevector-port-mid-line? port)
                          (write-byte-to-bytevector-port 10 port))
                      (primitive-fresh-line port))))))
      fresh-line)))

;;; ============================================================================
;;; Binary I/O helpers
;;; ============================================================================

(define (call-with-binary-input-file filename proc)
  (let ((port (open-binary-input-file filename)))
    (call-with-port port proc)))

(define (call-with-binary-output-file filename proc)
  (let ((port (open-binary-output-file filename)))
    (call-with-port port proc)))

;;; ============================================================================
;;; Bytevector ports (in-memory I/O using bytevectors)
;;; ============================================================================

;; A bytevector output port collects the chunks written to it, newest first.
(define (open-output-bytevector)
  (%make-record %binary-output-port-type #f #t '()))

(define (get-output-bytevector port)
  (if (bytevector-output-port? port)
      (%bytevector-collect-chunks (%bvout-chunks port))
      (error "get-output-bytevector: not an output bytevector port")))

;; A bytevector input port reads the half-open range [position, end) of the
;; original bytevector, not a copied slice: MIT's bytevector input ports
;; observe mutations to the source after the port is opened.
(define (open-input-bytevector bv . args)
  (if (not (bytevector? bv))
      (error "open-input-bytevector: expected a bytevector"))
  (if (> (length args) 2)
      (error "open-input-bytevector: too many arguments"))
  (let* ((start (if (pair? args) (car args) 0))
         (rest (if (pair? args) (cdr args) '()))
         (end (if (pair? rest)
                  (car rest)
                  (bytevector-length bv))))
    (%require-nonnegative-integer "open-input-bytevector" start)
    (%require-nonnegative-integer "open-input-bytevector" end)
    (if (or (> start end) (> end (bytevector-length bv)))
        (error "open-input-bytevector: invalid bytevector range"))
    (%make-record %binary-input-port-type #f #t bv start end)))

(define (call-with-output-bytevector proc)
  (let ((port (open-output-bytevector)))
    (proc port)
    (get-output-bytevector port)))

;; write-bytevector: write all or part of a bytevector to a port
(define primitive-write-bytevector write-bytevector)

(define (write-bytevector bv . args)
  (if (> (length args) 3)
      (error "write-bytevector: too many arguments"))
  (let* ((port (if (pair? args) (car args) (current-output-port)))
         (rest (if (pair? args) (cdr args) '()))
         (start (if (pair? rest) (car rest) 0))
         (rest2 (if (pair? rest) (cdr rest) '()))
         (end (if (pair? rest2) (car rest2) (bytevector-length bv))))
    (cond
      ((bytevector-output-port-open? port)
       (%require-index-range "write-bytevector" start end
                             (bytevector-length bv))
       (%bvout-add-chunk! port (bytevector-copy bv start end)))
      ((bytevector-output-port? port)
       (error "write-bytevector: port is closed"))
      (else
       (primitive-write-bytevector bv port start end)))))

;; Wrap read-bytevector to support bytevector input ports
(let ((prim-read-bytevector read-bytevector))
  (set! read-bytevector
    (lambda (k . args)
     (%require-nonnegative-integer "read-bytevector" k)
     (if (> (length args) 1)
         (error "read-bytevector: too many arguments"))
     (let ((port (if (pair? args) (car args) (current-input-port))))
      (cond
        ((bytevector-input-port-open? port)
         (if (= k 0)
             (bytevector)
             (let* ((pos (%bvin-position port))
                    (available (- (%bvin-end port) pos)))
               (if (<= available 0)
                   (eof-object)
                   (let* ((next (+ pos (min k available)))
                          (result (bytevector-copy (%bvin-bytevector port)
                                                   pos next)))
                     (%bvin-set-position! port next)
                     result)))))
        ((bytevector-input-port? port)
         (error "read-bytevector: port is closed"))
        (else
         (prim-read-bytevector k port)))))))

;; Wrap read-bytevector! to support bytevector input ports.
(let ((prim-read-bytevector! read-bytevector!))
  (set! read-bytevector!
    (lambda (target . args)
      (bytevector-length target)        ; bytevector-length's type error for it
      (if (> (length args) 3)
          (error "read-bytevector!: too many arguments"))
      (let* ((port (if (pair? args) (car args) (current-input-port)))
             (rest (if (pair? args) (cdr args) '()))
             (start (if (pair? rest) (car rest) 0))
             (rest2 (if (pair? rest) (cdr rest) '()))
             (end (if (pair? rest2) (car rest2)
                      (bytevector-length target))))
        (%require-index-range "read-bytevector!" start end
                              (bytevector-length target))
        (cond
          ((bytevector-input-port-open? port)
           (let ((count (- end start)))
             (if (= count 0)
                 0
                 (let* ((pos (%bvin-position port))
                        (available (- (%bvin-end port) pos)))
                   (if (<= available 0)
                       (eof-object)
                       (let* ((n (min count available))
                              (next (+ pos n)))
                         (bytevector-copy! target start (%bvin-bytevector port)
                                           pos next)
                         (%bvin-set-position! port next)
                         n))))))
          ((bytevector-input-port? port)
           (error "read-bytevector!: port is closed"))
          (else
           (prim-read-bytevector! target port start end)))))))

;; peek-u8/u8-ready? are C primitives that only understand real ports;
;; wrap them the same way read-u8/read-bytevector are wrapped above so
;; they also accept bytevector input ports.
(let ((primitive-peek-u8 peek-u8)
      (primitive-u8-ready? u8-ready?))
  (set! peek-u8
    ; Named by the letrec, so it prints by its name.
    (letrec ((peek-u8
              (lambda opt-port
                (if (> (length opt-port) 1)
                    (%arity-error peek-u8 (length opt-port) 0 1))
                (let ((port (if (pair? opt-port) (car opt-port) (current-input-port))))
                  (cond
                    ((bytevector-input-port-open? port)
                     (let ((pos (%bvin-position port)))
                       (if (>= pos (%bvin-end port))
                           (eof-object)
                           (bytevector-u8-ref (%bvin-bytevector port) pos))))
                    ((bytevector-input-port? port)
                     (error "peek-u8: port is closed"))
                    ((not (binary-port? port))
                     (error "peek-u8: not a binary input port"))
                    (else
                     (primitive-peek-u8 port)))))))
      peek-u8))
  (set! u8-ready?
    ; Named by the letrec, so it prints by its name.
    (letrec ((u8-ready?
              (lambda opt-port
                (if (> (length opt-port) 1)
                    (%arity-error u8-ready? (length opt-port) 0 1))
                (let ((port (if (pair? opt-port) (car opt-port) (current-input-port))))
                  (cond
                    ((bytevector-input-port-open? port) #t)
                    ((bytevector-input-port? port)
                     (error "u8-ready?: port is closed"))
                    ((not (binary-port? port))
                     (error "u8-ready?: not a binary input port"))
                    (else
                     (primitive-u8-ready? port)))))))
      u8-ready?)))

(let ((primitive-input-port? input-port?)
      (primitive-output-port? output-port?)
      (primitive-input-port-open? input-port-open?)
      (primitive-output-port-open? output-port-open?)
      (primitive-textual-port? textual-port?)
      (primitive-binary-port? binary-port?)
      (primitive-close-input-port close-input-port)
      (primitive-close-output-port close-output-port)
      (primitive-flush-output-port flush-output-port))
  (set! input-port?
    (lambda (obj)
      (or (bytevector-input-port? obj)
          (primitive-input-port? obj))))
  (set! output-port?
    (lambda (obj)
      (or (bytevector-output-port? obj)
          (primitive-output-port? obj))))
  (set! input-port-open?
    (lambda (obj)
      (if (bytevector-input-port? obj)
          (bytevector-input-port-open? obj)
          (primitive-input-port-open? obj))))
  (set! output-port-open?
    (lambda (obj)
      (if (bytevector-output-port? obj)
          (bytevector-output-port-open? obj)
          (primitive-output-port-open? obj))))
  (set! flush-output-port
    ; Named by the letrec, so it prints by its name.
    (letrec ((flush-output-port
              (lambda opt-port
                (if (> (length opt-port) 1)
                    (%arity-error flush-output-port (length opt-port) 0 1))
                (let ((port (if (pair? opt-port)
                                (car opt-port)
                                (current-output-port))))
                  (cond
                    ((bytevector-output-port-open? port) (if #f #f))
                    ((bytevector-output-port? port)
                     (error "flush-output-port: port is closed"))
                    (else
                     (apply primitive-flush-output-port opt-port)))))))
      flush-output-port))
  (set! textual-port?
    (lambda (obj)
      (and (not (or (bytevector-input-port? obj)
                    (bytevector-output-port? obj)))
           (primitive-textual-port? obj))))
  (set! binary-port?
    (lambda (obj)
      (or (bytevector-input-port? obj)
          (bytevector-output-port? obj)
          (primitive-binary-port? obj))))
  (set! close-input-port
    (lambda (port)
      (if (bytevector-input-port-open? port)
          (%record-set! port %binary-input-port-type 0 #f 'close-input-port)
          (if (bytevector-input-port? port)
              #f
              (primitive-close-input-port port)))))
  (set! close-output-port
    (lambda (port)
      (if (bytevector-output-port-open? port)
          (%record-set! port %binary-output-port-type 0 #f 'close-output-port)
          (if (bytevector-output-port? port)
              #f
              (primitive-close-output-port port))))))

;;; ============================================================================
;;; When/Unless macros (R7RS)
;;; ============================================================================

(define-syntax when
  (syntax-rules ()
    ((when test body ...)
     (if test (begin body ...)))))

(define-syntax unless
  (syntax-rules ()
    ((unless test body ...)
     (if (not test) (begin body ...)))))

;;; ============================================================================
;;; Guard (R7RS exception handling)
;;; ============================================================================

(define primitive-error error)

;; Error objects are records of this type (MIT calls them conditions, and
;; prints one as #[condition 12 simple-error]). kind is error, file or read;
;; the C runtime builds them too (make_error_object_c), so the field order is
;; fixed.
(define %condition-type
  (%make-record-type 'condition '(kind message irritants) '(sealed)))
(%register-builtin-record-type! 'condition %condition-type)

(define (make-error-object kind message irritants)
  (%make-record %condition-type #f kind message irritants))

(define (error-object? obj)
  (%record-of? obj %condition-type))

(define (%error-object-kind obj)
  (%record-ref obj %condition-type 0 'error-object-kind))

(define (error-object-message obj)
  (if (error-object? obj)
      (%record-ref obj %condition-type 1 'error-object-message)
      (primitive-error "error-object-message: not an error object")))

(define (error-object-irritants obj)
  (if (error-object? obj)
      (%record-ref obj %condition-type 2 'error-object-irritants)
      (primitive-error "error-object-irritants: not an error object")))

(define (read-error? obj)
  (and (error-object? obj) (eq? (%error-object-kind obj) 'read)))

(define (file-error? obj)
  (and (error-object? obj) (eq? (%error-object-kind obj) 'file)))

;; MIT's report of a condition: the message, then each irritant as write
;; shows it. make-error-object takes any irritants object; one that is not a
;; list is written as a whole.
;; Validate keyword constructor arguments before evaluating slot defaults.
(define (%structure-keyword-arguments fields args)
  (let loop ((args args) (result '()))
    (cond ((null? args) result)
          ((or (not (pair? args)) (not (pair? (cdr args))))
           (error "define-structure: keyword without a value"))
          ((not (memq (car args) fields))
           (error "define-structure: unknown constructor keyword" (car args)))
          ((assq (car args) result)
           (error "define-structure: duplicate constructor keyword" (car args)))
          (else (loop (cddr args) (cons (cons (car args) (cadr args)) result))))))

;; MIT structure constructors may select and reorder slots.
(define-syntax define-structure
  (er-macro-transformer
   (lambda (form rename compare)
     (let* ((spec (cadr form))
            (name (if (pair? spec) (car spec) spec))
            (options (if (pair? spec) (cdr spec) '()))
            (descriptions (cddr form))
            (fields (map (lambda (f) (if (pair? f) (car f) f)) descriptions))
            (default-names (map (lambda (f) (gensym)) fields))
            (default-bindings (map cons fields default-names))
            (text (symbol->string name))
            (join (lambda parts (string->symbol (apply string-append parts))))
            (internal (rename 'structure-constructor))
            (option-value (lambda (value)
                            (cond ((memq value '(false nil)) #f)
                                  ((memq value '(true t)) #t)
                                  (else value))))
            (option-name
              (lambda (key default)
                (let ((matches (filter (lambda (o) (eq? (if (pair? o) (car o) o) key)) options)))
                  (if (> (length matches) 1)
                      (error "define-structure: duplicate option" key))
                  (if (null? matches) default
                      (let* ((option (car matches))
                             (args (if (pair? option) (cdr option) '())))
                        (if (or (not (list? args)) (> (length args) 1)
                                (and (pair? args) (option-value (car args))
                                     (not (symbol? (option-value (car args))))))
                            (error "define-structure: invalid option" option))
                        (if (null? args) default (option-value (car args))))))))
            (descriptor-options (filter (lambda (o) (eq? (if (pair? o) (car o) o) 'type-descriptor)) options))
            (descriptor (if (null? descriptor-options) name
                            (or (option-name 'type-descriptor #f)
                                (error "define-structure: type-descriptor requires a name"))))
            (conc-name (option-name 'conc-name (join text "-")))
            (accessor-name (lambda (field)
                             (join (if conc-name (symbol->string conc-name) "")
                                   (symbol->string field))))
            (predicate-name (option-name 'predicate (join text "?")))
            (predicate (or predicate-name (gensym)))
            (copier-option (filter (lambda (o) (eq? (if (pair? o) (car o) o) 'copier)) options))
            (copier (if (null? copier-option) #f (option-name 'copier (join "copy-" text))))
            (copy-arg (gensym))
            (read-only?
              (lambda (description)
                (if (not (pair? description)) #f
                    (begin
                      (if (or (not (list? description)) (null? (cdr description)))
                          (error "define-structure: invalid slot description" description))
                      (let loop ((opts (cddr description)) (read-only #f))
                        (cond ((null? opts) read-only)
                              ((null? (cdr opts))
                               (error "define-structure: missing slot option value" description))
                              ((eq? (car opts) 'read-only)
                               (let ((value (cadr opts)))
                                 (loop (cddr opts)
                                       (not (or (eq? value #f) (eq? value 'false)
                                                (eq? value 'nil))))))
                              ((eq? (car opts) 'type)
                               (loop (cddr opts) read-only))
                              (else (error "define-structure: unknown slot option" (car opts)))))))))
            (constructors (filter (lambda (o) (eq? (if (pair? o) (car o) o) 'constructor)) options))
            (keyword-constructors (filter (lambda (o) (eq? (if (pair? o) (car o) o) 'keyword-constructor)) options))
            (constructors (if (and (null? constructors) (null? keyword-constructors))
                              (list 'constructor) constructors)))
       (for-each
        (lambda (option)
          (let ((key (if (pair? option) (car option) option)))
            (if (not (memq key '(constructor keyword-constructor predicate copier
                                 type-descriptor conc-name)))
                (error "define-structure: unsupported structure option" key))))
        options)
       ;; Multiple constructor options are allowed, but they must not
       ;; install different procedures under the same name.
       (let loop ((remaining (append constructors keyword-constructors)) (seen '()))
         (if (pair? remaining)
             (let* ((option (car remaining))
                    (args (if (pair? option) (cdr option) '()))
                    (cname (if (null? args) (join "make-" text)
                               (option-value (car args)))))
               (if (and cname (memq cname seen))
                   (error "define-structure: duplicate constructor name" cname))
               (loop (cdr remaining) (if cname (cons cname seen) seen)))))
       `(,(rename 'begin)
          (,(rename 'define-record-type) ,descriptor
            (,internal ,@fields)
            ,predicate
            ,@(map (lambda (f description)
                     (let ((accessor (accessor-name f)))
                       (if (read-only? description)
                           (list f accessor)
                           (list f accessor
                                 (join "set-" (symbol->string accessor) "!")))))
                   fields descriptions))
          ,@(if (null? descriptor-options)
                (list `(,(rename 'define) ,(join "rtd:" text) ,descriptor))
                '())
          ,@(map (lambda (default-name description)
                   `(,(rename 'define) (,default-name)
                      ,(if (pair? description) (cadr description) #f)))
                 default-names descriptions)
          ,@(if copier
                (list `(,(rename 'define) (,copier ,copy-arg)
                         (,(rename 'if) (,predicate ,copy-arg)
                           (,internal ,@(map (lambda (f)
                                               `(,(accessor-name f) ,copy-arg))
                                             fields))
                           (,(rename 'error) "define-structure: invalid object for copier" ,copy-arg))))
                '())
          ,@(map
             (lambda (option)
               (let* ((args (if (pair? option) (cdr option) '()))
                      (cname (if (null? args) (join "make-" text) (option-value (car args))))
                      (actuals (gensym))
                      (table (gensym)))
                 (if (or (not (list? args)) (> (length args) 1)
                         (not (symbol? cname)))
                     (error "define-structure: invalid keyword constructor" option))
                 `(,(rename 'define) (,cname . ,actuals)
                    (,(rename 'let*)
                      ((,table (,(rename '%structure-keyword-arguments) ',fields ,actuals))
                       ,@(map (lambda (field default-name)
                                (let ((entry (gensym)))
                                  `(,field (,(rename 'let) ((,entry (,(rename 'assq) ',field ,table)))
                                             (,(rename 'if) ,entry (,(rename 'cdr) ,entry)
                                               (,default-name))))))
                              fields default-names))
                      (,internal ,@fields)))))
             keyword-constructors)
          ,@(map
             (lambda (option)
               (let* ((args (if (pair? option) (cdr option) '()))
                      (cname (if (null? args) (join "make-" text) (option-value (car args))))
                      (params (if (or (null? args) (null? (cdr args))) fields (cadr args)))
                      (optional-marker '#!optional)
                      (rest-marker '#!rest)
                      (rest-name (gensym)))
                 (if (or (> (length args) 2)
                         (and (not cname) (pair? (cdr args)))
                         (and cname (not (symbol? cname))))
                     (error "define-structure: invalid constructor option" option))
                 (let split ((remaining params) (required '()) (optional '())
                             (optional? #f) (seen '()) (rest-field #f))
                   (cond
                    ((symbol? remaining)
                     (split (list rest-marker remaining) required optional
                            optional? seen rest-field))
                    ((null? remaining)
                     (let* ((required (reverse required))
                            (optional (reverse optional))
                            (default-for
                              (lambda (field)
                                (list (cdr (assq field default-bindings)))))
                            (omitted (filter (lambda (field) (not (memq field seen))) fields))
                            (temporaries (map (lambda (field) (cons field (gensym))) omitted))
                            (values (map (lambda (field)
                                           (if (memq field seen) field
                                               (cdr (assq field temporaries)))) fields))
                            (body (if (null? omitted)
                                      `(,internal ,@values)
                                      `(,(rename 'let*)
                                         ,(map (lambda (field)
                                                 (list (cdr (assq field temporaries))
                                                       (default-for field)))
                                               (reverse omitted))
                                         (,internal ,@values)))))
                       (if (not cname)
                           `(,(rename 'begin))
                           (if (and (not optional?) (not rest-field))
                               `(,(rename 'define) (,cname ,@required) ,body)
                               `(,(rename 'define) (,cname ,@required . ,rest-name)
                                  (,(rename 'if) ,(if rest-field #f
                                                      `(,(rename '>) (,(rename 'length) ,rest-name) ,(length optional)))
                                    (,(rename 'error) "define-structure: too many constructor arguments" ',cname)
                                    (,(rename 'let*)
                                    ,(append
                                      (apply append
                                            (map (lambda (field)
                                                   `((,field (,(rename 'if)
                                                               (,(rename 'pair?) ,rest-name)
                                                               (,(rename 'car) ,rest-name)
                                                               ,(default-for field)))
                                                     (,rest-name (,(rename 'if)
                                                                  (,(rename 'pair?) ,rest-name)
                                                                  (,(rename 'cdr) ,rest-name)
                                                                  ,rest-name))))
                                                 optional))
                                      (if rest-field (list (list rest-field rest-name)) '()))
                                      ,body)))))))
                    ((not (pair? remaining))
                     (error "define-structure: invalid constructor formals" params))
                    ((eq? (car remaining) rest-marker)
                     (if (or rest-field (not (pair? (cdr remaining)))
                             (not (null? (cddr remaining)))
                             (not (symbol? (cadr remaining)))
                             (not (memq (cadr remaining) fields))
                             (memq (cadr remaining) seen))
                         (error "define-structure: invalid rest field" remaining)
                         (split '() required optional optional?
                                (cons (cadr remaining) seen) (cadr remaining))))
                    ((eq? (car remaining) optional-marker)
                     (if optional?
                         (error "define-structure: duplicate optional marker" option)
                         (split (cdr remaining) required optional #t seen rest-field)))
                    ((or (not (symbol? (car remaining)))
                         (not (memq (car remaining) fields))
                         (memq (car remaining) seen))
                     (error "define-structure: invalid constructor field" (car remaining)))
                    (else
                     (let ((field (car remaining)))
                       (split (cdr remaining)
                              (if optional? required (cons field required))
                              (if optional? (cons field optional) optional)
                              optional? (cons field seen) rest-field)))))))
             constructors)
          ;; The form's value is the name MIT's expansion defines last: the
          ;; copier, else the predicate, else the last modifier or accessor,
          ;; else the type descriptor.
          (,(rename 'quote)
           ,(or copier
                predicate-name
                (let loop ((fs fields) (ds descriptions) (last #f))
                  (cond ((null? fs) last)
                        ((read-only? (car ds)) (loop (cdr fs) (cdr ds) last))
                        (else
                         (loop (cdr fs) (cdr ds)
                               (join "set-" (symbol->string (accessor-name (car fs)))
                                     "!")))))
                (and (pair? fields) (accessor-name (car (last-pair fields))))
                (if (null? descriptor-options) (join "rtd:" text) descriptor))))))))

;; MIT names for the two top-level environments. The standard library is
;; loaded into system-global-environment; while it loads, that is what
;; interaction-environment returns. Once it has loaded, main.c makes the user
;; environment, a child of this one where the REPL and script files run, and
;; rebinds user-initial-environment to it - and system-global-environment to
;; the same frame reached through a link of its own, so that code evaluated
;; there, like user code, does not share the library's integrated
;; primitives (env.h).
(define system-global-environment (interaction-environment))
(define user-initial-environment system-global-environment)

;; MIT: an escape-only continuation. call/cc is a superset.
(define (call-with-escape-continuation receiver)
  (call-with-current-continuation receiver))

;; MIT: report a warning and continue.
(define (warn message . irritants)
  (let ((port (current-error-port)))
    (write-string ";Warning: " port)
    (display message port)
    (for-each (lambda (irritant) (write-char #\space port) (write irritant port))
              irritants)
    (newline port)))

(define (condition? object)
  (error-object? object))

;; MIT's error-irritant/noise: an irritant that the report displays as it
;; is, with no space before it, instead of writing it.
(define %noise-type
  (%make-record-type 'error-irritant/noise '(value) '(sealed)))

(define (error-irritant/noise value)
  (%make-record %noise-type #f value))

(define (%error-irritant/noise? object)
  (%record-of? object %noise-type))

;; MIT's report of an error's message and irritants: a string message is
;; displayed, any other message written after a space; each irritant is
;; written after a space (a noise irritant displayed, with no space).
;; The report runs when something has gone wrong, so the procedures it uses
;; are captured as it is defined: rebinding a standard name (say
;; (set! list? 5)) cannot break the reporting of errors. It writes with the
;; C output primitives, which use no global at all; only a bytevector port,
;; which they do not understand, goes through the stdlib's wrappers.
(define format-error-message
  (let ((wrapped-display display) (wrapped-write write)
        (wrapped-write-char write-char)
        (raw-display %primitive-display) (raw-write %primitive-write)
        (raw-write-char %primitive-write-char)
        (string? string?) (pair? pair?) (null? null?) (car car) (cdr cdr)
        (list? list?) (record-of? %record-of?) (record-ref %record-ref)
        (noise-type %noise-type) (bytevector-port-type %binary-output-port-type))
    (define (display object port)
      (if (record-of? port bytevector-port-type)
          (wrapped-display object port)
          (raw-display object port)))
    (define (write object port)
      (if (record-of? port bytevector-port-type)
          (wrapped-write object port)
          (raw-write object port)))
    (define (write-char char port)
      (if (record-of? port bytevector-port-type)
          (wrapped-write-char char port)
          (raw-write-char char port)))
    (lambda (message irritants port)
      (if (string? message)
          (display message port)
          (begin
            (write-char #\space port)
            (write message port)))
      (if (list? irritants)
          (let loop ((irritants irritants))
            (if (pair? irritants)
                (let ((irritant (car irritants)))
                  (if (record-of? irritant noise-type)
                      (display (record-ref irritant noise-type 0
                                           'error-irritant/noise)
                               port)
                      (begin
                        (write-char #\space port)
                        (write irritant port)))
                  (loop (cdr irritants)))))
          (begin
            (write-char #\space port)
            (write irritants port))))))

(define condition/report-string
  (let ((format-error-message format-error-message)
        (open-output-string open-output-string)
        (get-output-string get-output-string)
        (record-of? %record-of?) (record-ref %record-ref)
        (condition-type %condition-type)
        (primitive-error primitive-error))
    (lambda (condition)
      (if (record-of? condition condition-type) ; no global not
          #t
          (primitive-error "condition/report-string: not a condition"))
      (let ((port (open-output-string)))
        (format-error-message
         (record-ref condition condition-type 1 'error-object-message)
         (record-ref condition condition-type 2 'error-object-irritants)
         port)
        (get-output-string port)))))

;; The console's output port, captured before anything can rebind
;; current-output-port. MIT's console-i/o-port is likewise a procedure of no
;; arguments that returns it.
(define %console-port (current-output-port))
(define (console-i/o-port) %console-port)

;; Simple exception system using continuations
;; The default handler prints and returns. It deliberately does not exit:
;; unhandled errors propagate as TOK_ERROR to the C boundary, which restores
;; the baseline exception state (see eval_expr in main.c), so an interactive
;; REPL survives an unhandled error instead of losing the session.
;; Handlers take an optional second argument saying whether the raise was
;; continuable. Every engine-side dispatch site (vm.c, eval.c) applies the
;; handler to one argument, which means non-continuable; only
;; raise-continuable passes the flag.
;; The report goes to the console, as MIT's does, not to current-output-port:
;; an error inside with-output-to-string or with-output-to-file would
;; otherwise write it into the string or file, where nobody sees it.
;; A non-condition is reported as MIT 12 does: "The object oops was raised."
;; Like the report, the handler captures what it uses, down to eq? for its
;; depth test, and writes with the C output primitives, so rebinding a
;; standard name (say (set! display 5), (set! car 5) or (define (= a b) ...))
;; cannot break it. Should the report still fail (a console port that
;; errors, an irritant nested too deeply to write, say), the handler is entered again
;; for that second error. It then reports the error it was reporting, by its
;; message alone, followed by that error's backtrace (the engines capture
;; none for an error raised inside this handler). A third entry reports
;; nothing, so the handler can never re-enter itself without end; it also
;; resets the depth, so a later unhandled error (once output works again) is
;; reported as usual.
(define *default-exception-handler*
  (let ((depth 0)
        (reporting #f) ; the error the report at depth 0 is about
        (eq? eq?)
        (fresh-line %primitive-fresh-line)
        (display %primitive-display)
        (newline %primitive-newline)
        (report-string condition/report-string)
        (write-to-string write-to-string)
        (string-append string-append)
        (record-of? %record-of?) (record-ref %record-ref)
        (condition-type %condition-type)
        (discard-backtrace %discard-backtrace))
    (lambda (exn . continuable)
      (cond ((eq? depth 0)
             (set! depth 1)
             (set! reporting exn)
             ;; An error object is reported by its contents, not printed as
             ;; a record. Build the text before printing any of it.
             (let ((text (if (record-of? exn condition-type)
                             (report-string exn)
                             (string-append "The object " (write-to-string exn)
                                            " was raised."))))
               (fresh-line %console-port)
               (display "Unhandled exception: " %console-port)
               (display text %console-port)
               (newline %console-port))
             (set! reporting #f)
             (set! depth 0))
            ((eq? depth 1)
             (set! depth 2)
             (let ((original reporting))
               (set! reporting #f)
               (display "Unhandled exception: " %console-port)
               (display (if (record-of? original condition-type)
                            (record-ref original condition-type 1
                                        'error-object-message)
                            original)
                        %console-port)
               (newline %console-port))
             (set! depth 0))
            ;; Even the plain report failed. Say nothing (not even the
            ;; error's backtrace, which the engine would print once this
            ;; returns), and start over at depth 0: the unhandled error
            ;; unwinds to the top level past both earlier entries, which
            ;; never get to reset depth, and the next unhandled error
            ;; deserves a report again.
            (else
             (discard-backtrace)
             (set! depth 0)))
      (set! *wind-stack* '())
      #f)))
(define *current-exception-handler* *default-exception-handler*)

;; Per R7RS 6.11, a handler invoked by raise/raise-continuable must run
;; with the PREVIOUS handler in effect (not itself), so that a handler
;; which re-raises (e.g. a guard clause that falls through) propagates to
;; the enclosing handler instead of calling itself forever. We install a
;; wrapper that swaps back to the previous handler for the duration of the
;; user handler's call, restoring itself afterward if the handler returns
;; (the raise-continuable case).
(define (with-exception-handler handler thunk)
  (let ((old-handler *current-exception-handler*))
    (letrec ((wrapped-handler
               (lambda (obj . continuable)
                 (dynamic-wind
                   (lambda () (set! *current-exception-handler* old-handler))
                   (lambda ()
                     (let ((result (handler obj)))
                       (if (and (pair? continuable) (car continuable))
                           result
                           ;; The handler returned from a non-continuable
                           ;; raise. As in MIT, the ORIGINAL object goes on
                           ;; to the next outer handler, so an enclosing
                           ;; guard (or the REPL) sees the real error rather
                           ;; than a generic secondary one. It is raised
                           ;; right here, in the handler's dynamic
                           ;; environment where old-handler is installed;
                           ;; raising after the dynamic-wind has restored
                           ;; wrapped-handler would instead re-enter the
                           ;; handler that just returned.
                           (raise obj))))
                   (lambda () (set! *current-exception-handler* wrapped-handler))))))
      (dynamic-wind
        (lambda () (set! *current-exception-handler* wrapped-handler))
        thunk
        (lambda () (set! *current-exception-handler* old-handler))))))

;; raise dispatches through raise-now (engine machinery) with a pinned
;; return marker. A wrapped handler never returns from a non-continuable
;; raise (it passes the object on to the outer handler, above), so the marker now only
;; fires for the default handler - the designed unhandled path, already
;; reported - or for a bare procedure installed directly into
;; *current-exception-handler*, which stays an engine-level error.
(define (raise obj)
  (raise-now obj))

(define (raise-continuable obj)
  (if (eq? *current-exception-handler* *default-exception-handler*)
      (raise obj)
      (*current-exception-handler* obj #t)))

(define (error message . irritants)
  (raise (make-error-object 'error message irritants)))

(define (syntax-error message . irritants)
  (raise (make-error-object 'read message irritants)))

(define-syntax guard
  (syntax-rules ()
    ((guard (var clause ...) body ...)
     ((call/cc
       (lambda (guard-k)
         (with-exception-handler
          (lambda (condition)
            ((call/cc
              (lambda (handler-k)
                (guard-k
                 (lambda ()
                   (let ((var condition))
                     (guard-aux
                      (handler-k
                       (lambda ()
                         (raise-continuable condition)))
                      clause ...))))))))
          (lambda ()
            ;; Multiple values too are one object.
            (let ((result (let () body ...)))
              ;; A normal return needs no escape: returning the thunk from
              ;; the with-exception-handler body already uninstalls the
              ;; handler, and the outer application calls it. Invoking
              ;; guard-k here (as the R7RS reference expansion does) would
              ;; restore a copied stack on every exit, which makes nested or
              ;; recursive guards quadratic.
              (lambda () result))))))))))

(define-syntax guard-aux
  (syntax-rules (else =>)
    ((guard-aux reraise (else result1 result2 ...))
     (begin result1 result2 ...))
    ((guard-aux reraise (test => result))
     (let ((temp test))
       (if temp
           (result temp)
           reraise)))
    ((guard-aux reraise (test => result) clause1 clause2 ...)
     (let ((temp test))
       (if temp
           (result temp)
           (guard-aux reraise clause1 clause2 ...))))
    ((guard-aux reraise (test))
     (or test reraise))
    ((guard-aux reraise (test) clause1 clause2 ...)
     (let ((temp test))
       (if temp
           temp
           (guard-aux reraise clause1 clause2 ...))))
    ((guard-aux reraise (test result1 result2 ...))
     (if test
         (begin result1 result2 ...)
         reraise))
    ((guard-aux reraise (test result1 result2 ...) clause1 clause2 ...)
     (if test
         (begin result1 result2 ...)
         (guard-aux reraise clause1 clause2 ...)))))

;;; ============================================================================
;;; Case and Do macros
;;; ============================================================================

; case - multi-way branch
; R7RS 4.2.1 allows both ((datum ...) result ...) and ((datum ...) => proc)
; clause shapes, plus (else result ...) and (else => proc). The => clauses
; must come first: otherwise (=> proc) matches result ... and expands to
; (begin => proc), which fails with "undefined variable: =>".
(define-syntax %case-dispatch
  (syntax-rules (else =>)
    ((%case-dispatch key (else => proc))
     (proc key))
    ((%case-dispatch key (else result ...))
     (begin result ...))
    ((%case-dispatch key ((atoms ...) => proc))
     (if (memv key '(atoms ...))
         (proc key)))
    ((%case-dispatch key ((atoms ...) => proc) clause ...)
     (if (memv key '(atoms ...))
         (proc key)
         (%case-dispatch key clause ...)))
    ((%case-dispatch key ((atoms ...) result ...))
     (if (memv key '(atoms ...))
         (begin result ...)))
    ((%case-dispatch key ((atoms ...) result ...) clause ...)
     (if (memv key '(atoms ...))
         (begin result ...)
         (%case-dispatch key clause ...)))))

(define-syntax case
  (syntax-rules ()
    ((case key clause ...)
     (let ((case-key key))
       (%case-dispatch case-key clause ...)))))

; do - iteration (uses nested ellipsis)
; do - iteration (uses nested ellipsis for any number of variables)
(define-syntax do
  (syntax-rules ()
    ; With no result expressions, MIT returns the value of the test.
    ((do ((var init step ...) ...)
         (test)
       command ...)
     (letrec ((loop
               (lambda (var ...)
                 (or test
                     (begin
                       command ...
                       (loop (do-step var step ...) ...))))))
       (loop init ...)))
    ((do ((var init step ...) ...)
         (test expr ...)
       command ...)
     (letrec ((loop
               (lambda (var ...)
                 (if test
                     (begin #f expr ...)
                     (begin
                       command ...
                       (loop (do-step var step ...) ...))))))
       (loop init ...)))
    ))

(define-syntax do-step
  (syntax-rules ()
    ((do-step var) var)
    ((do-step var step) step)))

;;; ============================================================================
;;; List utilities
;;;
;;; The car/cdr compositions (caar ... cddddr), memq, memv, assq, assv,
;;; list-tail and list-ref are C primitives (prim_list.c), as are the equal?
;;; searches %member and %assoc that member and assoc below use when no
;;; comparison procedure is given.
;;; ============================================================================

; MIT's wording for a bad argument to the procedure named who (a string).
(define (%wrong-type who object)
  (error (string-append "The object " (write-to-string object)
                        ", passed as an argument to " who
                        ", is not the correct type.")))
(define (%bad-range who object)
  (error (string-append "The object " (write-to-string object)
                        ", passed as an argument to " who
                        ", is not in the correct range.")))

; The same for a primitive, which MIT reports by argument position: "The
; object 4, passed as the third argument to subvector-move-left!, is not in
; the correct range." position counts from 1.
(define (%positional-complaint who object position complaint)
  (error (string-append "The object " (write-to-string object)
                        ", passed as the "
                        (vector-ref '#("first" "second" "third" "fourth"
                                       "fifth" "sixth" "seventh" "eighth"
                                       "ninth" "tenth")
                                    (- position 1))
                        " argument to " who ", is not " complaint ".")))
(define (%wrong-type-at who object position)
  (%positional-complaint who object position "the correct type"))
(define (%bad-range-at who object position)
  (%positional-complaint who object position "in the correct range"))

; The same sentence for MIT's own error procedures, whose caller argument is
; a symbol or a procedure (written out). Any other caller (#f, a string) is
; left out, as MIT leaves it out: "The object 5 is not the correct type."
(define (%object-complaint object caller complaint)
  (string-append "The object " (write-to-string object)
                 (%argument-error-caller caller)
                 " is not " complaint "."))

; null-list? for the list traversals: who (a string) names the procedure the
; user called in a wrong-type error for an improper tail; #f leaves it out,
; as MIT's multi-list traversals do.
(define (%null-list? l who)
  (cond ((pair? l) #f)
        ((null? l) #t)
        (who (%wrong-type who l))
        (else (error (%object-complaint l #f "the correct type")))))

; The non-pair end of a dotted list, which MIT names in its errors; a
; circular list (which has none) is itself.
(define (%list-end lst)
  (let loop ((slow lst) (fast lst))
    (cond ((not (pair? fast)) fast)
          ((not (pair? (cdr fast))) (cdr fast))
          (else
           (let ((fast2 (cddr fast)) (slow2 (cdr slow)))
             (if (eq? fast2 slow2) lst (loop slow2 fast2)))))))

(define (%require-proper-list who lst)
  (if (list? lst)
      lst
      (%wrong-type who (%list-end lst))))

; A count or index into a list or string. MIT checks these as index fixnums,
; so a negative one, or one past MIT's largest (64-bit) fixnum, is the wrong
; type, not out of range.
(define (%require-nonnegative-integer who k)
  (if (and (integer? k) (exact? k) (>= k 0) (<= k 2305843009213693951))
      k
      (%wrong-type who k)))

; The same for a vector or bytevector index or length, which MIT reports as
; out of range when negative.
(define (%require-vector-index who k)
  (cond ((and (integer? k) (exact? k) (>= k 0)) k)
        ((and (integer? k) (exact? k)) (%bad-range who k))
        (else (%wrong-type who k))))

; start and end index a sequence of length limit: each must be an index
; (%require-nonnegative-integer), end at most limit and start at most end.
(define (%require-index-range who start end limit)
  (%require-nonnegative-integer who end)
  (if (> end limit) (%bad-range who end))
  (%require-nonnegative-integer who start)
  (if (> start end) (%bad-range who start)))

(define (%require-exact-integer who k)
  (if (and (integer? k) (exact? k))
      k
      (error (string-append who ": expected exact integer"))))

(define (%require-procedure who proc)
  (if (procedure? proc)
      proc
      (error (string-append who ": expected procedure"))))

; Like %require-proper-list, but allows a non-nil final cdr (an improper/
; dotted list), as several R7RS/SRFI-1 procedures explicitly permit.
; Still rejects circular lists (Floyd's cycle detection) so callers can't
; hang walking one.
(define (%require-finite-list who lst)
  ; Non-pair values are zero-length dotted lists in SRFI-1 terminology.
  ; A proper list, the usual case, needs only the C list? check.
  (if (list? lst)
      lst
      (%require-finite-list-walk who lst)))

(define (%require-finite-list-walk who lst)
  (let loop ((slow lst) (fast lst))
    (cond ((not (pair? fast)) lst)
          ((not (pair? (cdr fast))) lst)
          (else
           (let ((fast2 (cddr fast)) (slow2 (cdr slow)))
             (if (eq? fast2 slow2)
                 (error (string-append who ": circular list"))
                 (loop slow2 fast2)))))))

; member and assoc with a comparison procedure. Without one they are the C
; equal? searches, which also reject circular lists instead of looping.
(define (%search-with-comparator obj lst compare who association?)
  ; Brent's cycle detection checks each item before reporting a cycle, so a
  ; key in a circular list is still found, just as in the built-in searches.
  (let loop ((rest lst) (checkpoint lst) (steps 0) (limit 1))
    ; As MIT, a bad list is reported by its improper tail, or for an alist
    ; by the part whose car is not a pair; who #f names no procedure.
    (cond ((null? rest) #f)
          ((or (not (pair? rest))
               (and association? (not (pair? (car rest)))))
           (if who
               (%wrong-type who rest)
               (error (%object-complaint rest #f "the correct type"))))
          ((compare obj (if association? (caar rest) (car rest)))
           (if association? (car rest) rest))
          (else
           (let ((next (cdr rest)) (new-steps (+ steps 1)))
             (cond ((eq? next checkpoint)
                    (error (string-append (or who "member-procedure") ": circular list")))
                   ((= new-steps limit) (loop next next 0 (* limit 2)))
                   (else (loop next checkpoint new-steps limit))))))))

(define (member obj lst . maybe-compare)
  (cond ((null? maybe-compare) (%member obj lst))
        ((pair? (cdr maybe-compare)) (error "member: too many arguments"))
        ((null? lst) #f)
        (else
         (let ((compare (%require-procedure "member" (car maybe-compare))))
           (%search-with-comparator obj lst compare "member" #f)))))

(define (member-procedure predicate)
  (lambda (obj lst)
    (%search-with-comparator obj lst predicate #f #f)))

; Association list functions
(define (alist? object)
  (and (proper-list? object)
       (let loop ((alist object))
         (or (null? alist)
             (and (pair? (car alist))
                  (loop (cdr alist)))))))

(define (assoc obj alist . maybe-compare)
  (cond ((null? maybe-compare) (%assoc obj alist))
        ((pair? (cdr maybe-compare)) (error "assoc: too many arguments"))
        ((null? alist) #f)
        (else
         (let ((compare (%require-procedure "assoc" (car maybe-compare))))
           (%search-with-comparator obj alist compare "assoc" #t)))))

;;; ============================================================================
;;; Numeric predicates
;;; ============================================================================

(define (zero? n) (= n 0))
(define (positive? n) (> n 0))
(define (negative? n) (< n 0))
(define (odd? n) (not (= (remainder n 2) 0)))
(define (even? n) (= (remainder n 2) 0))

; R7RS 6.2.6: if any argument to min/max is inexact, the result is inexact,
; even when the selected operand is the exact one. Selection and exactness
; are decided separately - the operand that wins the comparison is kept as
; is, then coerced once at the end if any argument was inexact.
;
; NaN is treated as missing data (IEEE 754 maxNum/minNum), which is what
; MIT/GNU Scheme does whenever a NaN meets an exact operand.  The result is
; therefore independent of argument order and is NaN only when every
; argument is NaN.  (MIT's flonum-only comparisons are order dependent:
; (max 1.5 +nan.0) => +nan.0 but (max +nan.0 1.5) => 1.5.)  Among equal
; operands max keeps the last and min the first, preserving MIT's
; signed-zero selection: (max 0. -0.) => -0. and (min 0. -0.) => 0.
(define (%min/max who prefer-next? x rest)
  (define (check value)
    (if (real? value)
        value
        (%wrong-type who value)))
  (let loop ((best (check x)) (rest rest) (any-inexact? (inexact? x)))
    (if (null? rest)
        (if (and any-inexact? (exact? best)) (exact->inexact best) best)
        (let ((next (check (car rest))))
          (loop (cond ((nan? next) best)
                      ((nan? best) next)
                      ((prefer-next? best next) next)
                      (else best))
                (cdr rest)
                (or any-inexact? (inexact? next)))))))

; The C %max-min implements exactly these rules for exact and inexact reals.
; It returns #f for any other argument, and the Scheme loop then reports the
; first argument that is not a real number.
(define (max x . rest)
  (or (%max-min x rest #t)
      (%min/max "max" (lambda (best next) (not (> best next))) x rest)))

(define (min x . rest)
  (or (%max-min x rest #f)
      (%min/max "min" (lambda (best next) (> best next)) x rest)))

; Inexactness is contagious through gcd/lcm the same way it is through the
; other numeric operators, including via the zero short-circuits: gcd2's base
; case discards b, and lcm2's returns a fresh 0, so a zero operand would
; otherwise silently drop the inexactness of the whole call. Track it across
; the argument list and coerce once at the end.
(define (%fold-exact-integers who combine initial args)
  (let loop ((result initial) (rest args) (any-inexact? #f))
    (if (null? rest)
        (if any-inexact? (exact->inexact result) result)
        (let ((x (car rest)))
          (if (not (integer? x))
              (error who x))
          (let ((inexact-arg? (inexact? x)))
            (loop (combine result (if inexact-arg? (inexact->exact x) x))
                  (cdr rest)
                  (or any-inexact? inexact-arg?)))))))

(define (gcd . args)
  (if (and (pair? args) (pair? (cdr args)) (null? (cddr args))
           (exact-integer? (car args)) (exact-integer? (cadr args)))
      (%gcd2 (car args) (cadr args))
      (%fold-exact-integers "gcd: expected integer" %gcd2 0 args)))

(define (%lcm2 a b)
  (if (or (= a 0) (= b 0))
      0
      (abs (* (quotient a (%gcd2 a b)) b))))

(define (lcm . args)
  (if (and (pair? args) (pair? (cdr args)) (null? (cddr args))
           (exact-integer? (car args)) (exact-integer? (cadr args)))
      (%lcm2 (car args) (cadr args))
      (%fold-exact-integers "lcm: expected integer" %lcm2 1 args)))

;;; ============================================================================
;;; Higher-order functions
;;; ============================================================================

(define (map proc lst . lsts)
  ; MIT does not inspect the procedure or companion arguments when the
  ; first list is already empty.  Keep that short-circuit before validating
  ; circular/proper companion lists, while retaining the checks for every
  ; call that will actually traverse the input.
  (if (null? lst)
      '()
      (begin
        (%require-circular-lists "map" (cons lst lsts))
        (cond
         ((null? lsts)
          ; Keep accumulated prefixes immutable. A continuation captured
          ; by proc can return through map repeatedly; an earlier result
          ; must not be modified by a later return (R7RS 6.10).
          (let loop ((lst lst) (acc '()))
            (cond ((pair? lst)
                   (let ((value (proc (car lst))))
                     (loop (cdr lst) (cons value acc))))
                  ((null? lst) (reverse acc))
                  (else (%wrong-type "map" lst)))))
         ; Two lists: no argument lists to build per element.  The end
         ; test checks the lists left to right, as %search-list-end? does.
         ((null? (cdr lsts))
          (let loop ((a lst) (b (car lsts)) (acc '()))
            (if (and (pair? a) (pair? b))
                (let ((value (proc (car a) (car b))))
                  (loop (cdr a) (cdr b) (cons value acc)))
                (begin (or (%null-list? a "map") (%null-list? b "map"))
                       (reverse acc)))))
         (else
          (let loop ((lst lst) (lsts lsts) (acc '()))
            (if (or (%null-list? lst "map") (%search-list-end? lsts "map"))
                (reverse acc)
                (let ((value (apply proc (car lst) (%cars lsts))))
                  (loop (cdr lst) (%cdrs lsts) (cons value acc))))))))))

; The heads and tails of lists a traversal has already validated and found
; to be pairs.  The multi-list traversals use these instead of
; (map car lists), which would validate the argument lists again on every
; element.
(define (%cars lists)
  (let loop ((lists lists) (acc '()))
    (if (pair? lists)
        (loop (cdr lists) (cons (car (car lists)) acc))
        (reverse acc))))

(define (%cdrs lists)
  (let loop ((lists lists) (acc '()))
    (if (pair? lists)
        (loop (cdr lists) (cons (cdr (car lists)) acc))
        (reverse acc))))

; The heads followed by one more argument, for the folds' (proc elt ... acc).
(define (%cars+ lists last)
  (let loop ((lists lists) (acc '()))
    (if (pair? lists)
        (loop (cdr lists) (cons (car (car lists)) acc))
        (reverse (cons last acc)))))

; SRFI-1's map-in-order is the deterministic counterpart to map.  This
; implementation already evaluates map's procedure calls left-to-right.
(define map-in-order map)

(define (for-each proc lst . lsts)
  ; As with map, an empty first list means no procedure or companion is
  ; inspected.  This is observable with invalid unused arguments in MIT.
  (if (null? lst)
      (if #f #f)
      (begin
        (%require-circular-lists "for-each" (cons lst lsts))
        (if (null? lsts)
            ; Single list case.  Keep the traversal in tail position so a
            ; large proper list does not consume one Scheme stack frame per
            ; element.
            ; null-list? is only consulted at the end (or to report an
            ; improper tail), not called for every pair.
            (let loop ((lst lst))
              (if (if (pair? lst) #t (not (%null-list? lst "for-each")))
                  (begin
                    (proc (car lst))
                    (loop (cdr lst)))))
            ; Multiple lists case.  Stop at the first finite list, while
            ; allowing circular companions as SRFI-1 does.
            (if (null? (cdr lsts))
                (let loop ((a lst) (b (car lsts)))
                  (if (if (and (pair? a) (pair? b))
                          #t
                          (not (or (%null-list? a "for-each") (%null-list? b "for-each"))))
                      (begin
                        (proc (car a) (car b))
                        (loop (cdr a) (cdr b)))))
                (let loop ((lst lst) (lsts lsts))
                  (if (not (or (%null-list? lst "for-each") (%search-list-end? lsts "for-each")))
                      (begin
                        (apply proc (car lst) (%cars lsts))
                        (loop (cdr lst) (%cdrs lsts))))))))))

;;; ============================================================================
;;; Additional utilities
;;; ============================================================================

; not is already a primitive, but define it for completeness
; (define (not x) (if x #f #t))

;; A promise is a record with one field, its state: (#t . value) once forced,
;; (#f . thunk) before, or (forward . state) after force has merged it into
;; another promise's state. MIT does not count promises as records (record?
;; is #f for them), hence opaque; the writer reads the state to print
;; #[promise 12 (evaluated) 5].
(define %promise-type (%make-record-type 'promise '(state) '(opaque sealed)))
(%register-builtin-record-type! 'promise %promise-type)

(define (%make-lazy-promise thunk)
  (%make-record %promise-type #f (cons #f thunk)))

(define (%make-eager-promise value)
  (%make-record %promise-type #f (cons #t value)))

(define (make-promise obj)
  (if (promise? obj)
      obj
      (%make-eager-promise obj)))

(define (promise? obj)
  (%record-of? obj %promise-type))

(define (%promise-set-state! promise state)
  (%record-set! promise %promise-type 0 state 'force))

; Force/delay
(define-syntax delay
  (syntax-rules ()
    ((delay expr)
     (%make-lazy-promise (lambda () (%make-eager-promise expr))))))

(define (%promise-state promise)
  (let ((state (%record-ref promise %promise-type 0 'force)))
    (if (eq? (car state) 'forward)
        (let loop ((target (cdr state)))
          (if (eq? (car target) 'forward)
              (loop (cdr target))
              (begin
                (%promise-set-state! promise target)
                target)))
        state)))

(define (force promise)
  (if (not (promise? promise))
      (error "force: not a promise")
      (let loop ()
        (let ((state (%promise-state promise)))
          (if (car state)
              (cdr state)
              (let* ((next ((cdr state)))
                     ; The thunk can recursively force this same promise.
                     ; Re-read its state and preserve any value cached there.
                     (state (%promise-state promise)))
                (if (not (car state))
                    (if (not (promise? next))
                        (error "delay-force: expected a promise")
                        (let ((next-state (%promise-state next)))
                          (if (not (eq? state next-state))
                              (begin
                                ; Redirect the state itself so every existing
                                ; alias follows it after a retry or re-entry.
                                (set-car! state (car next-state))
                                (set-cdr! state (cdr next-state))
                                (set-car! next-state 'forward)
                                (set-cdr! next-state state)
                                (%promise-set-state! next state))))))
                (loop)))))))

(define-syntax delay-force
  (syntax-rules ()
    ((delay-force expr)
     (%make-lazy-promise (lambda () expr)))))

;;; ============================================================================
;;; File I/O forms (R3RS)
;;; ============================================================================

(define (call-with-input-file filename proc)
  (let ((port (open-input-file filename)))
    (call-with-port port proc)))

(define (call-with-output-file filename proc)
  (let ((port (open-output-file filename)))
    (call-with-port port proc)))

; with-input-from-file temporarily redirects current-input-port
; The port to restore is captured each time the extent is entered, so a
; continuation that re-enters after the outer port changed restores the
; port that was current at that entry, not the one current at the call.
(define (with-input-from-file filename thunk)
  (let ((new-port (open-input-file filename))
        (old-port #f)
        (returned? #f))
    (dynamic-wind
      (lambda ()
        (set! old-port (current-input-port))
        (set-current-input-port! new-port))
      (lambda ()
        (call-with-values
          thunk
          (lambda results
            (set! returned? #t)
            (apply values results))))
      (lambda ()
        (set-current-input-port! old-port)
        (if returned?
            (close-input-port new-port))))))

; with-output-to-file temporarily redirects current-output-port
(define (with-output-to-file filename thunk)
  (let ((new-port (open-output-file filename))
        (old-port #f)
        (returned? #f))
    (dynamic-wind
      (lambda ()
        (set! old-port (current-output-port))
        (set-current-output-port! new-port))
      (lambda ()
        (call-with-values
          thunk
          (lambda results
            (set! returned? #t)
            (apply values results))))
      (lambda ()
        (set-current-output-port! old-port)
        (if returned?
            (close-output-port new-port))))))

;;; ============================================================================
;;; String port convenience functions
;;; ============================================================================

; Call proc with a fresh output string port, return accumulated string
(define (call-with-output-string proc)
  (let ((port (open-output-string)))
    (proc port)
    (get-output-string port)))

; Call proc with an input string port reading from str
(define (call-with-input-string str proc)
  (let ((port (open-input-string str)))
    (proc port)))

; Call thunk with output captured to a string and return the string
; (MIT Scheme, Chez, Guile, Chicken, Racket all take a thunk).
(define (with-output-to-string thunk)
  (let ((port (open-output-string))
        (old-port #f))
    (dynamic-wind
      (lambda ()
        (set! old-port (current-output-port))
        (set-current-output-port! port))
      thunk
      (lambda () (set-current-output-port! old-port)))
    (get-output-string port)))

; Call thunk with input coming from a string
(define (with-input-from-string str thunk)
  (let ((port (open-input-string str))
        (old-port #f))
    (dynamic-wind
      (lambda ()
        (set! old-port (current-input-port))
        (set-current-input-port! port))
      thunk
      (lambda () (set-current-input-port! old-port)))))


;;; ============================================================================
;;; List Processing Utilities (SRFI-1 style)
;;; ============================================================================

; filter - return list of elements satisfying predicate (tail-recursive, in-order)
(define (filter pred lst)
  (%require-proper-list "filter" lst)
  (let loop ((lst lst) (acc '()))
    (cond ((null? lst) (reverse acc))
          ((pred (car lst)) (loop (cdr lst) (cons (car lst) acc)))
          (else (loop (cdr lst) acc)))))

; remove - return list of elements NOT satisfying predicate
(define (remove pred lst)
  (filter (lambda (x) (not (pred x))) lst))

; Return procedures that remove matching elements from a list.
(define (list-deletor pred)
  (lambda (lst) (remove pred lst)))

(define (list-deletor! pred)
  (lambda (lst) (remove! pred lst)))

; find - return first element satisfying predicate, or #f
(define (find pred lst)
  (let loop ((rest lst))
    (cond ((null? rest) #f)
          ((not (pair? rest)) (%wrong-type "find-tail" rest)) ; as MIT
          ((pred (car rest)) (car rest))
          (else (loop (cdr rest))))))

; any - return the predicate's true value for the first element(s) that
; satisfy it (not a bare #t), stopping at the shortest of any number of
; lists; #f if none satisfy (SRFI-1)
(define (any pred lst . more-lists)
  (cond
   ((null? lst) #f)
   ; One list: no need to build and take apart argument lists per element.
   ; The last element's call stays a tail call; an improper tail is
   ; reported by %null-list?, naming any.
   ((null? more-lists)
    (%null-list? lst "any")
    (let loop ((l lst))
      (let ((next (cdr l)))
        (cond ((null? next) (pred (car l)))
              ((pair? next) (or (pred (car l)) (loop next)))
              (else (or (pred (car l)) (%null-list? next "any")))))))
   (else
      (let loop ((lsts (cons lst more-lists)))
        (if (%search-list-end? lsts #f)
            #f
            (let ((next (%cdrs lsts)))
              (if (%search-list-final? next)
                  (apply pred (%cars lsts))
                  (or (apply pred (%cars lsts))
                      (loop next)))))))))

; every - return the predicate's value for the last element(s) (not a bare
; #t), stopping at the shortest of any number of lists; #t if all satisfy
; (or any list is empty from the start) (SRFI-1)
(define (every pred lst . more-lists)
  (cond
   ((null? lst) #t)
   ((null? more-lists)
    (%null-list? lst "every")
    (let loop ((l lst))
      (let ((next (cdr l)))
        (cond ((null? next) (pred (car l)))
              ((pair? next) (and (pred (car l)) (loop next)))
              (else (and (pred (car l)) (%null-list? next "every")))))))
   (else
      (let loop ((lsts (cons lst more-lists)))
        (if (%search-list-end? lsts #f)
            #t
            (let ((next (%cdrs lsts)))
              (if (%search-list-final? next)
                  (apply pred (%cars lsts))
                  (and (apply pred (%cars lsts))
                       (loop next)))))))))

; Inspect only the current pairs. Successful searches need not validate
; the unvisited tail; checking successors identifies the final tail call.
(define (%search-list-end? lists who)
  (and (pair? lists)
       (let ((lst (car lists)))
         (if (pair? lst)
             (%search-list-end? (cdr lists) who)
             (%null-list? lst who)))))

; Recognize a definite final tuple without raising on an unvisited dotted
; tail. A preceding improper tail prevents a later empty list from ending the
; traversal, matching %search-list-end?'s left-to-right checks.
(define (%search-list-final? lists)
  (and (pair? lists)
       (let ((lst (car lists)))
         (cond ((null? lst) #t)
               ((pair? lst) (%search-list-final? (cdr lists)))
               (else #f)))))

; MIT's folds validate every current tail even if one has already ended.
; Map and the other traversals stop inspecting arguments at the first end.
(define (%fold-list-end? lists who)
  (let loop ((lists lists) (ended? #f))
    (if (null? lists)
        ended?
        (let ((lst (car lists)))
          (loop (cdr lists) (if (pair? lst) ended? (%null-list? lst who)))))))

; count - count elements satisfying predicate
(define (count pred lst . more-lists)
  (if (null? lst)
      0
      (begin
        (%require-circular-lists "count" (cons lst more-lists))
        (if (null? more-lists)
            (let loop ((l lst) (n 0))
              (if (cond ((pair? l) #f)
                        ((null? l) #t)
                        (else (%wrong-type "count" lst)))
                  n
                  (let ((matches? (pred (car l))))
                    (loop (cdr l) (if matches? (+ n 1) n)))))
            (let loop ((lists (cons lst more-lists)) (n 0))
              (if (%search-list-end? lists "count")
                  n
                  (let ((other-tails (%cdrs (cdr lists))))
                    (let ((matches? (apply pred (%cars lists))))
                      (loop (cons (cdr (car lists)) other-tails)
                            (if matches? (+ n 1) n))))))))))

; fold - left-associative fold over one or more lists (SRFI-1).
(define (fold proc init lst . more-lists)
  (%require-circular-lists "fold" (cons lst more-lists))
  (if (null? more-lists)
      ; Single-list fast path: no per-element map/append/apply.
      (let loop ((lst lst) (acc init))
        (if (if (pair? lst) #f (%null-list? lst "fold"))
            acc
            (let ((next (proc (car lst) acc)))
              (loop (cdr lst) next))))
      (if (null? (cdr more-lists))
          ; Two lists. At the end both tails are still validated, in order,
          ; as %fold-list-end? does.
          (let loop ((a lst) (b (car more-lists)) (acc init))
            (if (and (pair? a) (pair? b))
                (let ((next (proc (car a) (car b) acc)))
                  (loop (cdr a) (cdr b) next))
                (begin (%null-list? a "fold") (%null-list? b "fold") acc)))
          (let loop ((lists (cons lst more-lists)) (acc init))
            (if (%fold-list-end? lists "fold")
                acc
                (let ((next (apply proc (%cars+ lists acc))))
                  (loop (%cdrs lists) next)))))))

; fold-right - right-associative fold over one or more lists (SRFI-1).
(define (fold-right proc init lst . more-lists)
  (%require-circular-lists "fold-right" (cons lst more-lists))
  (if (null? more-lists)
      ; Collect pairs, not their values: callbacks may mutate an earlier
      ; element before its turn. The heap list also avoids deep recursion.
      (let collect ((remaining (%require-proper-list "fold-right" lst))
                    (pairs '()))
        (if (null? remaining)
            (let loop ((pairs pairs) (acc init))
              (if (null? pairs)
                  acc
                  (loop (cdr pairs) (proc (caar pairs) acc))))
            (collect (cdr remaining) (cons remaining pairs))))
      ; Collect each tuple of pairs before calling proc, then read its
      ; elements when that tuple is processed from the right.
      (let collect ((lists (cons lst more-lists)) (tuples '()))
        (if (%fold-list-end? lists "fold-right")
            (let loop ((tuples tuples) (acc init))
              (if (null? tuples)
                  acc
                  (loop (cdr tuples)
                        (apply proc (%cars+ (car tuples) acc)))))
            (collect (%cdrs lists) (cons lists tuples))))))

; reduce - like fold but uses first element as initial value; returns
; ridentity for an empty list (SRFI-1 signature: (reduce f ridentity list))
(define (reduce proc ridentity lst)
  (%require-proper-list "reduce" lst)
  (if (null? lst)
      ridentity
      (fold proc (car lst) (cdr lst))))

; take - return first n elements of list (SRFI-1/R7RS-large signature:
; (take list k), matching MIT and every sibling function in this file)
(define (take lst n)
  (%require-nonnegative-integer "take" n)
  (let loop ((n n) (lst lst) (reversed '()))
    ; The explicit count bounds circular-list traversal, but a finite list
    ; must still contain every requested element.
    (if (= n 0)
        ; This spine is private to the traversal, so reverse it in place.
        (let reverse ((rest reversed) (result '()))
          (if (null? rest)
              result
              (let ((next (cdr rest)))
                (set-cdr! rest result)
                (reverse next rest))))
        ; A list that runs out fails as MIT's does, in car.
        (let ((item (car lst)))
          (loop (- n 1) (cdr lst) (cons item reversed))))))

; drop - return list without first n elements (SRFI-1/R7RS-large
; signature: (drop list k))
(define (drop lst n)
  (%require-nonnegative-integer "drop" n)
  (let loop ((n n) (lst lst))
    ; Preserve a dotted tail once the requested prefix has been skipped, but
    ; reject a finite list that ends before all requested elements are gone.
    (if (= n 0)
        lst
        (loop (- n 1) (cdr lst)))))   ; a short list fails in cdr, as MIT's

; partition - split list into two lists based on predicate
(define (partition pred lst)
  (%require-proper-list "partition" lst)
  (let loop ((lst lst) (yes '()) (no '()))
    (if (null? lst)
        (values (reverse yes) (reverse no))
        (let ((item (car lst)) (next (cdr lst)))
          (if (pred item)
              (loop next (cons item yes) no)
              (loop next yes (cons item no)))))))

; zip - combine corresponding elements of one or more lists, stopping at the
; shortest list (SRFI-1).
(define (zip . lists)
  (if (null? lists)
      (error "zip: expected at least one list")
      (apply map list lists)))

; flatten - flatten nested list structure
(define (flatten lst)
  (let ((active (make-strong-eq-hash-table)))
    (letrec ((resume
              (lambda (parents acc)
                (if (null? parents)
                    (reverse acc)
                    (walk (caar parents) (cdar parents) (cdr parents) acc))))
             (enter
              (lambda (node parents acc)
                (cond ((null? node) (resume parents acc))
                      ((not (pair? node)) (resume parents (cons node acc)))
                      (else
                       (%require-proper-list "flatten" node)
                       (if (hash-table-exists? active node)
                           (error "flatten: circular structure"))
                       (hash-table-set! active node #t)
                       (walk node node parents acc)))))
             (walk
              (lambda (rest root parents acc)
                (if (null? rest)
                    (begin (hash-table-delete! active root)
                           (resume parents acc))
                    (let ((item (car rest)) (next (cdr rest)))
                      (cond ((null? item) (walk next root parents acc))
                            ((pair? item)
                             (enter item (cons (cons next root) parents) acc))
                            (else (walk next root parents (cons item acc)))))))))
      (enter lst '() '()))))

; last - return last element of list
(define (last lst)
  (if (not (pair? lst))
      (%wrong-type "last-pair" lst))   ; as MIT reports it
  (%require-finite-list "last" lst)
  (car (last-pair lst)))

; iota - generate a list of count numbers: start, start+step, ...
; (SRFI-1/R7RS-large signature: (iota count [start [step]]))
(define (iota count . args)
  (%require-nonnegative-integer "iota" count)
  (if (> (length args) 2)
      (error "iota: too many arguments"))
  (let ((start (if (pair? args) (car args) 0))
        (step (if (and (pair? args) (pair? (cdr args))) (cadr args) 1)))
    (if (not (number? start))
        (error "iota: expected numeric start"))
    (if (not (number? step))
        (error "iota: expected numeric step"))
    (or (%iota-fixnums count start step)
        (let loop ((i (- count 1)) (acc '()))
          (if (< i 0)
              acc
              (loop (- i 1) (cons (+ start (* i step)) acc)))))))

; range - generate list of integers [start, end)
(define (range start end)
  (%require-exact-integer "range" start)
  (%require-exact-integer "range" end)
  (let loop ((i (- end 1)) (acc '()))
    (if (< i start)
        acc
        (loop (- i 1) (cons i acc)))))

;;; ============================================================================
;;; Additional SRFI-1 Constructors
;;; ============================================================================

; circular-list - create a cyclic list.  The empty case is accepted as the
; MIT/GNU extension, where it is simply the empty list.
(define (circular-list . objects)
  (if (null? objects)
      '()
      (let loop ((tail objects))
        (if (null? (cdr tail))
            (begin
              (set-cdr! tail objects)
              objects)
            (loop (cdr tail))))))

; make-circular-list - create a cyclic list of length k.
(define (make-circular-list k . fill)
  (%require-nonnegative-integer "make-circular-list" k)
  (if (> (length fill) 1)
      (error "make-circular-list: too many arguments"))
  (if (= k 0)
      '()
      (let ((items (make-list k (if (null? fill) #f (car fill)))))
        ; Avoid passing every element as an argument to circular-list: large
        ; argument lists can overflow the VM stack.
        (set-cdr! (last-pair items) items)
        items)))

; xcons - like cons but with reversed arguments
(define (xcons d a) (cons a d))

; cons* - like list but last arg is tail
(define (cons* first . rest)
  (cond ((null? rest) first)
        ((null? (cdr rest)) (cons first (car rest)))
        (else
         ; Build from the final argument instead of repeatedly applying cons*
         ; to successively shorter argument lists.
         (let ((rev (reverse rest)))
           (let loop ((remaining (cdr rev)) (tail (car rev)))
             (if (null? remaining)
                 (cons first tail)
                 (loop (cdr remaining) (cons (car remaining) tail))))))))

; make-list - create list of n elements, optionally filled with fill
(define (make-list n . fill)
  (%require-nonnegative-integer "make-list" n)
  (if (> (length fill) 1)
      (error "make-list: too many arguments"))
  (let ((f (if (null? fill) #f (car fill))))
    (let loop ((n n) (acc '()))
      (if (<= n 0)
          acc
          (loop (- n 1) (cons f acc))))))

; list-tabulate - create list by calling init-proc on indices 0..n-1
(define (list-tabulate n init-proc)
  (%require-nonnegative-integer "list-tabulate" n)
  (let loop ((i (- n 1)) (acc '()))
    (if (< i 0)
        acc
        (loop (- i 1) (cons (init-proc i) acc)))))

; list-copy - shallow copy of list; R7RS explicitly documents this on
; improper (dotted) lists too, preserving the non-null final cdr
(define (list-copy lst) (%list-copy lst))

;;; ============================================================================
;;; Additional SRFI-1 Predicates
;;; ============================================================================

; not-pair? - true if x is not a pair
(define (not-pair? x) (not (pair? x)))

; null-list? - like null? but signals an error for a non-list. MIT's caller
; names the procedure to blame.
(define (null-list? lst #!optional caller)
  (cond ((null? lst) #t)
        ((pair? lst) #f)
        (else (error (%object-complaint
                      lst (if (eq? caller '#!default) #f caller)
                      "the correct type")))))

; proper-list? - true if x is a proper list (finite, nil-terminated). The C
; list? primitive, which detects cycles without allocating.
(define proper-list? list?)

; dotted-list? - true if x is a finite, non-nil-terminated list
(define (dotted-list? x)
  (and (not (list? x))
       (%dotted-list-walk x)))

(define (%dotted-list-walk x)
  (let loop ((fast x) (slow x) (first? #t))
    (cond ((null? fast) #f)
          ((not (pair? fast)) #t)
          ((null? (cdr fast)) #f)
          ((not (pair? (cdr fast))) #t)
          ((and (not first?) (eq? fast slow)) #f)  ; cycle - not dotted
          (else (loop (cddr fast) (cdr slow) #f)))))

; circular-list? - true only for a non-empty list whose cdr chain cycles.
(define (circular-list? x)
  (and (pair? x)
       (not (proper-list? x))
       (not (%dotted-list-walk x))))

; Reject unbounded all-circular traversals. A dotted input is permitted
; when another list ends before its terminal atom is inspected; traversal
; loops validate current pairs with null-list?, in argument order.
(define (%require-circular-lists who lists)
  (%require-proper-list who lists)
  (if (null? lists)
      (error (string-append who ": expected at least one list")))
  (let loop ((lists lists) (all-circular? #t))
    (if (null? lists)
        (if all-circular?
            (error (string-append who
                                  ": at least one list must be finite"))
            #t)
        (let ((lst (car lists)))
          (cond ((null? lst) #t)
                ((not (pair? lst))
                 (%wrong-type who lst))
                (else
                 (loop (cdr lists)
                       (and all-circular? (circular-list? lst)))))))))

; length+ - length for a proper list, or #f for a circular list.
(define (length+ x)
  (cond ((proper-list? x) (length x))
        ((circular-list? x) #f)
        (else (%wrong-type "length+" (%list-end x)))))

; list= - compare lists element-wise using elt=
(define (list= elt= . lists)
  (or (null? lists)
      (null? (cdr lists))
      (let loop ((lists lists))
        (or (null? (cdr lists))
            (let ((a (car lists)) (b (cadr lists)))
              (and (let cmp ((a a) (b b))
                     (cond ((null-list? a) (null-list? b))
                           ((null-list? b) #f)
                           ((eq? a b) #t)
                           ((elt= (car a) (car b))
                            (cmp (cdr a) (cdr b)))
                           (else #f)))
                   (loop (cdr lists))))))))

;;; ============================================================================
;;; Additional SRFI-1 Selectors
;;; ============================================================================

; first through tenth - positional accessors. The first four are the
; primitives themselves, so calls to them compile to the same inline accessors.
(define first car)
(define second cadr)
(define third caddr)
(define fourth cadddr)
(define (fifth x) (car (cddddr x)))
(define (sixth x) (cadr (cddddr x)))
(define (seventh x) (caddr (cddddr x)))
(define (eighth x) (cadddr (cddddr x)))
(define (ninth x) (car (cddddr (cddddr x))))
(define (tenth x) (cadr (cddddr (cddddr x))))

; car+cdr - return both car and cdr as multiple values
(define (car+cdr pair)
  (values (car pair) (cdr pair)))

; Count the pairs in a list-like object.  Unlike `length`, this accepts
; dotted and circular lists; for a circular list, count each pair through
; the first repeated pair exactly once.  Other objects count as zero.
(define (count-pairs object)
  (define (finite-count lst)
    (let loop ((lst lst) (n 0))
      (if (pair? lst)
          (loop (cdr lst) (+ n 1))
          n)))
  (define (cycle-length entry)
    (let loop ((lst (cdr entry)) (n 1))
      (if (eq? lst entry)
          n
          (loop (cdr lst) (+ n 1)))))
  (let detect ((slow object) (fast object))
    (cond
     ((not (pair? fast)) (finite-count object))
     ((not (pair? (cdr fast))) (finite-count object))
     (else
      (let ((slow2 (cdr slow))
            (fast2 (cddr fast)))
        (if (eq? slow2 fast2)
            (let find-entry ((a object) (b slow2) (prefix 0))
              (if (eq? a b)
                  (+ prefix (cycle-length a))
                  (find-entry (cdr a) (cdr b) (+ prefix 1))))
            (detect slow2 fast2)))))))

; take-right - return last n elements. SRFI-1/MIT permit a possibly
; improper (dotted) list, returning the final non-nil cdr along with the
; last n elements if n reaches all the way to it.
(define (take-right lst n)
  (%require-finite-list "take-right" lst)
  (%require-nonnegative-integer "take-right" n)
  (let ((len (count-pairs lst)))
    (if (> n len)
        (cdr (%list-end lst))    ; fails as MIT's does
        (if (= n len)
            lst
            (drop lst (- len n))))))

; drop-right - return all but last n elements
(define (drop-right lst n)
  (%require-finite-list "drop-right" lst)
  (%require-nonnegative-integer "drop-right" n)
  (let ((len (count-pairs lst)))
    (if (> n len)
        (cdr (%list-end lst))    ; fails as MIT's does
        (if (= n len)
            '()
            (take lst (- len n))))))

; split-at - split list at index, return two lists
(define (split-at lst n)
  (%require-nonnegative-integer "split-at" n)
  (values (take lst n) (drop lst n)))

;;; ============================================================================
;;; Additional SRFI-1 Miscellaneous
;;; ============================================================================

; concatenate - append all lists in list-of-lists
(define (concatenate lists)
  (%require-proper-list "concatenate" lists)
  (%concatenate lists))

; append-reverse - (append (reverse rev-head) tail)
(define (append-reverse rev-head tail)
  (%require-proper-list "append-reverse" rev-head)
  (let loop ((rev-head rev-head) (tail tail))
    (if (null? rev-head)
        tail
        (loop (cdr rev-head) (cons (car rev-head) tail)))))

; unzip1 - extract first elements from list of lists
(define (unzip1 lists)
  (%require-proper-list "unzip1" lists)
  (map car lists))

; unzip2 - extract first two elements from list of lists
(define (unzip2 lists)
  (%require-proper-list "unzip2" lists)
  (values (map car lists) (map cadr lists)))

; unzip3 - extract first three elements
(define (unzip3 lists)
  (%require-proper-list "unzip3" lists)
  (values (map car lists) (map cadr lists) (map caddr lists)))

; unzip4 - extract first four elements
(define (unzip4 lists)
  (%require-proper-list "unzip4" lists)
  (values (map car lists) (map cadr lists) (map caddr lists) (map cadddr lists)))

; unzip5 - extract first five elements
(define (unzip5 lists)
  (%require-proper-list "unzip5" lists)
  (values (map car lists) (map cadr lists) (map caddr lists)
          (map cadddr lists) (map fifth lists)))

;;; ============================================================================
;;; Additional SRFI-1 Fold/Unfold/Map
;;; ============================================================================

; pair-fold - like fold but proc receives pairs, not elements.
(define (pair-fold proc init lst . more-lists)
  (if (null? lst)
      init
      (begin
        (%require-circular-lists "pair-fold" (cons lst more-lists))
        (let loop ((lists (cons lst more-lists)) (acc init))
          (if (%search-list-end? lists "pair-fold")
              acc
              (let ((next (%cdrs lists)))
                (loop next (apply proc (append lists (list acc))))))))))

; pair-fold-right - like fold-right but proc receives pairs.
(define (pair-fold-right proc init lst . more-lists)
  (if (null? lst)
      init
      (begin
        (%require-circular-lists "pair-fold-right" (cons lst more-lists))
        (if (null? more-lists)
            ; Single list: collect the pairs first (reading every cdr before
            ; proc runs, as the recursive form did), then fold right-to-left
            ; in constant stack depth.
            (let collect ((tail lst) (pairs '()))
              (if (if (pair? tail) #f (%null-list? tail "pair-fold-right"))
                  (let loop ((pairs pairs) (acc init))
                    (if (null? pairs)
                        acc
                        (loop (cdr pairs) (proc (car pairs) acc))))
                  (collect (cdr tail) (cons tail pairs))))
            (let collect ((lists (cons lst more-lists)) (tuples '()))
              (if (%search-list-end? lists "pair-fold-right")
                  (let loop ((tuples tuples) (acc init))
                    (if (null? tuples)
                        acc
                        (loop (cdr tuples)
                              (apply proc (append (car tuples) (list acc))))))
                  (collect (%cdrs lists) (cons lists tuples))))))))

; reduce-right - like reduce but right-associative
(define (reduce-right proc init lst)
  (%require-proper-list "reduce-right" lst)
  (if (null? lst)
      init
      ; Iterate over the reversed list: same call order as the recursive
      ; definition, in constant stack depth.
      (let ((rev (reverse lst)))
        (let loop ((acc (car rev)) (rest (cdr rev)))
          (if (null? rest)
              acc
              (loop (proc (car rest) acc) (cdr rest)))))))

; unfold - generate list from seed using p, f, g
(define (unfold p f g seed . maybe-tail-gen)
  (if (> (length maybe-tail-gen) 1)
      (error "unfold: too many arguments"))
  (let ((tail-gen (if (null? maybe-tail-gen)
                      (lambda (x) '())
                      (car maybe-tail-gen))))
    (let loop ((seed seed) (reversed '()))
      (if (p seed)
          (let finish ((items reversed) (tail (tail-gen seed)))
            (if (null? items)
                tail
                (finish (cdr items) (cons (car items) tail))))
          (let ((value (f seed)))
            (loop (g seed) (cons value reversed)))))))

; unfold-right - like unfold but builds list right-to-left
(define (unfold-right p f g seed . maybe-tail)
  (if (> (length maybe-tail) 1)
      (error "unfold-right: too many arguments"))
  (let ((tail (if (null? maybe-tail) '() (car maybe-tail))))
    (let loop ((seed seed) (acc tail))
      (if (p seed)
          acc
          ; Compute the current element before g can mutate the seed.
          (let ((value (f seed)))
            (loop (g seed) (cons value acc)))))))

; append-map - map then append results
(define (append-map proc lst . lsts)
  (if (null? lst)
      '()
      (begin
        (%require-circular-lists "append-map" (cons lst lsts))
        (if (null? lsts) (%require-proper-list "append-map" lst))
        (concatenate (apply map proc lst lsts)))))

; append-map! - map then destructively append the resulting lists.
(define (append-map! proc lst . lsts)
  (if (null? lst)
      '()
      (begin
        (%require-circular-lists "append-map!" (cons lst lsts))
        (if (null? lsts) (%require-proper-list "append-map!" lst))
        (concatenate! (apply map proc lst lsts)))))

; filter-map - map and filter in one pass over one or more lists.
(define (filter-map proc lst . more-lists)
  (if (null? lst)
      '()
      (begin
        (%require-circular-lists "filter-map" (cons lst more-lists))
        (if (null? more-lists)
            (let loop ((l lst) (acc '()))
              (if (pair? l)
                  (let ((result (proc (car l))))
                    (loop (cdr l) (if result (cons result acc) acc)))
                  (begin (%null-list? l "filter-map") (reverse acc))))
        (let loop ((lists (cons lst more-lists)) (acc '()))
          (if (%search-list-end? lists #f)
              (reverse acc)
              (let ((next (%cdrs lists)))
                (let ((result (apply proc (%cars lists))))
                  (loop next (if result (cons result acc) acc))))))))))

; pair-for-each - like for-each but proc receives pairs.  As with the other
; SRFI-1 multi-list traversals, stop at the shortest list and permit circular
; companions as long as at least one input list is finite.
(define (pair-for-each proc lst . more-lists)
  (if (null? lst)
      '()
      (begin
        (%require-circular-lists "pair-for-each" (cons lst more-lists))
        (let loop ((lists (cons lst more-lists)))
          (if (not (%search-list-end? lists "pair-for-each"))
              (let ((next (%cdrs lists)))
                ; Capture successors before the callback: SRFI-1 permits the
                ; callback to mutate the pairs it receives, without changing
                ; the sequence of pairs that pair-for-each visits.
                (apply proc lists)
                (loop next)))))))

;;; ============================================================================
;;; Additional SRFI-1 Searching
;;; ============================================================================

; find-tail - return tail of list starting at first match
(define (find-tail pred lst)
  (let loop ((rest lst))
    (cond ((null? rest) #f)
          ((not (pair? rest)) (%wrong-type "find-tail" rest))
          ((pred (car rest)) rest)
          (else (loop (cdr rest))))))

; list-index - return index of first element satisfying pred
(define (list-index pred lst . more-lists)
  (if (null? more-lists)
      (let loop ((rest lst) (i 0))
        (cond ((null? rest) #f)
              ((not (pair? rest)) (%wrong-type "list-index" rest))
              ((pred (car rest)) i)
              (else (loop (cdr rest) (+ i 1)))))
      (let loop ((lists (cons lst more-lists)) (i 0))
        (if (%search-list-end? lists "list-index")
            #f
            (let ((next (%cdrs lists)))
              (if (apply pred (%cars lists))
                  i
                  (loop next (+ i 1))))))))

; take-while - return longest prefix satisfying pred
(define (take-while pred lst)
  (let loop ((lst lst) (reversed '()))
    (if (null? lst)
        (reverse reversed)
        (let ((item (car lst)))
          (if (pred item)
              (loop (cdr lst) (cons item reversed))
              (reverse reversed))))))

; drop-while - drop longest prefix satisfying pred
(define (drop-while pred lst)
  (let loop ((lst lst))
    (cond ((null? lst) '())
          ((pred (car lst)) (loop (cdr lst)))
          (else lst))))

; span - split at first element not satisfying pred
(define (span pred lst)
  ; A single search keeps the two results complementary even when pred has
  ; state. Immutable accumulation also preserves earlier continuation returns.
  (let loop ((rest lst) (prefix '()))
    (if (null? rest)
        (values (reverse prefix) rest)
        (let ((item (car rest)))
          (if (pred item)
              (loop (cdr rest) (cons item prefix))
              (values (reverse prefix) rest))))))

; break - split at first element satisfying pred
(define (break pred lst)
  (span (lambda (x) (not (pred x))) lst))

;;; ============================================================================
;;; Additional SRFI-1 Deletion
;;; ============================================================================

; delete - remove all elements equal to x
(define (delete x lst . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "delete: too many arguments"))
  (if (null? lst)
      '()
      (let ((eq (%require-procedure
                 "delete"
                 (if (null? maybe-eq) equal? (car maybe-eq)))))
        (filter (lambda (y) (not (eq x y)))
                (%require-proper-list "delete" lst)))))

; Use a membership table only for the built-in predicates. Other
; comparators can be asymmetric and can observe the order of calls.
(define (%list-table-maker cmp)
  (cond ((eq? cmp eq?) make-strong-eq-hash-table)
        ((eq? cmp eqv?) make-strong-eqv-hash-table)
        ((eq? cmp equal?) make-equal-hash-table)
        (else #f)))

(define (delete-duplicates lst . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "delete-duplicates: too many arguments"))
  (if (null? lst)
      '()
      (begin
        (%require-proper-list "delete-duplicates" lst)
        (let* ((eq (%require-procedure
                    "delete-duplicates"
                    (if (null? maybe-eq) equal? (car maybe-eq))))
               (make-table (%list-table-maker eq)))
          (if make-table
              (let ((table (make-table)))
                (let loop ((rest lst) (seen '()))
                  (if (null? rest)
                      (reverse seen)
                      (let ((value (car rest)))
                        (if (hash-table-exists? table value)
                            (loop (cdr rest) seen)
                            (begin
                              (hash-table-set! table value #t)
                              (loop (cdr rest) (cons value seen))))))))
              ; A custom comparator may have effects and may be asymmetric;
              ; retain the original argument order and sequence of calls.
              (let loop ((lst lst) (seen '()))
                (cond ((null? lst) (reverse seen))
                      ((any (lambda (y) (eq y (car lst))) seen)
                       (loop (cdr lst) seen))
                      (else (loop (cdr lst) (cons (car lst) seen))))))))))

;;; ============================================================================
;;; Additional SRFI-1 Association Lists
;;; ============================================================================

; alist-cons - add entry to front of alist
(define (alist-cons key datum alist)
  (cons (cons key datum) alist))

; alist-copy - shallow copy of alist
(define (alist-copy alist)
  (let loop ((rest alist) (acc '()))
    (cond ((null? rest) (reverse! acc))
          ; MIT names the part of the list whose car is not a pair.
          ((not (and (pair? rest) (pair? (car rest))))
           (%wrong-type "alist-copy" (if (pair? rest) rest (%list-end alist))))
          (else (loop (cdr rest) (cons (cons (caar rest) (cdar rest)) acc))))))

; alist-delete - remove entries matching key
(define (alist-delete key alist . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "alist-delete: too many arguments"))
  (if (null? alist)
      '()
      (let ((eq (%require-procedure
                 "alist-delete"
                 (if (null? maybe-eq) equal? (car maybe-eq)))))
        (filter (lambda (pair) (not (eq key (car pair)))) alist))))

;;; SRFI-1 set operations on lists

; Index only built-in equivalences. Custom predicates can be asymmetric
; and effectful, so retain their argument order and short-circuiting.
(define (%lset-index maker lst)
  (let ((table (maker (length lst))))
    (for-each (lambda (x) (hash-table-set! table x #t)) lst)
    table))

; A single index for membership in any of LISTS.
(define (%lset-index-all maker lists)
  (let ((table (%lset-index maker (car lists))))
    (for-each (lambda (lst)
                (for-each (lambda (x) (hash-table-set! table x #t)) lst))
              (cdr lists))
    table))

(define (%lset-subset? left right elt=)
  (every (lambda (a) (any (lambda (b) (elt= a b)) right)) left))

(define (%lset-require-lists who lists)
  (%require-proper-list who lists)
  (for-each (lambda (lst) (%require-proper-list who lst)) lists)
  lists)

(define (lset<= elt= . lists)
  (%lset-require-lists "lset<=" lists)
  (let ((maker (%list-table-maker elt=)))
    (let loop ((lists lists))
      (or (null? lists) (null? (cdr lists))
          (and (or (null? (car lists))
                   (if maker
                       (let ((table (%lset-index maker (cadr lists))))
                         (every (lambda (x) (hash-table-exists? table x))
                                (car lists)))
                       (%lset-subset? (car lists) (cadr lists) elt=)))
               (loop (cdr lists)))))))

; Mark each distinct key of the first set once per subsequent operand.
; The spine of LISTS supplies a fresh marker even for repeated operands.
(define (%lset-equal? table lists)
  (or (null? lists)
      (let loop ((lst (car lists)) (missing (hash-table-size table)))
        (if (null? lst)
            (and (zero? missing) (%lset-equal? table (cdr lists)))
            (let ((mark (hash-table-ref/default table (car lst) #f)))
              (cond ((not mark) #f)
                    ((eq? mark lists) (loop (cdr lst) missing))
                    (else
                     (hash-table-set! table (car lst) lists)
                     (loop (cdr lst) (- missing 1)))))))))

(define (lset= elt= . lists)
  (%lset-require-lists "lset=" lists)
  (or (null? lists) (null? (cdr lists))
      (let ((maker (%list-table-maker elt=)))
        (if maker
            (%lset-equal? (%lset-index maker (car lists)) (cdr lists))
            (let loop ((lists lists))
              (or (null? (cdr lists))
                  (and (%lset-subset? (car lists) (cadr lists) elt=)
                       (%lset-subset? (cadr lists) (car lists)
                                      (lambda (b a) (elt= a b)))
                       (loop (cdr lists)))))))))

; A single adjoin only needs one search. For custom predicates, compare
; each existing element to the candidate, in that order.
(define (%lset-member? elt lst elt=)
  (cond ((eq? elt= eqv?) (memv elt lst))
        ((eq? elt= equal?) (%member elt lst))
        ((eq? elt= eq?) (memq elt lst))
        (else
         (let loop ((lst lst))
           (cond ((null? lst) #f)
                 ((elt= (car lst) elt) #t)
                 (else (loop (cdr lst))))))))

; Grow one index along with RESULT. Adjoin shares its original tail,
; whereas union starts with a fresh copy, including any duplicates.
(define (%lset-adjoin elt= table result elts)
  (let loop ((elts elts) (result result))
    (if (null? elts)
        result
        (let ((elt (car elts)))
          (if (if table
                  (hash-table-exists? table elt)
                  (%lset-member? elt result elt=))
              (loop (cdr elts) result)
              (begin
                (if table (hash-table-set! table elt #t))
                (loop (cdr elts) (cons elt result))))))))

(define (lset-adjoin elt= list . elts)
  (%require-proper-list "member" list)   ; as MIT reports it
  (let ((maker (and (pair? elts) (pair? (cdr elts)) (%list-table-maker elt=))))
    (%lset-adjoin elt= (and maker (%lset-index maker list)) list elts)))

(define (lset-union elt= . lists)
  (%lset-require-lists "lset-union" lists)
  (if (null? lists)
      '()
      (let* ((maker (and (pair? (cdr lists)) (%list-table-maker elt=)))
             (table (and maker (%lset-index maker (car lists)))))
        (let loop ((lists (cdr lists)) (result (list-copy (car lists))))
          (if (null? lists)
              result
              (loop (cdr lists)
                    (%lset-adjoin elt= table result (car lists))))))))

(define (lset-intersection elt= first . rest)
  (%require-proper-list "lset-intersection" first)
  (%lset-require-lists "lset-intersection" rest)
  (cond ((null? first) '())
        ((null? rest) (list-copy first))
        ((%list-table-maker elt=)
         => (lambda (maker)
              (if (any null? rest)
                  '()
                  (let ((tables (map (lambda (lst) (%lset-index maker lst)) rest)))
                    (filter (lambda (x)
                              (let loop ((tables tables))
                                (or (null? tables)
                                    (and (hash-table-exists? (car tables) x)
                                         (loop (cdr tables))))))
                            first)))))
        (else
         (filter (lambda (x)
                   (every (lambda (lst) (any (lambda (y) (elt= x y)) lst)) rest))
                 first))))

(define (lset-difference elt= first . rest)
  (%require-proper-list "lset-difference" first)
  (%lset-require-lists "lset-difference" rest)
  (let ((maker (and (pair? first) (pair? rest) (%list-table-maker elt=))))
    (if maker
        (let ((table (%lset-index-all maker rest)))
          (filter (lambda (x) (not (hash-table-exists? table x))) first))
        (filter (lambda (x)
                  (every (lambda (lst) (not (any (lambda (y) (elt= x y)) lst)))
                         rest))
                first))))

(define (lset-xor elt= . lists)
  (%lset-require-lists "lset-xor" lists)
  ; The SRFI-1 reference implementation, whose result order MIT's matches.
  (reduce (lambda (b a)
            (call-with-values
              (lambda () (lset-diff+intersection elt= a b))
              (lambda (a-b a-int-b)
                (cond ((null? a-b) (lset-difference elt= b a))
                      ((null? a-int-b) (append b a))
                      ((%list-table-maker elt=)
                       => (lambda (maker)
                            ; Test only against the intersection so repeated
                            ; elements unique to B are all prepended.
                            (let ((table (%lset-index maker a-int-b)))
                              (fold (lambda (x ans)
                                      (if (hash-table-exists? table x)
                                          ans
                                          (cons x ans)))
                                    a-b b))))
                      (else (fold (lambda (xb ans)
                                    (if (member xb a-int-b elt=)
                                        ans
                                        (cons xb ans)))
                                  (lset-difference elt= a b)
                                  b))))))
          '()
          lists))

(define (lset-diff+intersection elt= first . rest)
  (%require-proper-list "lset-diff+intersection" first)
  (%lset-require-lists "lset-diff+intersection" rest)
  (let ((maker (%list-table-maker elt=)))
    (if maker
        (cond ((null? first) (values '() '()))
              ((null? rest) (values (list-copy first) '()))
              (else
               (let ((table (%lset-index-all maker rest)))
                 (partition (lambda (x) (not (hash-table-exists? table x))) first))))
        (let ((others (apply lset-union elt= rest)))
          (values (lset-difference elt= first others)
                  (lset-intersection elt= first others))))))

; SRFI-1 linear-update procedures are permitted to be pure implementations.
(define lset-union! lset-union)
(define lset-intersection! lset-intersection)
(define lset-difference! lset-difference)
(define lset-xor! lset-xor)
(define lset-diff+intersection! lset-diff+intersection)

;;; ============================================================================
;;; SRFI-1 Linear Update (Mutation) Procedures
;;; ============================================================================

; take! - destructive version of take
(define (take! lst n)
  (%require-nonnegative-integer "take!" n)
  (cond ((= n 0) '())
        (else
         (let ((tail (drop lst (- n 1))))
           (set-cdr! tail '())   ; a short list fails here, as MIT's does
           lst))))

; drop-right! - destructive version of drop-right
(define (drop-right! lst n)
  (%require-finite-list "drop-right!" lst)
  (%require-nonnegative-integer "drop-right!" n)
  (let ((len (count-pairs lst)))
    (if (> n len)
        (cdr (%list-end lst))    ; fails as MIT's does
        (take! lst (- len n)))))

; split-at! - destructive version of split-at
(define (split-at! lst n)
  (%require-nonnegative-integer "split-at!" n)
  (if (= n 0)
      (values '() lst)
      (let* ((tail (drop lst (- n 1)))
             (rest (cdr tail)))   ; a short list fails here, as MIT's does
        (set-cdr! tail '())
        (values lst rest))))

; append! - destructive append. Every argument but the last must be a
; finite list; a dotted prefix is permitted and its terminal tail is
; replaced by the next argument, matching MIT's destructive behavior.  The
; last argument may be any object.
(define (append! . lists)
  (%append-lists! lists))

(define (%append-lists! lists)
  (if (pair? lists)
      (let validate ((rest lists))
        (if (pair? (cdr rest))
            (begin
              (%require-finite-list "append!" (car rest))
              (if (not (or (pair? (car rest)) (null? (car rest))))
                  (%wrong-type "append!" (car rest)))
              (validate (cdr rest)))))
      lists)
  ; Remember the last pair of the result so each argument is walked once.
  (let skip ((lists lists))
    (cond ((null? lists) '())
          ((null? (car lists)) (skip (cdr lists)))
          ((not (pair? (car lists)))
           (if (null? (cdr lists)) (car lists) (skip (cdr lists))))
          (else
           (let ((result (car lists)))
             (if (null? (cdr lists))
                 result
                 (let attach ((last (last-pair result)) (rest (cdr lists)))
                   (cond ((null? rest) result)
                         ; The final argument is shared as-is, including a
                         ; circular list, an atom, or the empty list.
                         ((null? (cdr rest))
                          (set-cdr! last (car rest))
                          result)
                         ((null? (car rest)) (attach last (cdr rest)))
                         (else
                          (set-cdr! last (car rest))
                          (attach (if (pair? (car rest)) (last-pair (car rest)) last)
                                  (cdr rest)))))))))))

; concatenate! - destructive concatenate
(define (concatenate! list-of-lists)
  (%require-proper-list "concatenate!" list-of-lists)
  (%append-lists! list-of-lists))

; reverse! - destructive reverse
(define (reverse! lst)
  (%require-proper-list "append-reverse!" lst)   ; as MIT names it
  (let loop ((prev '()) (curr lst))
    (if (null? curr)
        prev
        (let ((next (cdr curr)))
          (set-cdr! curr prev)
          (loop curr next)))))

; append-reverse! - destructive append-reverse
(define (append-reverse! rev-head tail)
  (%require-proper-list "append-reverse!" rev-head)
  (let loop ((curr rev-head) (acc tail))
    (if (null? curr)
        acc
        (let ((next (cdr curr)))
          (set-cdr! curr acc)
          (loop next curr)))))

; map! - destructive map (mutates first list)
(define (map! proc lst . lsts)
  (if (null? lst)
      lst
      (begin
        (%require-circular-lists "map!" (cons lst lsts))
        (if (null? lsts)
            ; Single list case
            (let loop ((pair lst))
              (if (null? pair)
                  lst
                  (begin
                    (set-car! pair (proc (car pair)))
                    (loop (cdr pair)))))
            ; Multiple lists case
            (begin
              ; SRFI-1 requires every companion list to be at least as long
              ; as the first list.  Validate this before changing the target
              ; list; circular companions naturally satisfy the requirement.
              (let validate ((pair lst) (others lsts))
                (if (null? pair)
                    #t
                    (if (any null? others)
                        (error "map!: companion list is shorter than target")
                        (validate (cdr pair) (map cdr others)))))
              (let loop ((pair lst) (others lsts))
                (if (null? pair)
                    lst
                    (let ((next-others (map cdr others)))
                      (set-car! pair (apply proc (car pair) (map car others)))
                      (loop (cdr pair) next-others)))))))))

; filter! - destructive filter
(define (filter! pred lst)
  (%require-finite-list "filter!" lst)
  ; Skip leading non-matching elements to find new head
  (let find-head ((lst lst))
    (cond ((null? lst) '())
          ((pred (car lst))
           ; Found head, now filter rest in place
           (let loop ((prev lst) (curr (cdr lst)))
             (cond ((not (pair? curr)) lst)
                   ((pred (car curr))
                    (loop curr (cdr curr)))
                   (else
                    (set-cdr! prev (cdr curr))
                    (loop prev (cdr curr)))))
           lst)
          (else (find-head (cdr lst))))))

; remove! - destructive remove
(define (remove! pred lst)
  (filter! (lambda (x) (not (pred x))) lst))

; partition! - destructive partition
(define (partition! pred lst)
  (%require-finite-list "partition!" lst)
  (if (and (not (null? lst)) (not (pair? lst)))
      (error "partition!: expected a list"))
  ; Classify each pair once. Separate filter/remove passes can disagree
  ; when the predicate has state, duplicating or losing input elements.
  (let ((yes (cons #f '())) (no (cons #f '())))
    (let loop ((rest lst) (yes-tail yes) (no-tail no))
      (if (not (pair? rest))
          (begin
            ; Preserve a dotted terminal tail in both results, as MIT does.
            (set-cdr! yes-tail rest)
            (set-cdr! no-tail rest)
            (values (cdr yes) (cdr no)))
          (let* ((matches? (pred (car rest)))
                 (next (cdr rest)))
            (if matches?
                (begin (set-cdr! yes-tail rest)
                       (loop next rest no-tail))
                (begin (set-cdr! no-tail rest)
                       (loop next yes-tail rest))))))))

; take-while! - destructive take-while
(define (take-while! pred lst)
  (if (or (null? lst) (not (pred (car lst))))
      '()
      (let loop ((prev lst) (curr (cdr lst)))
        (cond ((not (pair? curr)) lst)
              ((pred (car curr)) (loop curr (cdr curr)))
              (else
               (set-cdr! prev '())
               lst)))))

; span! - destructive span
(define (span! pred lst)
  (if (or (null? lst) (not (pred (car lst))))
      (values '() lst)
      (let loop ((prev lst) (curr (cdr lst)))
        (cond ((null? curr) (values lst '()))
              ((pred (car curr)) (loop curr (cdr curr)))
              (else
               (set-cdr! prev '())
               (values lst curr))))))

; break! - destructive break
(define (break! pred lst)
  (span! (lambda (x) (not (pred x))) lst))

; delete! - destructive delete
(define (delete! x lst . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "delete!: too many arguments"))
  (if (null? lst)
      '()
      (let ((eq (%require-procedure
                 "delete!"
                 (if (null? maybe-eq) equal? (car maybe-eq)))))
        (filter! (lambda (y) (not (eq x y)))
                 (%require-proper-list "delete!" lst)))))

; delete-duplicates! - destructive delete-duplicates
; These keys cannot contain a reference to a pair that this operation rewires.
(define (%delete-duplicates-stable-keys? lst)
  (let loop ((rest lst))
    (or (null? rest)
        (let ((value (car rest)))
          (and (or (null? value) (boolean? value) (number? value)
                   (char? value) (symbol? value) (string? value)
                   (bytevector? value))
               (loop (cdr rest)))))))

(define (delete-duplicates! lst . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "delete-duplicates!: too many arguments"))
  (if (null? lst)
      '()
      (begin
        (%require-proper-list "delete-duplicates!" lst)
        (let* ((eq (%require-procedure
                    "delete-duplicates!"
                    (if (null? maybe-eq) equal? (car maybe-eq))))
               (make-table (%list-table-maker eq)))
          ; Rewiring pairs can change structural equality, but never
          ; changes the identity of a key compared by eq? or eqv?.
          (if (and make-table
                   (or (not (eq? eq equal?)) (%delete-duplicates-stable-keys? lst)))
              (let ((table (make-table)) (end (length lst)))
                ; A duplicate is removed during the pass for its first
                ; occurrence. Record that pass for each pair; survivors use
                ; END, after all removal passes. Traverse right-to-left to
                ; find the next pair still present when each pair is removed.
                (let collect ((rest lst) (index 0) (entries '()))
                  (if (null? rest)
                      (let rebuild ((entries entries) (later '()))
                        (if (null? entries)
                            lst
                            (let* ((entry (car entries)) (pass (car entry))
                                   (pair (cdr entry)))
                              (let prune ((later later))
                                (if (and (pair? later) (< (caar later) pass))
                                    (prune (cdr later))
                                    (begin
                                      (set-cdr! pair (if (null? later) '()
                                                         (cdar later)))
                                      (rebuild (cdr entries)
                                               (cons entry later))))))))
                      (let* ((value (car rest))
                             (first (hash-table-ref/default table value #f)))
                        (if (not first) (hash-table-set! table value index))
                        (collect (cdr rest) (+ index 1)
                                 (cons (cons (if first first end) rest)
                                       entries))))))
              ; Compound keys can contain the very pairs being modified.
              ; Custom comparators can also observe each intermediate state.
              (let loop ((curr lst))
                (if (null? curr)
                    lst
                    (begin
                      (set-cdr! curr (delete! (car curr) (cdr curr) eq))
                      (loop (cdr curr))))))))))

; alist-delete! - destructive alist-delete
(define (alist-delete! key alist . maybe-eq)
  (if (> (length maybe-eq) 1)
      (error "alist-delete!: too many arguments"))
  (if (null? alist)
      '()
      (begin
        (%require-proper-list "alist-delete!" alist)
        (let ((eq (%require-procedure
                   "alist-delete!"
                   (if (null? maybe-eq) equal? (car maybe-eq)))))
          (filter! (lambda (pair) (not (eq key (car pair)))) alist)))))

; named-lambda - a lambda with a name for debugging; as in MIT, the name is
; not bound in the body.
(define-syntax named-lambda
  (syntax-rules ()
    ((_ (name . formals) body ...) (lambda formals body ...))))

;;; ============================================================================
;;; Dynamic-wind (R5RS)
;;; ============================================================================

; Wind stack: list of (before . after) pairs
(define *wind-stack* '())

; Leave the frames of `from` that `to` does not have, innermost first, and
; enter those of `to`, outermost first. The two are wind stacks (see above) of
; the given depths, so the frames that they share are a common tail.
;
; Every before/after thunk runs in the dynamic extent OUTSIDE its own frame
; (R7RS 6.10): *wind-stack* is the frame's tail while the thunk runs. Leaving
; the frame on the stack made a continuation escape from an after thunk unwind
; through that same frame and re-run the thunk.
(define (%rewind from from-depth to to-depth)
  (if (not (eq? from to))
      (let ((leave? (>= from-depth to-depth))
            (enter? (<= from-depth to-depth)))
        (if leave?
            (begin
              (set! *wind-stack* (cdr from))
              ((cdar from))))
        (%rewind (if leave? (cdr from) from)
                 (if leave? (- from-depth 1) from-depth)
                 (if enter? (cdr to) to)
                 (if enter? (- to-depth 1) to-depth))
        (if enter?
            (begin
              (set! *wind-stack* (cdr to))
              ((caar to)))))))

; Run the thunks that jumping from one continuation to another calls for.
(define (do-wind from to)
  (if (not (eq? from to))
      (%rewind from (length from) to (length to)))
  (set! *wind-stack* to))

; exit runs dynamic-wind after-thunks before terminating (R7RS 6.11: exit
; behaves like a non-local exit, so before/after thunks must run).
; emergency-exit is the escape hatch that skips them.
(define (exit . args)
  (let ((code (cond ((null? args) 0)
                    ((eq? (car args) #t) 0)
                    ((eq? (car args) #f) 1)
                    ((exact-integer? (car args)) (car args))
                    (else 1))))
    (do-wind *wind-stack* '())
    (primitive-exit code)))

; dynamic-wind: establish before/after thunks around body
; The exit path restores the stack saved on entry rather than taking its cdr,
; so that it calls nothing between the body and the after thunk: fluid-let
; runs its restoring swap there, and its target may be cdr itself.
(define dynamic-wind
  (lambda (before body after)
    (before)
    (let ((outer *wind-stack*))
      (set! *wind-stack* (cons (cons before after) outer))
      (let ((result (body))) ; multiple values too are one object
        (set! *wind-stack* outer)
        (after)
        result))))

; fluid-let's expansion calls this alias, so that fluid-let of dynamic-wind
; itself still works.
(define %dynamic-wind dynamic-wind)

; Wrap call/cc to handle dynamic-wind. The procedure handed to proc is
; named %continuation so that it prints as #[continuation N] (see writer.c),
; and continuation? recognises it by that name. within-continuation leaves
; its thunk in %within-continuation-thunk and calls the continuation with no
; values: the thunk then runs once the continuation has wound to its own
; dynamic state, and its values are passed on.
(define %within-continuation-thunk #f)
(define call-with-current-continuation
  ;; A continuation transfer (including a guard escape) must bypass
  ;; a user replacement of apply even without primitive integration.
  (let ((primitive-call/cc call-with-current-continuation)
        (primitive-apply apply))
    (lambda (proc)
      (let ((winds *wind-stack*))
        (primitive-call/cc
         (lambda (cont)
           (proc
            (named-lambda (%continuation . vals)
              (if %within-continuation-thunk
                  (let ((thunk %within-continuation-thunk))
                    (set! %within-continuation-thunk #f)
                    (do-wind *wind-stack* winds)
                    (call-with-values thunk cont))
                  (do-wind *wind-stack* winds))
              (primitive-apply cont vals)))))))))

(define call/cc call-with-current-continuation)

;;; ============================================================================
;;; SRFI-39/R7RS parameters
;;; ============================================================================

;; Private sentinel: a second argument eq? to this tells the parameter
;; procedure to store its first argument as-is, bypassing the converter.
;; parameterize uses this to restore the old value on exit - that value is
;; already-converted (it came from a previous call to the parameter), so
;; running it through the converter again would apply it twice and corrupt
;; state for any converter that isn't idempotent (R7RS 4.2.6: the dynamic
;; extent's original value is restored, not reconverted).
(define %parameter-raw-set-tag (list 'parameter-raw-set))
(define %parameter-convert-tag (list 'parameter-convert))

(define (%parameter-arity-error parameter argc settable?)
  (error (string-append "The procedure " (write-to-string parameter)
                        " has been called with " (number->string argc)
                        (if (= argc 1) " argument" " arguments")
                        (if settable?
                            "; it requires between 0 and 1 arguments."
                            "; it requires exactly 0 arguments."))))

;; As in MIT, only a settable parameter (make-settable-parameter, and the
;; port parameters) accepts a new value; one from make-parameter or
;; make-unsettable-parameter takes no arguments. The tagged two-argument
;; calls are parameterize's protocol and work for both.
(define (%make-parameter-procedure getter setter converter settable?)
  (define (parameter . args)
    (cond ((null? args)
           (getter))
          ((and (pair? (cdr args)) (null? (cddr args))
                (eq? (cadr args) %parameter-raw-set-tag))
           (setter (car args)))
          ((and (pair? (cdr args)) (null? (cddr args))
                (eq? (cadr args) %parameter-convert-tag))
           (converter (car args)))
          ((and settable? (null? (cdr args)))
           (setter (converter (car args))))
          (else
           (%parameter-arity-error parameter (length args) settable?))))
  parameter)

;; parameter? recognises what %make-parameter-procedure made by the code it
;; shares with this sample (continuation? works the same way).
(define %sample-parameter
  (%make-parameter-procedure (lambda () #f) (lambda (value) value)
                             (lambda (value) value) #f))
(define (parameter? object)
  (%same-procedure-code? object %sample-parameter))

(define (%make-parameter init converter settable?)
  (let ((cell (vector 'parameter #f)))
    (vector-set! cell 1 (converter init))
    (%make-parameter-procedure
      (lambda () (vector-ref cell 1))
      (lambda (value) (vector-set! cell 1 value))
      converter
      settable?)))

(define (make-parameter init . maybe-converter)
  (if (> (length maybe-converter) 1)
      (error "make-parameter: too many arguments"))
  (%make-parameter init
                   (if (null? maybe-converter)
                       (lambda (x) x)
                       (car maybe-converter))
                   #f))

;; Use the runtime's port cells so parameterize, the explicit setters, and
;; primitive I/O all observe the same value. Validation must not change it.
(define (%make-port-parameter getter setter port? name)
  (%make-parameter-procedure getter setter
    (lambda (value)
      (if (port? value)
          value
          (error name "invalid port" value)))
    #t))

(set! current-input-port
  (%make-port-parameter current-input-port set-current-input-port!
                        input-port? "current-input-port"))
(set! current-output-port
  (%make-port-parameter current-output-port set-current-output-port!
                        output-port? "current-output-port"))
(set! current-error-port
  (%make-port-parameter current-error-port set-current-error-port!
                        output-port? "current-error-port"))

; Exchange the value of each parameter with the one beside it in bindings, a
; list of (parameter . value). Swapping preserves changes made inside the
; extent when a continuation reenters it, without running the converter again.
(define (%swap-parameters! bindings)
  (if (pair? bindings)
      (let* ((binding (car bindings))
             (parameter (car binding))
             (previous (parameter)))
        (parameter (cdr binding) %parameter-raw-set-tag)
        (set-cdr! binding previous)
        (%swap-parameters! (cdr bindings)))))

(define (%call-with-parameterization parameters vals thunk)
  ; Convert every value, the last one first, before changing anything.
  (let loop ((parameters (reverse parameters))
             (vals (reverse vals))
             (bindings '()))
    (if (pair? parameters)
        (let ((parameter (car parameters)))
          (guarantee parameter? parameter 'parameterize*)
          (loop (cdr parameters)
                (cdr vals)
                (cons (cons parameter
                            (parameter (car vals) %parameter-convert-tag))
                      bindings)))
        ; Of two values for one parameter the first counts, so it is set last.
        (dynamic-wind (lambda () (%swap-parameters! (reverse bindings)))
                      thunk
                      (lambda () (%swap-parameters! bindings))))))

;; MIT's procedural parameterize: bindings is a list of (parameter . value).
(define (parameterize* bindings thunk)
  (guarantee list? bindings 'parameterize*)
  (%call-with-parameterization (map car bindings) (map cdr bindings) thunk))

(define-syntax parameterize
  (syntax-rules ()
    ; A parameterize body is a body: internal definitions stay local.
    ((parameterize () body ...)
     (let () body ...))
    ((parameterize ((param value) ...) body ...)
     (%call-with-parameterization (list param ...) (list value ...)
                                 (lambda () body ...)))))

;;; ============================================================================
;;; SRFI-9: Defining Record Types
;;; ============================================================================

;; define-record-type creates a new record type with:
;; - A constructor procedure
;; - A predicate to test for instances
;; - Accessor and mutator procedures for each field
;;
;; Syntax:
;; (define-record-type <type-name>
;;   (<constructor-name> <field-name> ...)
;;   <predicate-name>
;;   (<field-name> <accessor-name>)
;;   (<field-name> <accessor-name> <mutator-name>)
;;   ...)
;;
;; As in MIT Scheme, <type-name> is bound to the record type, the constructor
;; may also be a bare name (taking every field, in order) or #f (none), and
;; instances are opaque records (see prim_record.c): not vectors, printed as
;; #[point 12].

(define (record-any pred lst)
  (cond ((null? lst) #f)
        ((pred (car lst)) #t)
        (else (record-any pred (cdr lst)))))

; Keep memq for short lists and its original short-circuit and error
; behavior for improper or circular inputs.
(define (%record-name-index names)
  (and (proper-list? names)
       (>= (length names) 128)
       (%lset-index make-strong-eq-hash-table names)))

(define (%record-duplicates? names index)
  (if index
      (< (hash-table-size index) (length names))
      (let loop ((rest names))
        (cond ((null? rest) #f)
              ((memq (car rest) (cdr rest)) #t)
              (else (loop (cdr rest)))))))

(define (record-duplicates? lst)
  (%record-duplicates? lst (%record-name-index lst)))

(define (record-field-spec-name spec)
  (if (and (pair? spec) (symbol? (car spec)))
      (car spec)
      (error "define-record-type: invalid field spec" spec)))

(define (record-field-spec-accessor spec)
  (if (and (pair? spec) (pair? (cdr spec)) (symbol? (cadr spec))
           (or (null? (cddr spec))
               (and (pair? (cddr spec)) (null? (cdddr spec))
                    (symbol? (caddr spec)))))
      (cadr spec)
      (error "define-record-type: invalid field spec" spec)))

(define (record-field-spec-mutator spec)
  (if (and (pair? spec) (pair? (cdr spec)) (pair? (cddr spec))
           (null? (cdddr spec)) (symbol? (caddr spec)))
      (caddr spec)
      #f))

(define (record-remove-false lst)
  (cond ((null? lst) '())
        ((car lst) (cons (car lst) (record-remove-false (cdr lst))))
        (else (record-remove-false (cdr lst)))))

;; A constructor-name of #f means the form defines no constructor.
(define (validate-record-type-spec type-name constructor-name constructor-fields
                                   predicate-name field-specs)
  (if (not (symbol? type-name))
      (error "define-record-type: type name must be a symbol" type-name))
  (if (not (or (symbol? constructor-name) (not constructor-name)))
      (error "define-record-type: constructor name must be a symbol" constructor-name))
  (if (not (symbol? predicate-name))
      (error "define-record-type: predicate name must be a symbol" predicate-name))
  (if (record-any (lambda (field) (not (symbol? field))) constructor-fields)
      (error "define-record-type: constructor fields must be symbols"
             constructor-fields))
  (if (record-duplicates? constructor-fields)
      (error "define-record-type: duplicate constructor field"
             constructor-fields))
  (let* ((field-names (map record-field-spec-name field-specs))
         (field-index (%record-name-index field-names)))
    (if (%record-duplicates? field-names field-index)
        (error "define-record-type: duplicate field name" field-names))
    (for-each
     (lambda (field)
       (if (not (if field-index
                    (hash-table-exists? field-index field)
                    (memq field field-names)))
           (error "define-record-type: constructor field is not a record field"
                  field)))
     constructor-fields)
    (let* ((accessors (map record-field-spec-accessor field-specs))
           (mutators (record-remove-false
                      (map record-field-spec-mutator field-specs)))
           (bindings (append (list type-name)
                             (if constructor-name (list constructor-name) '())
                             (list predicate-name)
                             accessors
                             mutators)))
      (if (record-duplicates? bindings)
          (error "define-record-type: duplicate generated binding" bindings))))
  #t)

;; Every procedure closes over the record type itself, captured when it is
;; defined, never over the public names: rebinding the type name, the
;; constructor or the predicate later cannot change what the others accept,
;; and a field or constructor argument named like any of them cannot capture
;; it. Field indexes are resolved once, at definition time, and each
;; procedure's captured values share one frame (a plain let, not let*), which
;; keeps their lookups short. The expansion is nothing but definitions, so it
;; can open a body.
(define-syntax define-record-type
  (syntax-rules ()
    ((define-record-type type-name
       (constructor-name constructor-field ...)
       predicate-name
       field-spec ...)
     (begin
       ;; Validated before anything is defined, so that a bad name is
       ;; reported as define-record-type's error, not define's. A definition
       ;; (of a name only this expansion can see) keeps the expansion all
       ;; definitions.
       (define spec-valid
         (validate-record-type-spec 'type-name
                                    'constructor-name
                                    '(constructor-field ...)
                                    'predicate-name
                                    '(field-spec ...)))
       (define type-name
         (%make-record-type 'type-name
                            (map record-field-spec-name '(field-spec ...))))
       (define constructor-name
         (let ((rtd type-name)
               (layout (%record-layout type-name '(constructor-field ...)
                                       'constructor-name)))
           (lambda (constructor-field ...)
             (%make-record rtd layout constructor-field ...))))
       (define predicate-name
         (let ((rtd type-name))
           (lambda (obj) (%record-of? obj rtd))))
       (%define-record-field type-name field-spec) ...))
    ((define-record-type type-name #f predicate-name field-spec ...)
     (begin
       (define spec-valid
         (validate-record-type-spec 'type-name #f '() 'predicate-name
                                    '(field-spec ...)))
       (define type-name
         (%make-record-type 'type-name
                            (map record-field-spec-name '(field-spec ...))))
       (define predicate-name
         (let ((rtd type-name))
           (lambda (obj) (%record-of? obj rtd))))
       (%define-record-field type-name field-spec) ...))
    ;; A bare constructor name takes every field, in order.
    ((define-record-type type-name constructor-name predicate-name
       (field-name . field-procedures) ...)
     (define-record-type type-name
       (constructor-name field-name ...)
       predicate-name
       (field-name . field-procedures) ...))))

;; The accessor and modifier are named after their bindings, as in MIT (the
;; letrec names them in both engines), and pass themselves to %record-ref and
;; %record-set! so that a wrong-type error names the procedure as MIT does.
(define-syntax %define-record-field
  (syntax-rules ()
    ((_ type-name (field-name accessor-name))
     (define accessor-name
       (let ((rtd type-name)
             (index (%record-type-field-index type-name 'field-name
                                              'accessor-name)))
         (letrec ((accessor-name
                   (lambda (obj) (%record-ref obj rtd index accessor-name))))
           accessor-name))))
    ((_ type-name (field-name accessor-name mutator-name))
     (begin
       (%define-record-field type-name (field-name accessor-name))
       (define mutator-name
         (let ((rtd type-name)
               (index (%record-type-field-index type-name 'field-name
                                                'mutator-name)))
           (letrec ((mutator-name
                     (lambda (obj value)
                       (%record-set! obj rtd index value mutator-name))))
             mutator-name)))))))

;;; ============================================================================
;;; MIT Scheme record procedures
;;; ============================================================================

;; record? is true of record instances, error objects (conditions), char-sets
;; and bytevector ports, as in MIT, but not of record types or promises.
(define record? %record?)
(define record-type? %record-type?)
(define record-type-descriptor %record-type-descriptor)
(define record-type-field-names %record-type-field-names)

;; MIT returns the name as a string, brackets included: "<point>".
(define (record-type-name record-type)
  (symbol->string (%record-type-name record-type)))

(define (make-record-type type-name field-names . options)
  (%make-record-type (if (string? type-name)
                         (string->symbol type-name)
                         type-name)
                     field-names))

;; The runtime's own record types can be inspected, but not built or changed
;; behind the stdlib's back.
(define (%require-open-record-type who record-type)
  (if (not (%record-type? record-type))
      (error (string-append who ": not a record type") record-type))
  (if (%record-type-sealed? record-type)
      (error (string-append who ": record type is not user-defined")
             record-type)))

;; A field procedure's name in MIT's style, for error messages: point-x for
;; field x of <point>, with a prefix and suffix for modifiers.
(define (%record-procedure-name prefix record-type field suffix)
  (let* ((name (symbol->string (%record-type-name record-type)))
         (n (string-length name))
         (bare (if (and (> n 2)
                        (char=? (string-ref name 0) #\<)
                        (char=? (string-ref name (- n 1)) #\>))
                   (substring name 1 (- n 1))
                   name)))
    (string->symbol
     (string-append prefix bare "-"
                    (if (symbol? field) (symbol->string field) "field")
                    suffix))))

;; Fields the constructor does not take are initialized to #f.
(define (record-constructor record-type . field-names)
  (%require-open-record-type "record-constructor" record-type)
  (if (> (length field-names) 1)
      (error "record-constructor: too many arguments"))
  (let* ((fields (if (pair? field-names)
                     (car field-names)
                     (%record-type-field-names record-type)))
         (layout (%record-layout record-type fields 'record-constructor)))
    ;; The common arities avoid apply.
    (case (length fields)
      ((0) (lambda () (%make-record record-type layout)))
      ((1) (lambda (a) (%make-record record-type layout a)))
      ((2) (lambda (a b) (%make-record record-type layout a b)))
      ((3) (lambda (a b c) (%make-record record-type layout a b c)))
      (else
       (lambda values
         (apply %make-record record-type layout values))))))

(define (record-predicate record-type)
  (if (not (%record-type? record-type))
      (error "record-predicate: not a record type" record-type))
  (lambda (obj) (%record-of? obj record-type)))

(define (record-accessor record-type field)
  (let* ((who (%record-procedure-name "" record-type field ""))
         (index (%record-type-field-index record-type field who)))
    (lambda (obj) (%record-ref obj record-type index who))))

(define (record-modifier record-type field)
  (%require-open-record-type "record-modifier" record-type)
  (let* ((who (%record-procedure-name "set-" record-type field "!"))
         (index (%record-type-field-index record-type field who)))
    (lambda (obj value) (%record-set! obj record-type index value who))))

;;; ============================================================================
;;; SRFI-26: Notation for Specializing Parameters (cut/cute)
;;; ============================================================================

;; cut creates a procedure by specializing some parameters of another procedure.
;; <> is a slot marker for parameters to be filled in later.
;; <...> is a rest-slot marker for remaining arguments.
;;
;; Examples:
;; (cut cons (+ a 1) <>)      => (lambda (x) (cons (+ a 1) x))
;; (cut list 1 <> 3 <> 5)     => (lambda (x y) (list 1 x 3 y 5))
;; (cut list 1 <> 3 <...>)    => (lambda (x . rest) (apply list 1 x 3 rest))
;; (cut list)                 => (lambda () (list))

(define-syntax cut
  (syntax-rules (<> <...>)
    ;; Entry point: start collecting
    ((cut slot-or-expr ...)
     (cut-helper () () (slot-or-expr ...)))))

(define-syntax cut-helper
  (syntax-rules (<> <...>)
    ;; Base case: no more slots/exprs, no rest-slot
    ((cut-helper (param ...) (arg ...) ())
     (lambda (param ...) (arg ...)))

    ;; Rest-slot at the end
    ((cut-helper (param ...) (arg ...) (<...>))
     (lambda (param ... . rest-args) (apply arg ... rest-args)))

    ;; Slot: add a fresh parameter. Explicit states avoid reusing one
    ;; introduced identifier for every <>.
    ((cut-helper () (arg ...) (<> . rest))
     (cut-helper (x1) (arg ... x1) rest))
    ((cut-helper (x1) (arg ...) (<> . rest))
     (cut-helper (x1 x2) (arg ... x2) rest))
    ((cut-helper (x1 x2) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3) (arg ... x3) rest))
    ((cut-helper (x1 x2 x3) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3 x4) (arg ... x4) rest))
    ((cut-helper (x1 x2 x3 x4) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3 x4 x5) (arg ... x5) rest))
    ((cut-helper (x1 x2 x3 x4 x5) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3 x4 x5 x6) (arg ... x6) rest))
    ((cut-helper (x1 x2 x3 x4 x5 x6) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3 x4 x5 x6 x7) (arg ... x7) rest))
    ((cut-helper (x1 x2 x3 x4 x5 x6 x7) (arg ...) (<> . rest))
     (cut-helper (x1 x2 x3 x4 x5 x6 x7 x8) (arg ... x8) rest))
    ((cut-helper (x1 x2 x3 x4 x5 x6 x7 x8) (arg ...) (<> . rest))
     (cut-extra (x1 x2 x3 x4 x5 x6 x7 x8) (arg ...)
                extra 0 (<> . rest)))

    ;; Expression: evaluate and add to args
    ((cut-helper (param ...) (arg ...) (expr . rest))
     (cut-helper (param ...) (arg ... expr) rest))))

;; Keep the first eight slots as ordinary formals.  Additional slots index
;; the rest arguments, avoiding a fixed expansion limit without requiring
;; the macro expander to manufacture arbitrarily many distinct identifiers.
(define-syntax cut-extra
  (syntax-rules (<> <...>)
    ((cut-extra (param ...) (arg ...) extra n ())
     (lambda (param ... . extra)
       (if (= (length extra) n)
           (arg ...)
           (error "cut: wrong number of arguments"))))
    ((cut-extra (param ...) (arg ...) extra n (<...>))
     (lambda (param ... . extra)
       (if (>= (length extra) n)
           (apply arg ... (list-tail extra n))
           (error "cut: too few arguments"))))
    ((cut-extra (param ...) (arg ...) extra n (<> . rest))
     (cut-extra (param ...) (arg ... (list-ref extra n))
                extra (+ n 1) rest))
    ((cut-extra (param ...) (arg ...) extra n (expr . rest))
     (cut-extra (param ...) (arg ... expr) extra n rest))))

;; cute is like cut but evaluates non-slot expressions at definition time
;; (not at call time like cut does).
;;
;; Example:
;; (cute cons (+ a 1) <>) evaluates (+ a 1) once when cute form is evaluated,
;; while (cut cons (+ a 1) <>) evaluates it on each call.

(define-syntax cute
  (syntax-rules (<> <...>)
    ;; Entry point: start collecting
    ((cute slot-or-expr ...)
     (cute-helper () () (slot-or-expr ...)))))

(define-syntax cute-helper
  (syntax-rules (<> <...>)
    ;; Base case: no more slots/exprs, no rest-slot
    ((cute-helper (param ...) (arg ...) ())
     (lambda (param ...) (arg ...)))

    ;; Rest-slot at the end
    ((cute-helper (param ...) (arg ...) (<...>))
     (lambda (param ... . rest-args) (apply arg ... rest-args)))

    ;; Slot: add a fresh parameter. Explicit states avoid reusing one
    ;; introduced identifier for every <>.
    ((cute-helper () (arg ...) (<> . rest))
     (cute-helper (x1) (arg ... x1) rest))
    ((cute-helper (x1) (arg ...) (<> . rest))
     (cute-helper (x1 x2) (arg ... x2) rest))
    ((cute-helper (x1 x2) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3) (arg ... x3) rest))
    ((cute-helper (x1 x2 x3) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3 x4) (arg ... x4) rest))
    ((cute-helper (x1 x2 x3 x4) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3 x4 x5) (arg ... x5) rest))
    ((cute-helper (x1 x2 x3 x4 x5) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3 x4 x5 x6) (arg ... x6) rest))
    ((cute-helper (x1 x2 x3 x4 x5 x6) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3 x4 x5 x6 x7) (arg ... x7) rest))
    ((cute-helper (x1 x2 x3 x4 x5 x6 x7) (arg ...) (<> . rest))
     (cute-helper (x1 x2 x3 x4 x5 x6 x7 x8) (arg ... x8) rest))
    ((cute-helper (x1 x2 x3 x4 x5 x6 x7 x8) (arg ...) (<> . rest))
     (cute-extra (x1 x2 x3 x4 x5 x6 x7 x8) (arg ...)
                 extra 0 (<> . rest)))

    ;; Expression: wrap in a let to evaluate once, using nested approach
    ((cute-helper (param ...) (arg ...) (expr . rest))
     (let ((tmp expr))
       (cute-helper (param ...) (arg ... tmp) rest)))))

(define-syntax cute-extra
  (syntax-rules (<> <...>)
    ((cute-extra (param ...) (arg ...) extra n ())
     (lambda (param ... . extra)
       (if (= (length extra) n)
           (arg ...)
           (error "cute: wrong number of arguments"))))
    ((cute-extra (param ...) (arg ...) extra n (<...>))
     (lambda (param ... . extra)
       (if (>= (length extra) n)
           (apply arg ... (list-tail extra n))
           (error "cute: too few arguments"))))
    ((cute-extra (param ...) (arg ...) extra n (<> . rest))
     (cute-extra (param ...) (arg ... (list-ref extra n))
                 extra (+ n 1) rest))
    ((cute-extra (param ...) (arg ...) extra n (expr . rest))
     (let ((tmp expr))
       (cute-extra (param ...) (arg ... tmp) extra n rest)))))

;;; ============================================================================
;;; Sort Utilities
;;; ============================================================================

; Tail-recursive merge.  The natural (cons x (loop ...)) formulation recurses
; once per merged element, so the final merge of a 100000-element sort blew
; the VM call stack outright.  Accumulating reversed and unwinding at the end
; runs in constant stack depth.  Taking from `right` only when it is strictly
; less than `left` is what makes the sort stable; preserve that comparison.
; Private: skips the argument validation, so merge-sort does not re-walk both
; halves at every node of the merge tree (which was O(n log n) extra walks).
; `unwind` is an internal define on purpose, and it is the faster choice, not
; merely the tidier one: as a top-level helper it would be resolved through
; the global frame - a ~950-entry alist - on every one of the ~2n calls
; merge-sort makes, which measured 3.9s against 2.4s for a 30000-element sort.
; The public append-reverse is not usable here either, since it would
; revalidate a list this procedure just built itself, at every node.
(define (%merge-nocheck less? left right)
  (define (unwind acc tail)
    (cond ((null? acc) tail)
          ((null? (cdr acc)) (cons (car acc) tail))
          (else (unwind (cddr acc) (cons (cadr acc) (cons (car acc) tail))))))
  (let loop ((left left) (right right) (acc '()))
    (cond ((null? left) (unwind acc right))
          ((null? right) (unwind acc left))
          ((less? (car right) (car left))
           (loop left (cdr right) (cons (car right) acc)))
          (else
           (loop (cdr left) right (cons (car left) acc))))))

(define (merge less? left right)
  (%require-proper-list "merge" left)
  (%require-proper-list "merge" right)
  (%merge-nocheck less? left right))

(define list-sort
  (let ((native-less <) (native-greater >)
        (native-string-less string<?) (native-string-greater string>?))
   (define (list-sort less? lst . maybe-key)
  (if (not (procedure? less?))
      (error "list-sort: expected comparison procedure"))
  (%require-proper-list "list-sort" lst)
  (if (and (pair? maybe-key) (pair? (cdr maybe-key)))
      (error "list-sort: too many arguments"))
  ; Native sorts for the common comparators, when every element suits them.
  (or (and (null? maybe-key)
           (cond ((or (eq? less? native-less) (eq? less? native-greater))
                  (%sort-fixnums lst (eq? less? native-greater)))
                 ((or (eq? less? native-string-less) (eq? less? native-string-greater))
                  (%sort-strings lst (eq? less? native-string-greater)))
                 (else #f)))
  (let ((key (if (null? maybe-key) (lambda (x) x) (car maybe-key))))
    (if (not (procedure? key))
        (error "list-sort: expected key procedure"))
    ; With no key argument the wrapper would be (less? (identity a)
    ; (identity b)) - three procedure calls per comparison instead of one,
    ; on the innermost loop of the sort. Use less? directly instead.
    (let ((compare (if (null? maybe-key)
                       less?
                       (lambda (a b) (less? (key a) (key b))))))
      ; Sort the first n elements of xs, returning (sorted . remaining).
      ; Counting once and recursing on lengths avoids copying each half out
      ; (a cons plus a reverse per element per level). The tail comes back
      ; in the result rather than through a mutable variable so that a
      ; continuation captured in `compare` can be re-entered safely.
      (let ()
        (define (sort-n xs n)
          (cond ((= n 1)
                 (cons (list (car xs)) (cdr xs)))
                ((= n 2)
                 (let ((a (car xs)) (b (cadr xs)))
                   (cons (if (compare b a) (list b a) (list a b))
                         (cddr xs))))
                (else
                 (let* ((half (quotient n 2))
                        (left (sort-n xs half))
                        (right (sort-n (cdr left) (- n half))))
                   (cons (%merge-nocheck compare (car left) (car right))
                         (cdr right))))))
        (let ((n (length lst)))
          (if (= n 0)
              '()
              (car (sort-n lst n)))))))))
   list-sort))

(define vector-sort
  (let ((native-less <) (native-greater >)
        (native-string-less string<?) (native-string-greater string>?))
    ; A comparator can mutate vec or resume a captured continuation. Read
    ; from a snapshot and merge immutable runs as in list-sort, so re-entry
    ; never sees a partially overwritten run or a previously returned vector.
    (define (sort-vector compare vec)
      (let* ((n (vector-length vec)) (src (%vector-slice vec 0 n)))
        (define (sort-range lo len)
          (cond ((= len 1) (list (vector-ref src lo)))
                ((= len 2)
                 (let ((a (vector-ref src lo)) (b (vector-ref src (+ lo 1))))
                   (if (compare b a) (list b a) (list a b))))
                (else
                 (let* ((half (quotient len 2))
                        (left (sort-range lo half))
                        (right (sort-range (+ lo half) (- len half))))
                   (%merge-nocheck compare left right)))))
        (if (or (= n 0) (= n 1)) src (list->vector (sort-range 0 n)))))
    (named-lambda (vector-sort less? vec . maybe-key)
      (if (and (pair? maybe-key) (pair? (cdr maybe-key)))
          (error "vector-sort: too many arguments"))
      (if (not (vector? vec)) (%wrong-type-at "vector->list" vec 1))
      (if (not (procedure? less?))
          (error "list-sort: expected comparison procedure"))
      (if (and (pair? maybe-key) (not (procedure? (car maybe-key))))
          (error "list-sort: expected key procedure"))
      (or (and (null? maybe-key)
               (cond ((or (eq? less? native-less) (eq? less? native-greater))
                      (%sort-fixnums vec (eq? less? native-greater)))
                     ((or (eq? less? native-string-less) (eq? less? native-string-greater))
                      (%sort-strings vec (eq? less? native-string-greater)))
                     (else #f)))
          (sort-vector (if (null? maybe-key)
                           less?
                           (let ((key (car maybe-key)))
                             (lambda (a b) (less? (key a) (key b)))))
                       vec)))))

(define (stable-sort sequence less? . maybe-key)
  (if (and (pair? maybe-key) (pair? (cdr maybe-key)))
      (error "stable-sort: too many arguments"))
  (cond ((vector? sequence)
         (apply vector-sort less? sequence maybe-key))
        ((list? sequence) (apply list-sort less? sequence maybe-key))
        ; MIT converts a list to a vector first, and reports it there.
        (else (list->vector sequence))))

(define sort stable-sort)

(define (vector-sort! less? vec . maybe-key)
  (if (and (pair? maybe-key) (pair? (cdr maybe-key)))
      (error "vector-sort!: too many arguments"))
  (let ((sorted (apply vector-sort less? vec maybe-key)))
    (%vector-copy-range! vec 0 sorted 0 (vector-length sorted))
    vec))

(define (sort! sequence less? . maybe-key)
  (if (and (pair? maybe-key) (pair? (cdr maybe-key)))
      (error "sort!: too many arguments"))
  (if (vector? sequence)
      (apply vector-sort! less? sequence maybe-key)
      (error "sort!: expected vector")))

;;; ============================================================================
; MIT-compatible names.  The stable merge-sort implementation is used for
; both public non-destructive algorithms in this compact runtime.
(define (merge-sort sequence less? . maybe-key)
  (apply stable-sort sequence less? maybe-key))
(define (quick-sort sequence less? . maybe-key)
  (apply stable-sort sequence less? maybe-key))
(define merge-sort! sort!)
(define quick-sort! sort!)

;;; Format (SRFI-28 basic format strings)
;;; ============================================================================

;; format - formatted output
;; Supports: ~a, ~s, ~d, ~x, ~o, ~b, ~r, ~c, ~%, ~&, ~_
;; A format string as the first argument uses SRFI-28's string-returning
;; interface.  The MIT-compatible destination interface also accepts:
;;   #f - return string
;;   #t - output to current-output-port, return unspecified
;;   port - output to port, return unspecified
(define (%format-with-destination dest fmt . args)
  (define (require-arg args directive)
    (if (null? args)
        (error (string-append "format: not enough arguments for ~" directive))
        (car args)))

  (define (format-radix args radix directive port)
    (let ((arg (require-arg args directive)))
      (display (number->string arg radix) port)
      (cdr args)))

  (define (format-to-string)
    (let ((out (open-output-string)))
      (format-to-port out)
      (get-output-string out)))

  ; Scan an optional decimal radix parameter between ~ and the directive
  ; letter (e.g. ~16r), returning (values radix-or-#f index-after-digits).
  (define (scan-radix-param i)
    (let loop ((j i) (n #f))
      (if (and (< j (string-length fmt)) (char-numeric? (string-ref fmt j)))
          (loop (+ j 1)
                (+ (* (or n 0) 10) (digit-value (string-ref fmt j))))
          (values n j))))

  (define (format-to-port port)
    (let loop ((i 0) (args args))
      (if (< i (string-length fmt))
          (let ((c (string-ref fmt i)))
            (if (char=? c #\~)
                (if (< (+ i 1) (string-length fmt))
                    (call-with-values
                      (lambda () (scan-radix-param (+ i 1)))
                      (lambda (radix-param j)
                        (if (>= j (string-length fmt))
                            (error "format: incomplete escape at end of string")
                            (let ((directive (string-ref fmt j))
                                  (next (+ j 1)))
                      (cond
                        ((or (char=? directive #\a) (char=? directive #\A))
                         (display (require-arg args "a") port)
                         (loop next (cdr args)))
                        ((or (char=? directive #\s) (char=? directive #\S))
                         (write (require-arg args "s") port)
                         (loop next (cdr args)))
                        ((or (char=? directive #\d) (char=? directive #\D))
                         (loop next (format-radix args 10 "d" port)))
                        ((or (char=? directive #\x) (char=? directive #\X))
                         (loop next (format-radix args 16 "x" port)))
                        ((or (char=? directive #\o) (char=? directive #\O))
                         (loop next (format-radix args 8 "o" port)))
                        ((or (char=? directive #\b) (char=? directive #\B))
                         (loop next (format-radix args 2 "b" port)))
                        ((or (char=? directive #\r) (char=? directive #\R))
                         ; ~NNr prints in radix NN (e.g. ~16r for hex);
                         ; bare ~r defaults to radix 10, like ~d
                         (loop next
                               (format-radix args (or radix-param 10) "r"
                                            port)))
                        ((or (char=? directive #\c) (char=? directive #\C))
                         (let ((arg (require-arg args "c")))
                           (if (char? arg)
                               (write-char arg port)
                               (error "format: ~c expects a character"))
                           (loop next (cdr args))))
                        ((char=? directive #\%)
                         (newline port)
                         (loop next args))
                        ((char=? directive #\&)
                         (newline port)
                         (loop next args))
                        ((char=? directive #\_)
                         (write-char #\space port)
                         (loop next args))
                        ((char=? directive #\~)
                         (write-char #\~ port)
                         (loop next args))
                        (else
                         (error "format: unknown directive" directive)))))))
                    (error "format: incomplete escape at end of string"))
                (begin
                  (write-char c port)
                  (loop (+ i 1) args))))
          #t)))

  (cond
    ((eq? dest #f) (format-to-string))
    ((eq? dest #t) (format-to-port (current-output-port)))
    ((output-port? dest) (format-to-port dest))
    (else (error "format: invalid destination" dest))))

(define (format first . rest)
  (if (string? first)
      (apply %format-with-destination #f first rest)
      (apply %format-with-destination first rest)))

;;; ============================================================================
;;; String Utilities
;;; ============================================================================

(define (unicode-char . codes)
  (list->string (map integer->char codes)))

;;; ============================================================================
;;; Character sets (MIT/GNU Scheme character-set operations)
;;; ============================================================================

; Character sets are records with a kind and a payload.  Finite sets built
; from characters, strings, and ranges (kind ranges) use a sorted, disjoint
; range list.  Unicode property sets and set combinations (kind predicate) use
; a predicate payload so construction does not eagerly allocate a
; million-code-point table.  Only this file builds them, so a char-set is
; well-formed by construction.
(define %char-code-limit #x110000)

(define %char-set-type
  (%make-record-type 'char-set '(kind payload index) '(sealed)))
; equal? (and so equal hash tables) compares char-sets by kind and payload.
(%register-builtin-record-type! 'char-set %char-set-type)

(define (%make-char-set kind payload)
  ; Start with the payload itself so a small finite lookup reads one field.
  (%make-record %char-set-type #f kind payload payload))

(define (%char-set-kind set)
  (%record-ref set %char-set-type 0 'char-set))

(define (%char-set-payload set)
  (%record-ref set %char-set-type 1 'char-set))

(define (%char-set-range-well-formed? element)
  (and (pair? element)
       (not (pair? (cdr element)))
       (integer? (car element))
       (exact? (car element))
       (integer? (cdr element))
       (exact? (cdr element))
       (>= (car element) 0)
       (<= (car element) (cdr element))
       (<= (cdr element) %char-code-limit)))

(define (char-set? obj)
  (%record-of? obj %char-set-type))

(define (%require-char-set who obj)
  (if (char-set? obj)
      obj
      (error (string-append who ": expected character set"))))

(define (%char-set-range-insert ranges start end)
  (if (= start end)
      ranges
      (let loop ((ranges ranges) (start start) (end end) (prefix '()))
        (cond
          ((or (null? ranges) (< end (caar ranges)))
           ; PREFIX is a private spine, so link it back in reverse order.
           (let finish ((prefix prefix) (tail (cons (cons start end) ranges)))
             (if (null? prefix)
                 tail
                 (let ((next (cdr prefix)))
                   (set-cdr! prefix tail)
                   (finish next prefix)))))
          ((> start (cdar ranges))
           (loop (cdr ranges) start end (cons (car ranges) prefix)))
          (else
           (loop (cdr ranges) (min start (caar ranges))
                 (max end (cdar ranges)) prefix))))))

; Build canonical ranges from distinct code points.
(define (%char-set-note-code seen code codes)
  (if (hash-table-exists? seen code)
      codes
      (begin (hash-table-set! seen code #t)
             (cons code codes))))

(define (%char-set-from-codes codes)
  (let loop ((codes (list-sort < codes)) (start #f) (end #f) (ranges '()))
    (cond ((null? codes)
           (%make-char-set 'ranges
                           (reverse (if start (cons (cons start end) ranges)
                                        ranges))))
          ((not start)
           (loop (cdr codes) (car codes) (+ (car codes) 1) ranges))
          ((= (car codes) end)
           (loop (cdr codes) start (+ end 1) ranges))
          (else
           (loop (cdr codes) (car codes) (+ (car codes) 1)
                 (cons (cons start end) ranges))))))

(define (%char-set-from-string string)
  (let ((seen (make-strong-eqv-hash-table))
        (length (string-length string)))
    (let loop ((i 0) (codes '()))
      (if (= i length)
          (%char-set-from-codes codes)
          (loop (+ i 1)
                (%char-set-note-code seen
                                     (char->integer (string-ref string i))
                                     codes))))))

; Merge arbitrary finite ranges in O(n log n), coalescing touching and
; overlapping ranges and discarding empty ones.
(define (%char-set-normalize-ranges ranges)
  (let loop ((rest (list-sort (lambda (a b) (< (car a) (car b))) ranges))
             (start #f) (end #f) (out '()))
    (if (null? rest)
        (reverse (if start (cons (cons start end) out) out))
        (let ((a (caar rest)) (b (cdar rest)))
          (cond ((= a b) (loop (cdr rest) start end out))
                ((not start) (loop (cdr rest) a b out))
                ((<= a end) (loop (cdr rest) start (max end b) out))
                (else (loop (cdr rest) a b (cons (cons start end) out))))))))

(define (%char-set-collect-ranges ranges out)
  (if (null? ranges)
      out
      (%char-set-collect-ranges (cdr ranges) (cons (car ranges) out))))

(define (%char-set-range-element? code element)
  (and (%char-set-range-well-formed? element)
       (>= code (car element))
       (< code (cdr element))))

(define (%char-set-code-point->char code)
  ; Vesper intentionally rejects surrogate characters in integer->char, so
  ; property predicates treat those code points as absent rather than
  ; attempting to construct an invalid character.
  (if (or (and (>= code #xD800) (< code #xE000))
          (>= code %char-code-limit))
      #f
      (integer->char code)))

(define (%unicode-code-point? code)
  (and (>= code 0)
       (< code %char-code-limit)
       (or (< code #xD800)
           (>= code #xE000))
       (%unicode-assigned? (integer->char code))))

(define (%char-set-named-predicate name)
  (cond
    ((eq? name 'alphabetic)
     (lambda (ch) (and ch (char-alphabetic? ch))))
    ((eq? name 'alphanumeric)
     (lambda (ch) (and ch (or (char-alphabetic? ch) (char-numeric? ch)))))
    ((eq? name 'cased)
     (lambda (ch)
       (and ch (or (char-upper-case? ch) (char-lower-case? ch)
                   (char-in-set? ch char-set:title-case)))))
    ((eq? name 'lower-case)
     (lambda (ch) (and ch (char-lower-case? ch))))
    ((eq? name 'numeric)
     (lambda (ch) (and ch (char-numeric? ch))))
    ((eq? name 'upper-case)
     (lambda (ch) (and ch (char-upper-case? ch))))
    ((eq? name 'whitespace)
     (lambda (ch) (and ch (char-whitespace? ch))))
    ((eq? name 'unicode)
     (lambda (ch)
       (and ch (%unicode-code-point? (char->integer ch)))))
    (else #f)))

(define (%char-set-element-member? code element)
  (cond
    ((char? element) (= code (char->integer element)))
    ((and (integer? element) (exact? element)
          (>= element 0) (< element %char-code-limit))
     (= code element))
    ((string? element)
     (let loop ((i 0))
       (and (< i (string-length element))
            (or (= code (char->integer (string-ref element i)))
                (loop (+ i 1))))))
    ((char-set? element) (code-point-in-set? code element))
    ((and (pair? element) (not (pair? (cdr element))))
     (%char-set-range-element? code element))
    ((symbol? element)
     (let ((pred (%char-set-named-predicate element)))
       (and pred (pred (%char-set-code-point->char code)))))
    (else #f)))

(define (%char-set-finite-element-range element)
  (cond
    ((char? element)
     (list (cons (char->integer element) (+ (char->integer element) 1))))
    ((and (integer? element) (exact? element)
          (>= element 0) (< element %char-code-limit))
     (list (cons element (+ element 1))))
    ((and (pair? element) (not (pair? (cdr element))))
     (if (and (integer? (car element)) (exact? (car element))
              (integer? (cdr element)) (exact? (cdr element))
              (>= (car element) 0)
              (<= (car element) (cdr element))
              (<= (cdr element) %char-code-limit))
         (list element)
         (error "char-set: invalid code-point range")))
    ((string? element)
     (%char-set-payload (%char-set-from-string element)))
    ((char-set? element)
     (if (eq? (%char-set-kind element) 'ranges)
         (%char-set-payload element)
         #f))
    (else #f)))

(define (char-set . elements)
  (for-each
    (lambda (element)
      (cond ((symbol? element)
             (if (not (%char-set-named-predicate element))
                 (error "char-set: unknown character-set name" element)))
            ((or (char? element) (string? element) (char-set? element)
                 (and (integer? element) (exact? element)
                      (>= element 0) (< element %char-code-limit)))
             #t)
            ((pair? element)
             (if (not (%char-set-range-well-formed? element))
                 (error "char-set: invalid code-point range" element)))
            (else (error "char-set: invalid element" element))))
    elements)
  (let has-predicate? ((xs elements))
    (if (null? xs)
        (let loop ((xs elements) (ranges '()))
          (if (null? xs)
              (%make-char-set 'ranges (%char-set-normalize-ranges ranges))
              (loop (cdr xs)
                    (%char-set-collect-ranges
                     (%char-set-finite-element-range (car xs)) ranges))))
        (if (or (symbol? (car xs))
                (and (char-set? (car xs))
                     (eq? (%char-set-kind (car xs)) 'predicate)))
            (let ((saved-elements
                   (map (lambda (element)
                          (cond ((string? element) (string-copy element))
                                ((pair? element) (cons (car element)
                                                       (cdr element)))
                                (else element)))
                        elements)))
              (%make-char-set
               'predicate
               (lambda (code)
                 (let scan ((ys saved-elements))
                   (and (pair? ys)
                        (or (%char-set-element-member? code (car ys))
                            (scan (cdr ys))))))))
            (has-predicate? (cdr xs))))))

(define (char-set* elements)
  (%require-proper-list "char-set*" elements)
  (apply char-set elements))

; Index the canonical half-open ranges by reference.  No set operation
; changes a finite set in place, including the linear-update procedures.
(define (%char-set-index-contains? index code)
  (let loop ((lo 0) (hi (vector-length index)))
    (and (< lo hi)
         (let* ((mid (quotient (+ lo hi) 2))
                (range (vector-ref index mid)))
           (cond ((< code (car range)) (loop lo mid))
                 ((>= code (cdr range)) (loop (+ mid 1) hi))
                 (else #t))))))

(define (code-point-in-set? code set)
  (%require-char-set "code-point-in-set?" set)
  (if (or (not (integer? code)) (not (exact? code))
          (< code 0) (>= code %char-code-limit))
      (error "code-point-in-set?: expected Unicode code point"))
  (if (eq? (%char-set-kind set) 'predicate)
      ((%char-set-payload set) code)
      (let ((index (%record-ref set %char-set-type 2 'char-set)))
        (if (vector? index)
            (%char-set-index-contains? index code)
            ; Avoid building an index for small sets and early hits.
            (let loop ((ranges index) (remaining 4))
              (cond ((null? ranges) #f)
                    ((< code (caar ranges)) #f)
                    ((< code (cdar ranges)) #t)
                    ((zero? remaining)
                     (let ((vec (list->vector index)))
                       (%record-set! set %char-set-type 2 vec 'char-set)
                       (%char-set-index-contains? vec code)))
                    (else (loop (cdr ranges) (- remaining 1)))))))))

(define (char-in-set? char set)
  (%require-char-set "char-in-set?" set)
  (if (not (char? char))
      (error "char-in-set?: expected character"))
  (code-point-in-set? (char->integer char) set))

(define (char-set-predicate set)
  (%require-char-set "char-set-predicate" set)
  (lambda (char)
    (and (char? char) (char-in-set? char set))))

(define (compute-char-set predicate)
  (if (not (procedure? predicate))
      (error "compute-char-set: expected predicate"))
  (let loop ((code 0) (ranges '()) (start #f))
    (if (= code %char-code-limit)
        (%make-char-set 'ranges
                        (reverse (if start (cons (cons start code) ranges)
                                     ranges)))
        (let ((char (%char-set-code-point->char code)))
          (if (not char)
              (if start
                  (loop (+ code 1)
                        (cons (cons start code) ranges)
                        #f)
                  (loop (+ code 1) ranges #f))
              (let ((member? (predicate char)))
                (if member?
                    (if start
                        (loop (+ code 1) ranges start)
                        (loop (+ code 1) ranges code))
                    (if start
                        (loop (+ code 1)
                              (cons (cons start code) ranges)
                              #f)
                        (loop (+ code 1) ranges #f)))))))))

(define (char-set->code-points set)
  (%require-char-set "char-set->code-points" set)
  (if (eq? (%char-set-kind set) 'predicate)
      (char-set->code-points
       (compute-char-set (lambda (char) ((%char-set-payload set)
                                         (char->integer char)))))
      (let loop ((ranges (%char-set-payload set)) (out '()))
        (if (null? ranges)
            (reverse out)
            (let ((range (car ranges)))
              (loop (cdr ranges)
                    (cons (if (= (+ (car range) 1) (cdr range))
                              (car range)
                              ; Do not expose the set's mutable range pair.
                              (cons (car range) (cdr range)))
                          out)))))))

(define (char-set=? . sets)
  (if (or (null? sets) (null? (cdr sets)))
      #t
      (let ((first (car sets)))
        (%require-char-set "char-set=?" first)
        (let loop ((rest (cdr sets)))
          (if (null? rest)
              #t
              (let ((other (car rest)))
                (%require-char-set "char-set=?" other)
                (and (cond ((eq? first other) #t)
                           ((and (%char-set-finite? first)
                                 (%char-set-finite? other))
                            (equal? (%char-set-payload first)
                                    (%char-set-payload other)))
                           ((and (%char-set-finite? first)
                                 (null? (%char-set-payload first)))
                            (not (%char-set-next-code other 0)))
                           ((and (%char-set-finite? other)
                                 (null? (%char-set-payload other)))
                            (not (%char-set-next-code first 0)))
                           (else (equal? (char-set->code-points first)
                                         (char-set->code-points other))))
                     (loop (cdr rest)))))))))

(define (char-set-invert set)
  (%require-char-set "char-set-invert" set)
  (%make-char-set 'predicate
                  (lambda (code) (not (code-point-in-set? code set)))))

; Set operations whose result is bounded by a finite (range-based) argument
; enumerate that argument's members and stay range-based.  A predicate
; result would make every later enumeration (char-set-size, char-set->list,
; char-set=, ...) test all 0x110000 code points.
(define (%char-set-finite? set)
  (eq? (%char-set-kind set) 'ranges))

(define (%char-set-ranges-size ranges)
  (let loop ((ranges ranges) (n 0))
    (if (null? ranges)
        n
        (loop (cdr ranges) (+ n (- (cdar ranges) (caar ranges)))))))

; The members of the sorted range list RANGES that satisfy KEEP?, as a
; range-based character set.
(define (%char-set-filter-ranges ranges keep?)
  (let loop ((ranges ranges) (out '()) (start #f) (end #f))
    (if (null? ranges)
        (%make-char-set 'ranges
                        (reverse (if start (cons (cons start end) out) out)))
        (let scan ((code (caar ranges)) (out out) (start start) (end end))
          (cond ((= code (cdar ranges))
                 (loop (cdr ranges) out start end))
                ((not (keep? code))
                 (scan (+ code 1) out start end))
                ((and start (= code end))
                 (scan (+ code 1) out start (+ code 1)))
                (else
                 (scan (+ code 1)
                       (if start (cons (cons start end) out) out)
                       code
                       (+ code 1))))))))

;; Combine sorted, disjoint half-open range lists in linear
;; time, retaining the canonical range representation.
(define (%char-set-ranges-union left right)
  (let loop ((left left) (right right) (start #f) (end #f) (out '()))
    (if (and (null? left) (null? right))
        (reverse (if start (cons (cons start end) out) out))
        (let* ((take-left? (or (null? right)
                               (and (pair? left) (<= (caar left) (caar right)))))
               (range (if take-left? (car left) (car right)))
               (next-left (if take-left? (cdr left) left))
               (next-right (if take-left? right (cdr right)))
               (a (car range)) (b (cdr range)))
          (cond ((not start) (loop next-left next-right a b out))
                ((<= a end) (loop next-left next-right start (max end b) out))
                (else (loop next-left next-right a b
                            (cons (cons start end) out))))))))

(define (%char-set-ranges-intersection left right)
  (let loop ((left left) (right right) (out '()))
    (if (or (null? left) (null? right))
        (reverse out)
        (let* ((a (car left)) (b (car right))
               (start (max (car a) (car b)))
               (end (min (cdr a) (cdr b)))
               (out (if (< start end) (cons (cons start end) out) out)))
          (cond ((< (cdr a) (cdr b)) (loop (cdr left) right out))
                ((> (cdr a) (cdr b)) (loop left (cdr right) out))
                (else (loop (cdr left) (cdr right) out)))))))

(define (%char-set-ranges-difference left right)
  (let loop ((left left) (right right) (out '()))
    (cond ((null? left) (reverse out))
          ((null? right) (append-reverse out left))
          ((<= (cdar right) (caar left)) (loop left (cdr right) out))
          ((>= (caar right) (cdar left))
           (loop (cdr left) right (cons (car left) out)))
          (else
           (let* ((a (car left)) (b (car right))
                  (out (if (< (car a) (car b))
                           (cons (cons (car a) (car b)) out)
                           out)))
             (if (>= (cdr b) (cdr a))
                 (loop (cdr left) right out)
                 (loop (cons (cons (cdr b) (cdr a)) (cdr left))
                       (cdr right) out)))))))

(define (%char-set-intersect-finite sets)
  (let loop ((ranges (%char-set-payload (car sets))) (rest (cdr sets)))
    (if (or (null? rest) (null? ranges))
        ranges
        (loop (%char-set-ranges-intersection ranges
                                             (%char-set-payload (car rest)))
              (cdr rest)))))

(define (%char-set-subtract-finite ranges sets)
  (let loop ((ranges ranges) (sets sets))
    (cond ((or (null? sets) (null? ranges)) ranges)
          ((%char-set-finite? (car sets))
           (loop (%char-set-ranges-difference ranges
                                              (%char-set-payload (car sets)))
                 (cdr sets)))
          (else (loop ranges (cdr sets))))))

(define (char-set-union . sets)
  (%require-proper-list "char-set-union" sets)
  (if (null? sets)
      char-set:empty
      (begin
        (for-each (lambda (set) (%require-char-set "char-set-union" set))
                  sets)
        ; A union of finite sets is the merge of their range lists.
        (if (every %char-set-finite? sets)
            (%make-char-set
             'ranges
             (cond ((null? (cdr sets)) (%char-set-payload (car sets)))
                   ((null? (cddr sets))
                    (%char-set-ranges-union (%char-set-payload (car sets))
                                            (%char-set-payload (cadr sets))))
                   (else
                    (%char-set-normalize-ranges
                     (fold (lambda (set acc)
                             (%char-set-collect-ranges (%char-set-payload set)
                                                       acc))
                           '() sets)))))
        (%make-char-set 'predicate
                        (lambda (code)
                          (any (lambda (set) (code-point-in-set? code set))
                               sets)))))))

(define (char-set-intersection . sets)
  (%require-proper-list "char-set-intersection" sets)
  (if (null? sets)
      char-set:full
      (begin
        (for-each (lambda (set) (%require-char-set "char-set-intersection" set))
                  sets)
        (let ((finite (filter %char-set-finite? sets)))
          (cond ((every %char-set-finite? sets)
                 (%make-char-set
                  'ranges
                  (%char-set-intersect-finite sets)))
                ((null? finite)
                 (%make-char-set 'predicate
                                 (lambda (code)
                                   (every (lambda (set)
                                            (code-point-in-set? code set))
                                          sets))))
                (else
                 ; Intersect finite ranges before testing predicate sets.
                 (let ((candidates (%char-set-intersect-finite finite))
                       (predicates (filter (lambda (set)
                                             (not (%char-set-finite? set)))
                                           sets)))
                   (%char-set-filter-ranges
                    candidates
                    (lambda (code)
                      (every (lambda (set)
                               (code-point-in-set? code set))
                             predicates))))))))))

(define (char-set-difference first . rest)
  (%require-char-set "char-set-difference" first)
  (for-each (lambda (set) (%require-char-set "char-set-difference" set))
            rest)
  (let ((keep? (lambda (code)
                 (every (lambda (set) (not (code-point-in-set? code set)))
                        rest))))
    (if (%char-set-finite? first)
        (let ((ranges (%char-set-subtract-finite (%char-set-payload first) rest))
              (predicates (filter (lambda (set) (not (%char-set-finite? set)))
                                  rest)))
          (if (null? predicates)
              (%make-char-set 'ranges ranges)
              (%char-set-filter-ranges
               ranges (lambda (code)
                        (every (lambda (set) (not (code-point-in-set? code set)))
                               predicates)))))
        (%make-char-set 'predicate
                        (lambda (code)
                          (and (code-point-in-set? code first)
                               (keep? code)))))))

(define (char-set-union* sets)
  (%require-proper-list "char-set-union*" sets)
  (apply char-set-union sets))

(define (char-set-intersection* sets)
  (%require-proper-list "char-set-intersection*" sets)
  (apply char-set-intersection sets))

(define char-set:empty (%make-char-set 'ranges '()))
(define char-set:full
  (%make-char-set 'predicate (lambda (code) #t)))

(define char-set:alphabetic
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (char-alphabetic? char))))))
(define char-set:numeric
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (char-numeric? char))))))
(define char-set:whitespace
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (char-whitespace? char))))))
(define char-set:not-whitespace
  (char-set-difference char-set:full char-set:whitespace))
(define char-set:upper-case
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (char-upper-case? char))))))
(define char-set:lower-case
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (char-lower-case? char))))))
(define char-set:alphanumeric
  (char-set-union char-set:alphabetic char-set:numeric))

; Additional SRFI-14 standard sets whose definitions are expressible using
; the character predicates and scalar range supported by this runtime.
(define char-set:letter char-set:alphabetic)
(define char-set:digit char-set:numeric)
(define char-set:letter+digit char-set:alphanumeric)
(define char-set:ascii (char-set (cons 0 128)))
(define char-set:blank (char-set #\space #\tab))
(define char-set:hex-digit
  (char-set "0123456789abcdefABCDEF"))

; The remaining SRFI-14 standard sets.  The runtime does not expose the full
; Unicode general-category table, so the sets whose definitions require those
; categories use the portable ASCII/control definitions from SRFI-14 while
; composing with the runtime's Unicode-aware base sets where available.
(define char-set:title-case
  (char-set 453 456 459 498
            (cons 8072 8080) (cons 8088 8096) (cons 8104 8112)
            8124 8140 8188))
(define char-set:punctuation
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (%unicode-punctuation? char))))))
(define char-set:symbol
  (%make-char-set 'predicate
                  (lambda (code)
                    (let ((char (%char-set-code-point->char code)))
                      (and char (%unicode-symbol? char))))))
(define char-set:graphic
  (char-set-union char-set:letter char-set:digit
                  char-set:punctuation char-set:symbol))
(define char-set:printing
  (char-set-union char-set:graphic char-set:whitespace))
(define char-set:iso-control
  (char-set (cons 0 32) (cons 127 160)))

(define (%char-set-next-code set code)
  (if (eq? (%char-set-kind set) 'ranges)
      (let loop ((ranges (%char-set-payload set)))
        (if (null? ranges)
            #f
            (let ((range (car ranges)))
              (if (>= code (cdr range))
                  (loop (cdr ranges))
                  (max code (car range))))))
      (let loop ((code code))
        (cond ((>= code %char-code-limit) #f)
              ((and (>= code #xD800) (< code #xE000)) (loop #xE000))
              ((code-point-in-set? code set) code)
              (else (loop (+ code 1)))))))

;; A cursor keeps the current range tail for finite sets. Predicate-backed
;; cursors have no range tail; their next member is computed on demand.
(define %char-set-cursor-type
  (%make-record-type 'char-set-cursor '(set code ranges) '(sealed)))

(define (%make-char-set-cursor set code ranges)
  (%make-record %char-set-cursor-type #f set code ranges))

(define (%char-set-cursor-set cursor)
  (%record-ref cursor %char-set-cursor-type 0 'char-set-cursor))

(define (%char-set-cursor-code cursor)
  (%record-ref cursor %char-set-cursor-type 1 'char-set-cursor))

(define (%char-set-cursor-ranges cursor)
  (%record-ref cursor %char-set-cursor-type 2 'char-set-cursor))

(define (char-set-cursor set)
  (%require-char-set "char-set-cursor" set)
  (if (%char-set-finite? set)
      (let ((ranges (%char-set-payload set)))
        (%make-char-set-cursor set (and (pair? ranges) (caar ranges)) ranges))
      (%make-char-set-cursor set (%char-set-next-code set 0) #f)))

(define (end-of-char-set? cursor)
  (and (%record-of? cursor %char-set-cursor-type)
       (not (%char-set-cursor-code cursor))))

(define (%require-char-set-cursor who cursor)
  (if (not (%record-of? cursor %char-set-cursor-type))
      (error (string-append who ": expected character-set cursor")))
  cursor)

(define (char-set-ref set cursor)
  (%require-char-set "char-set-ref" set)
  (%require-char-set-cursor "char-set-ref" cursor)
  (if (end-of-char-set? cursor)
      (error "char-set-ref: cursor is at end of character set"))
  (if (not (eq? set (%char-set-cursor-set cursor)))
      (error "char-set-ref: cursor belongs to another character set"))
  (integer->char (%char-set-cursor-code cursor)))

(define (char-set-cursor-next set cursor)
  (%require-char-set "char-set-cursor-next" set)
  (%require-char-set-cursor "char-set-cursor-next" cursor)
  (if (end-of-char-set? cursor)
      (error "char-set-cursor-next: cursor is at end of character set"))
  (if (not (eq? set (%char-set-cursor-set cursor)))
      (error "char-set-cursor-next: cursor belongs to another character set"))
  (let ((ranges (%char-set-cursor-ranges cursor))
        (next (+ (%char-set-cursor-code cursor) 1)))
    (if ranges
        (if (< next (cdar ranges))
            (%make-char-set-cursor set next ranges)
            (let ((remaining (cdr ranges)))
              (%make-char-set-cursor
               set (and (pair? remaining) (caar remaining)) remaining)))
        (%make-char-set-cursor set (%char-set-next-code set next) #f))))

(define (char-set-fold kons knil set)
  (%require-char-set "char-set-fold" set)
  (if (%char-set-finite? set)
      (%char-set-fold-until
       set (lambda (char result)
             (if (not (procedure? kons))
                 (error "char-set-fold: expected procedure"))
             (kons char result))
       knil (lambda (result) #f))
      (let loop ((cursor (char-set-cursor set)) (result knil))
        (if (end-of-char-set? cursor)
            result
            (begin
              (if (not (procedure? kons))
                  (error "char-set-fold: expected procedure"))
              (loop (char-set-cursor-next set cursor)
                    (kons (char-set-ref set cursor) result)))))))

(define (char-set-hash set . maybe-bound)
  (%require-char-set "char-set-hash" set)
  (if (> (length maybe-bound) 1)
      (error "char-set-hash: too many arguments"))
  (let ((has-bound? (pair? maybe-bound))
        (bound (if (null? maybe-bound) #f (car maybe-bound))))
    (if (and has-bound?
             (or (not (integer? bound)) (not (exact? bound)) (<= bound 0)))
        (error "char-set-hash: expected positive exact integer bound"))
    (let ((hash (char-set-fold (lambda (char value)
                                 (modulo (+ (* value 33)
                                            (char->integer char))
                                         2147483647))
                               0
                               set)))
      (if has-bound? (modulo hash bound) hash))))

(define (8-bit-char-set? set)
  (%require-char-set "8-bit-char-set?" set)
  (if (%char-set-finite? set)
      (let loop ((ranges (%char-set-payload set)))
        (or (null? ranges)
            (and (<= (cdar ranges) 256) (loop (cdr ranges)))))
      (not (char-set-any (lambda (ch) (>= (char->integer ch) 256)) set))))

;;; SRFI-14 convenience and update operations.
(define (->char-set object)
  (cond ((char-set? object) object)
        ((char? object) (char-set object))
        ((string? object) (string->char-set object))
        ((pair? object) (list->char-set object))
        ((null? object) (char-set))
        (else (error "->char-set: unsupported object" object))))

(define (list->char-set chars . maybe-base)
  (%require-proper-list "list->char-set" chars)
  (if (> (length maybe-base) 1)
      (error "list->char-set: too many arguments"))
  (let ((seen (make-strong-eqv-hash-table)))
    (let loop ((rest chars) (codes '()))
      (if (null? rest)
          (let ((result (%char-set-from-codes codes)))
            (if (null? maybe-base)
                result
                (char-set-union (car maybe-base) result)))
          (let ((char (car rest)))
            (if (not (char? char))
                (error "list->char-set: expected character"))
            (loop (cdr rest)
                  (%char-set-note-code seen (char->integer char) codes)))))))

(define (string->char-set string . maybe-base)
  (if (not (string? string))
      (error "string->char-set: expected string"))
  (if (> (length maybe-base) 1)
      (error "string->char-set: too many arguments"))
  (let ((result (%char-set-from-string string)))
    (if (null? maybe-base)
        result
        (char-set-union (car maybe-base) result))))

(define (char-set->list set)
  (%require-char-set "char-set->list" set)
  (let expand ((ranges (char-set->code-points set)) (out '()))
    (if (null? ranges)
        (reverse out)
        (let ((range (car ranges)))
          (if (integer? range)
              (expand (cdr ranges) (cons (integer->char range) out))
              (let fill ((code (car range)) (out out))
                (if (= code (cdr range))
                    (expand (cdr ranges) out)
                    (fill (+ code 1)
                          (cons (integer->char code) out)))))))))

(define (char-set->string set)
  (list->string (char-set->list set)))

(define (char-set-size set)
  (%require-char-set "char-set-size" set)
  (if (%char-set-finite? set)
      (%char-set-ranges-size (%char-set-payload set))
      (let count ((ranges (char-set->code-points set)) (n 0))
        (if (null? ranges)
            n
            (let ((range (car ranges)))
              (count (cdr ranges)
                     (+ n (if (integer? range)
                              1
                              (- (cdr range) (car range))))))))))

;; Traverse finite ranges directly and predicate-backed sets incrementally.
;; The accumulator is passed through tail calls so captured continuations do
;; not share mutable traversal state.
(define (%char-set-fold-until set kons initial stop?)
  (if (%char-set-finite? set)
      (let walk-ranges ((ranges (%char-set-payload set)) (acc initial))
        (if (null? ranges)
            acc
            (let codes ((code (caar ranges)) (acc acc))
              (if (>= code (cdar ranges))
                  (walk-ranges (cdr ranges) acc)
                  (let ((next (kons (integer->char code) acc)))
                    (if (stop? next)
                        next
                        (codes (+ code 1) next)))))))
      (let loop ((code (%char-set-next-code set 0)) (acc initial))
        (if (not code)
            acc
            (let ((next (kons (integer->char code) acc)))
              (if (stop? next)
                  next
                  (loop (%char-set-next-code set (+ code 1)) next)))))))

(define (char-set-count predicate set)
  (%require-char-set "char-set-count" set)
  (%char-set-fold-until
   set (lambda (char n)
         (if (not (procedure? predicate))
             (error "char-set-count: expected predicate"))
         (if (predicate char) (+ n 1) n))
   0 (lambda (n) #f)))

(define (char-set-every predicate set)
  (%require-char-set "char-set-every" set)
  (%char-set-fold-until
   set (lambda (char ignored)
         (if (not (procedure? predicate))
             (error "char-set-every: expected predicate"))
         (predicate char))
   #t (lambda (value) (not value))))

(define (char-set-any predicate set)
  (%require-char-set "char-set-any" set)
  (%char-set-fold-until
   set (lambda (char ignored)
         (if (not (procedure? predicate))
             (error "char-set-any: expected predicate"))
         (predicate char))
   #f (lambda (value) value)))

(define (char-set-copy set)
  (%require-char-set "char-set-copy" set)
  (%make-char-set (%char-set-kind set) (%char-set-payload set)))

(define (char-set-for-each procedure set)
  (%require-char-set "char-set-for-each" set)
  (%char-set-fold-until
   set (lambda (char ignored) (procedure char) #f)
   #f (lambda (value) #f)))

(define (char-set-map procedure set)
  (%require-char-set "char-set-map" set)
  (list->char-set
   (%char-set-fold-until set
                         (lambda (char out) (cons (procedure char) out))
                         '() (lambda (value) #f))))

(define (char-set-unfold predicate mapper successor seed . maybe-base)
  (if (or (not (procedure? predicate))
          (not (procedure? mapper))
          (not (procedure? successor)))
      (error "char-set-unfold: expected procedures"))
  (if (> (length maybe-base) 1)
      (error "char-set-unfold: too many arguments"))
  (let ((base (if (null? maybe-base)
                  (char-set)
                  (%require-char-set "char-set-unfold" (car maybe-base)))))
    (let loop ((value seed) (chars '()))
      (if (predicate value)
          (if (null? chars)
              (char-set-copy base)
              (let ((added (list->char-set chars)))
                (if (%char-set-finite? base)
                    (%make-char-set
                     'ranges (%char-set-ranges-union (%char-set-payload base)
                                                    (%char-set-payload added)))
                    (char-set-union base added))))
          (let ((char (mapper value)))
            (if (not (char? char))
                (error "char-set-adjoin: expected character"))
            (loop (successor value) (cons char chars)))))))

(define (char-set-filter predicate set . maybe-base)
  (%require-char-set "char-set-filter" set)
  (if (> (length maybe-base) 1)
      (error "char-set-filter: too many arguments"))
  (let ((base (if (null? maybe-base)
                  (char-set)
                  (%require-char-set "char-set-filter" (car maybe-base)))))
    (char-set-union base
                    (list->char-set
                     (%char-set-fold-until
                      set
                      (lambda (char out)
                        ; Validate only when an element is actually visited.
                        (if (not (procedure? predicate))
                            (error "char-set-filter: expected predicate"))
                        (if (predicate char) (cons char out) out))
                      '() (lambda (value) #f))))))

(define (ucs-range->char-set lower upper . args)
  (if (or (not (integer? lower)) (not (exact? lower)) (< lower 0)
          (not (integer? upper)) (not (exact? upper)) (< upper lower))
      (%bad-range "ucs-range->char-set" lower))
  (if (> (length args) 2)
      (error "ucs-range->char-set: too many arguments"))
  (let ((error? (if (null? args) #f (car args)))
        (base (if (< (length args) 2)
                  (char-set)
                  (%require-char-set "ucs-range->char-set" (cadr args)))))
    (if (not (boolean? error?))
        (error "ucs-range->char-set: expected boolean"))
    (if (and error?
             (or (>= lower %char-code-limit)
                 (> upper %char-code-limit)
                 (and (< lower #xE000) (> upper #xD800))))
        (error "ucs-range->char-set: invalid Unicode code point"))
    ; Bounds above the Unicode limit are harmless when ERROR? is false, but
    ; must not turn this into a loop over an arbitrary bignum-sized interval.
    ; Scalar code points form at most two intervals here, split by UTF-16's
    ; surrogate block, so construct those ranges directly.
    (let* ((scan-upper (min upper %char-code-limit))
           (first-upper (min scan-upper #xD800))
           (second-lower (max lower #xE000))
           (ranges (if (< lower first-upper)
                       (%char-set-range-insert '() lower first-upper)
                       '()))
           (ranges (if (< second-lower scan-upper)
                       (%char-set-range-insert ranges second-lower scan-upper)
                       ranges)))
      (if (null? (char-set->code-points base))
          (%make-char-set 'ranges ranges)
          (char-set-union base (%make-char-set 'ranges ranges))))))

(define (char-set-adjoin set . chars)
  (%require-char-set "char-set-adjoin" set)
  (for-each (lambda (char)
              (if (not (char? char))
                  (error "char-set-adjoin: expected character")))
            chars)
  (if (eq? (%char-set-kind set) 'ranges)
      (if (or (null? chars) (null? (cdr chars)))
          (let ((ranges (%char-set-payload set)))
            (%make-char-set
             'ranges
             (if (null? chars) ranges
                 (let ((code (char->integer (car chars))))
                   (%char-set-range-insert ranges code (+ code 1))))))
          (let ((new-set (list->char-set chars)))
            (%make-char-set 'ranges
                            (%char-set-ranges-union
                             (%char-set-payload set)
                             (%char-set-payload new-set)))))
      (char-set-union set (apply char-set chars))))

(define (char-set-delete set . chars)
  (%require-char-set "char-set-delete" set)
  (char-set-difference set (apply char-set chars)))

(define (char-set-contains? set char)
  (char-in-set? char set))

(define char-set-complement char-set-invert)

(define (%char-set-scalar-ranges? ranges)
  (or (null? ranges)
      (and (or (<= (cdar ranges) #xD800) (>= (caar ranges) #xE000))
           (%char-set-scalar-ranges? (cdr ranges)))))

(define (%char-set-ranges-xor left right)
  (%char-set-ranges-union (%char-set-ranges-difference left right)
                          (%char-set-ranges-difference right left)))

(define (char-set-xor . sets)
  (if (null? sets)
      char-set:empty
      (begin
        (for-each (lambda (set) (%require-char-set "char-set-xor" set)) sets)
        (if (every (lambda (set)
                     (and (%char-set-finite? set)
                          (%char-set-scalar-ranges? (%char-set-payload set))))
                   sets)
            (%make-char-set
             'ranges
             (let loop ((sets sets) (ranges '()))
               (if (null? sets)
                   ranges
                   (loop (cdr sets)
                         (%char-set-ranges-xor ranges
                                               (%char-set-payload (car sets)))))))
            (%make-char-set
             'predicate
             (lambda (code)
               (let parity ((sets sets) (odd? #f))
                 (if (null? sets)
                     odd?
                     (parity (cdr sets)
                             (if (code-point-in-set? code (car sets))
                                 (not odd?)
                                 odd?))))))))))

;; Both lists contain sorted, disjoint, coalesced half-open ranges.  A left
;; range must fit within one right range; gaps cannot cover its remainder.
(define (%char-set-ranges-subset? left right)
  (cond ((null? left) #t)
        ((null? right) #f)
        ((<= (cdar right) (caar left))
         (%char-set-ranges-subset? left (cdr right)))
        ((or (> (caar right) (caar left))
             (< (cdar right) (cdar left)))
         #f)
        (else (%char-set-ranges-subset? (cdr left) right))))

(define (char-set<= . sets)
  (if (< (length sets) 2)
      #t
      (begin
        (for-each (lambda (set) (%require-char-set "char-set<=" set)) sets)
        (let loop ((sets sets))
          (or (null? (cdr sets))
              (and (let ((left (car sets)) (right (cadr sets)))
                     (cond ((eq? left right) #t)
                           ((and (%char-set-finite? left)
                                 (%char-set-finite? right))
                            (%char-set-ranges-subset? (%char-set-payload left)
                                                      (%char-set-payload right)))
                           (else
                            (char-set-every
                             (lambda (char) (char-in-set? char right)) left))))
                   (loop (cdr sets))))))))

(define (char-set= . sets)
  (apply char-set=? sets))

(define (char-set-diff+intersection first second . rest)
  (%require-char-set "char-set-diff+intersection" first)
  (%require-char-set "char-set-diff+intersection" second)
  (for-each (lambda (set) (%require-char-set "char-set-diff+intersection" set))
            rest)
  (values (apply char-set-difference first second rest)
          (apply char-set-intersection first (cons second rest))))

; SRFI-14 linear-update operations may be pure in this representation.
(define char-set-adjoin! char-set-adjoin)
(define char-set-delete! char-set-delete)
(define char-set-complement! char-set-complement)
(define char-set-union! char-set-union)
(define char-set-intersection! char-set-intersection)

; SRFI-14 linear-update constructors are allowed to be pure.  Keep their
; required base-set arguments explicit so arity errors remain visible.
(define (list->char-set! chars base)
  (list->char-set chars base))

(define (string->char-set! string base)
  (string->char-set string base))

(define (char-set-filter! predicate set base)
  (char-set-filter predicate set base))

(define (char-set-unfold! predicate mapper successor seed base)
  (char-set-unfold predicate mapper successor seed base))

(define (ucs-range->char-set! lower upper error? base)
  (ucs-range->char-set lower upper error? base))

(define (char-set-difference! first . rest)
  (apply char-set-difference first rest))

(define (char-set-xor! . sets)
  (apply char-set-xor sets))

(define (char-set-diff+intersection! first second . rest)
  (apply char-set-diff+intersection first second rest))

(define (read-delimited-string set . maybe-port)
  (%require-char-set "read-delimited-string" set)
  (if (> (length maybe-port) 1)
      (error "read-delimited-string: too many arguments"))
  (let ((port (if (null? maybe-port)
                  (current-input-port)
                  (car maybe-port))))
    (let loop ((chars '()))
      (let ((char (peek-char port)))
        (cond
          ((eof-object? char)
           (if (null? chars) char (list->string (reverse chars))))
          ((char-in-set? char set)
           (list->string (reverse chars)))
          (else
           (read-char port)
           (loop (cons char chars))))))))

; MIT/GNU Scheme historically accepted (read-string char-set [port]) in
; addition to the standard count-based form.  Preserve both interfaces while
; keeping the primitive implementation for the count-based operation.
(define %read-string-primitive read-string)
(define (read-string first . maybe-port)
  (if (char-set? first)
      (apply read-delimited-string first maybe-port)
      (apply %read-string-primitive first maybe-port)))

(define (discard-chars set . maybe-port)
  (%require-char-set "discard-chars" set)
  (if (> (length maybe-port) 1)
      (error "discard-chars: too many arguments"))
  (let ((port (if (null? maybe-port)
                  (current-input-port)
                  (car maybe-port))))
    (let loop ()
      (let ((char (peek-char port)))
        (cond ((eof-object? char) #f)
              ((char-in-set? char set) #f)
              (else (read-char port) (loop)))))))

(define (read-string! string . args)
  (if (not (string? string))
      (error "read-string!: expected string"))
  (if (> (length args) 3)
      (error "read-string!: too many arguments"))
  (let* ((port (if (null? args) (current-input-port) (car args)))
         (start (if (< (length args) 2) 0 (cadr args)))
         (end (if (< (length args) 3) (string-length string) (caddr args))))
    ; Validate the port even for an empty range.  Otherwise malformed or
    ; binary ports are silently accepted when the loop has no characters to
    ; read.
    (if (not (input-port? port))
        (error "read-string!: expected input port"))
    (if (not (textual-port? port))
        (error "read-string!: expected textual input port"))
    (if (or (not (integer? start)) (not (exact? start)) (< start 0)
            (not (integer? end)) (not (exact? end)) (< end start)
            (> end (string-length string)))
        (error "read-string!: invalid string range"))
    (let loop ((index start))
      (if (= index end)
          (- index start)
          (let ((char (read-char port)))
            (if (eof-object? char)
                (if (= index start)
                    char
                    (- index start))
                (begin
                  (string-set! string index char)
                  (loop (+ index 1)))))))))

(define (read-substring! string start end . maybe-port)
  (if (> (length maybe-port) 1)
      (error "read-substring!: too many arguments"))
  (if (null? maybe-port)
      (read-string! string (current-input-port) start end)
      (read-string! string (car maybe-port) start end)))

(define (string-normalized-nfd? s)
  (string=? s (string-normalize-nfd s)))

(define (string-normalized-nfc? s)
  (string=? s (string-normalize-nfc s)))

(define (string-normalized-nfkd? s)
  (string=? s (string-normalize-nfkd s)))

(define (string-normalized-nfkc? s)
  (string=? s (string-normalize-nfkc s)))

;; MIT Scheme normalization names.
(define string->nfd string-normalize-nfd)
(define string->nfc string-normalize-nfc)
(define string->nfkd string-normalize-nfkd)
(define string->nfkc string-normalize-nfkc)
(define string-in-nfd? string-normalized-nfd?)
(define string-in-nfc? string-normalized-nfc?)

;; string-prefix? - check if s starts with prefix
(define (string-prefix? prefix s)
  (%string-affix? prefix s #f))

;; string-suffix? - check if s ends with suffix
(define (string-suffix? suffix s)
  (%string-affix? suffix s #t))

(define (string-prefix-ci? prefix s)
  (string-prefix? (string-foldcase prefix) (string-foldcase s)))

(define (string-suffix-ci? suffix s)
  (string-suffix? (string-foldcase suffix) (string-foldcase s)))

;; string-trim and friends retain characters in the optional character set.
;; The default retains every non-whitespace character, matching MIT Scheme.
(define (string-trim s . maybe-set)
  (if (> (length maybe-set) 1)
      (error "string-trim: expected at most one character set"))
  (let ((set (if (null? maybe-set) char-set:not-whitespace (car maybe-set))))
    (%require-char-set "string-trim" set)
    ((string-trimmer 'to-trim
                     (lambda (ch) (not (char-in-set? ch set)))) s)))

;; string-trim-left - remove leading whitespace
(define (string-trim-left s . maybe-set)
  (if (> (length maybe-set) 1)
      (error "string-trim-left: expected at most one character set"))
  (let ((set (if (null? maybe-set) char-set:not-whitespace (car maybe-set))))
    (%require-char-set "string-trim-left" set)
    ((string-trimmer 'where 'leading
                     'to-trim
                     (lambda (ch) (not (char-in-set? ch set)))) s)))

;; string-trim-right - remove trailing whitespace
(define (string-trim-right s . maybe-set)
  (if (> (length maybe-set) 1)
      (error "string-trim-right: expected at most one character set"))
  (let ((set (if (null? maybe-set) char-set:not-whitespace (car maybe-set))))
    (%require-char-set "string-trim-right" set)
    ((string-trimmer 'where 'trailing
                     'to-trim
                     (lambda (ch) (not (char-in-set? ch set)))) s)))

;; string-split - split string by delimiter (default: whitespace)
(define (string-split s . args)
  (if (> (length args) 1)
      (error "string-split: expected at most one delimiter"))
  (let ((delim (if (null? args) #f (car args))))
    ; The omitted delimiter selects whitespace splitting.  An explicitly
    ; supplied delimiter must still be a character, even when the input is
    ; empty (otherwise invalid arguments are silently accepted).
    (if (and (pair? args) (not (char? delim)))
        (error "string-split: delimiter must be a character"))
    (if delim
        ;; Split by specific character
        (let loop ((i 0) (start 0) (result '()))
          (if (>= i (string-length s))
              (reverse (if (> i start)
                           (cons (substring s start i) result)
                           result))
              (if (char=? (string-ref s i) delim)
                  (loop (+ i 1) (+ i 1)
                        (if (> i start)
                            (cons (substring s start i) result)
                            result))
                  (loop (+ i 1) start result))))
        ;; Split by whitespace
        (let loop ((i 0) (start #f) (result '()))
          (if (>= i (string-length s))
              (reverse (if start
                           (cons (substring s start i) result)
                           result))
              (let ((c (string-ref s i)))
                (if (char-whitespace? c)
                    (loop (+ i 1) #f
                          (if start
                              (cons (substring s start i) result)
                              result))
                    (loop (+ i 1) (or start i) result))))))))

;;; ============================================================================
;;; SRFI-8: receive (binding to multiple values)
;;; ============================================================================

;; (receive (var ...) producer body ...)
;; Binds vars to values returned by producer, then evaluates body
(define-syntax receive
  (syntax-rules ()
    ((receive formals expression body ...)
     (call-with-values (lambda () expression)
       (lambda formals body ...)))))

;;; ============================================================================
;;; R7RS multiple-value binding forms
;;; ============================================================================

;; A multi-value <formals> is the same grammar as a lambda's parameter list:
;; (var ...), a bare identifier (collects all values as a list), or a
;; dotted (var ... . rest).  Define the producer result first, then bind the
;; requested names from it.  Internal definitions are prebound as unassigned
;; by the evaluator; an initializer must not see fabricated #f values.
;; These operations belong to the binding machinery. Explicit calls in a
;; producer or body still use the caller's bindings.
(define %binding-list list)
(define %binding-car car)
(define %binding-cdr cdr)

(define-syntax %define-values-bind!
  (syntax-rules ()
    ((%define-values-bind! () vals)
     (if (null? vals)
         (set! vals '())
         (error "define-values: too many values")))
    ((%define-values-bind! (var . more) vals)
     (begin
       ;; Advance the private cursor once, keeping each initializer a
       ;; constant size even for a long binding list.
       (define var
         (if (pair? vals)
             (let ((value (%binding-car vals)))
               (set! vals (%binding-cdr vals))
               value)
             (error "define-values: too few values")))
       (%define-values-bind! more vals)))
    ((%define-values-bind! var vals)
     (begin (define var vals) (set! vals '())))))

(define-syntax define-values
  (syntax-rules ()
    ((define-values formals expression)
     (begin
       (define vals (call-with-values (lambda () expression) %binding-list))
       (%define-values-bind! formals vals)))))

(define-syntax let-values-bind
  (syntax-rules ()
    ((let-values-bind () body ...)
     (let () body ...))
    ((let-values-bind ((vals formals) rest ...) body ...)
     (call-with-values
       (lambda () (apply values vals))
       (lambda formals
         (let-values-bind (rest ...) body ...))))))

;; Evaluate every producer before introducing any of the bound variables.
;; A direct ellipsis expansion using one identifier such as `vals` creates
;; duplicate lambda formals for two or more clauses.  Store all producers as
;; closures first; each closure captures the outer lexical environment, so
;; evaluating them later still has parallel (not let*-values) visibility.
(define-syntax let-values-bind-from-producers
  (syntax-rules ()
    ((let-values-bind-from-producers () producers body ...)
     (begin body ...))
    ((let-values-bind-from-producers ((formals ignored) rest ...)
                                      producers body ...)
     (call-with-values
       (%binding-car producers)
       (lambda formals
         (let ((remaining (%binding-cdr producers)))
           (let-values-bind-from-producers (rest ...) remaining body ...)))))))

(define-syntax let-values
  (syntax-rules ()
    ((let-values ((formals expression)) body ...)
     (call-with-values (lambda () expression) (lambda formals body ...)))
    ((let-values ((formals expression) ...) body ...)
     (let ((producers (%binding-list (lambda () expression) ...)))
       (let-values-bind-from-producers ((formals expression) ...)
                                        producers body ...)))))

(define-syntax let*-values
  (syntax-rules ()
    ((let*-values () body ...)
     (let () body ...))
    ((let*-values ((formals expression) rest ...) body ...)
     (call-with-values
       (lambda () expression)
       (lambda formals
         (let*-values (rest ...) body ...))))))

;;; ============================================================================
;;; R7RS case-lambda
;;; ============================================================================

(define-syntax case-lambda
  (syntax-rules ()
    ((case-lambda (formals body ...) ...)
     (%make-case-lambda '(formals ...) (lambda formals body ...) ...))))

(define (%make-case-lambda signatures . procedures)
  ;; Skip the cache for one or two clauses. A rest clause can take any
  ;; number of arguments, so only memoize the common small arities.
  (let ((cache (and (pair? signatures) (pair? (cdr signatures))
                    (pair? (cddr signatures)) (make-vector 8 #f))))
    (lambda args
      (let* ((argc (length args))
             (small? (and cache (< argc (vector-length cache))))
             (cached (and small? (vector-ref cache argc))))
        (if cached
            (apply cached args)
            (let loop ((fs signatures) (ps procedures))
              (cond ((null? fs) (error "case-lambda: no matching clause"))
                    ((case-lambda-formals-match? (car fs) argc)
                     (if small? (vector-set! cache argc (car ps)))
                     (apply (car ps) args))
                    (else (loop (cdr fs) (cdr ps))))))))))

(define (case-lambda-formals-match? formals argc)
  (let loop ((xs formals) (n argc))
    (cond
      ((symbol? xs) #t)
      ((null? xs) (= n 0))
      ((pair? xs) (and (> n 0) (loop (cdr xs) (- n 1))))
      (else #f))))

;;; ============================================================================
;;; Hash-table utilities
;;; ============================================================================

(define %hash-table-ref-primitive hash-table-ref)

; (hash-table-ref table key [fail [succeed]]) - SRFI-69/125 and MIT: fail is
; a thunk called when key is absent; succeed, if given, receives the value.
(define (hash-table-ref table key . options)
  (if (> (length options) 2)
      (error "hash-table-ref: too many arguments"))
  (if (null? options)
      (%hash-table-ref-primitive table key)
      (let ((fail (car options))
            (succeed (if (pair? (cdr options)) (cadr options) #f)))
        (if (hash-table-exists? table key)
            (let ((value (%hash-table-ref-primitive table key)))
              (if succeed (succeed value) value))
            (if fail
                (fail)
                (%hash-table-ref-primitive table key))))))

(define %make-hash-table-primitive make-hash-table)

; The constructor for a table keyed by the equivalence procedure equiv, which
; MIT 12 accepts in make-hash-table and the SRFI 69/125 constructors. rest
; holds the optional hash function: it must be a procedure, but each
; equivalence brings its own hash, so it is not used.
(define (%hash-table-maker who equiv rest)
  (if (pair? rest)
      (if (or (pair? (cdr rest)) (not (procedure? (car rest))))
          (error:wrong-type-argument rest #f who)))
  (cond ((eq? equiv equal?) make-equal-hash-table)
        ((eq? equiv eqv?) make-strong-eqv-hash-table)
        ((eq? equiv eq?) make-strong-eq-hash-table)
        ((eq? equiv string=?) make-string-hash-table)
        ((eq? equiv string-ci=?) make-string-ci-hash-table)
        ((eq? equiv int:=) make-strong-eqv-hash-table)
        (else (error:bad-range-argument equiv who))))

; (make-hash-table [key=? [hash-function]]), as in MIT 12. An initial size
; (or #f) in place of key=? still makes an equal? table.
(define (make-hash-table . args)
  (if (or (null? args) (not (car args)) (exact-integer? (car args)))
      (apply %make-hash-table-primitive args)
      ((%hash-table-maker 'make-hash-table (car args) (cdr args)))))

(define (alist->hash-table alist . args)
  (%require-proper-list "alist->hash-table" alist)
  (let ((table (if (null? args)
                   (make-equal-hash-table)
                   ((%hash-table-maker 'alist->hash-table (car args)
                                       (cdr args))))))
    (for-each
     (lambda (entry)
       (if (not (pair? entry))
           (error "alist->hash-table: expected an association list"))
       (hash-table-set! table (car entry) (cdr entry)))
     alist)
    table))

(define (hash-table-ref/default table key default)
  (%hash-table-ref-primitive table key default))

(define (hash-table-hash-function table)
  (if (not (hash-table? table))
      (error "hash-table-hash-function: expected hash table" table))
  (lambda (key . maybe-bound)
    (if (> (length maybe-bound) 1)
        (error "hash-table-hash-function: expected at most one bound"))
    (if (null? maybe-bound)
        (%hash-table-hash table key)
        (%hash-table-hash table key (car maybe-bound)))))

(define (hash-table-update!/default table key proc default)
  (hash-table-update! table key proc (lambda () default)))

(define (hash-table-update! table key proc . maybe-get-default)
  (if (> (length maybe-get-default) 1)
      (error "hash-table-update!: too many arguments"))
  ; The optional 4th argument is a THUNK invoked to produce the default
  ; when key is absent (SRFI-69/R7RS-large convention, matches MIT), not
  ; a literal default value. Without it a missing key is hash-table-ref's
  ; bad-range error, as in MIT.
  (let ((current
          (if (or (null? maybe-get-default) (hash-table-exists? table key))
              (%hash-table-ref-primitive table key)
              ((car maybe-get-default)))))
    (hash-table-set! table key (proc current))))

; Snapshots alternate keys and values in reverse alist order. Keep the
; vector intact so a callback continuation can resume the same traversal.
(define (hash-table-walk table proc)
  (let ((entries (%hash-table-snapshot table)))
    (let loop ((i (- (vector-length entries) 2)))
      (if (>= i 0)
          (begin
            (proc (vector-ref entries i) (vector-ref entries (+ i 1)))
            (loop (- i 2)))))))

(define (hash-table-merge! table1 table2)
  (hash-table-walk table2
                   (lambda (key value)
                     (hash-table-set! table1 key value)))
  table1)

(define (hash-table-for-each proc table)
  (hash-table-walk table proc))

(define (%hash-table-fold table proc init)
  (let ((entries (%hash-table-snapshot table)))
    (let loop ((i (- (vector-length entries) 2)) (acc init))
      (if (< i 0)
          acc
          (loop (- i 2)
                (proc (vector-ref entries i) (vector-ref entries (+ i 1)) acc))))))

; MIT takes both the SRFI 69 order (table kons knil) and SRFI 125's
; (kons knil table).
(define (hash-table-fold first second third)
  (if (hash-table? first)
      (%hash-table-fold first second third)
      (%hash-table-fold third first second)))

(define (hash-table-map proc table)
  (if (not (procedure? proc))
      (error "hash-table-map: expected procedure"))
  (hash-table-map->list proc table))

;; SRFI 125 operations and constructors present in MIT 12.

(define make-symbol-hash-table make-strong-eq-hash-table)

; (hash-table key=? key value ...). MIT also takes a comparator, which vesper
; does not have.
(define (hash-table key=? . keys-and-values)
  (let ((table ((%hash-table-maker 'hash-table key=? '()))))
    (apply hash-table-set! table keys-and-values)
    table))

(define (hash-table-unfold stop? mapper successor seed key=? . hash)
  (let ((table ((%hash-table-maker 'hash-table-unfold key=? hash))))
    (let loop ((seed seed))
      (if (stop? seed)
          table
          (call-with-values (lambda () (mapper seed))
            (lambda (key value)
              (hash-table-set! table key value)
              (loop (successor seed))))))))

(define (hash-table-mutable? table)
  (if (not (hash-table? table))
      (error:wrong-type-argument table #f 'hash-table-mutable?))
  #t)

(define (hash-table-count pred table)
  (%hash-table-fold table
                    (lambda (key value count)
                      (if (pred key value) (+ count 1) count))
                    0))

; True when pred holds for every entry: the last pred value, or #t if empty.
(define (hash-table-every pred table)
  (let ((entries (%hash-table-snapshot table)))
    (let loop ((i (- (vector-length entries) 2)) (result #t))
      (if (< i 0)
          result
          (let ((value (pred (vector-ref entries i) (vector-ref entries (+ i 1)))))
            (and value (loop (- i 2) value)))))))

(define (hash-table-map! proc table)
  (hash-table-walk table
                   (lambda (key value)
                     (hash-table-set! table key (proc key value)))))

; Vesper has no comparators, so the value comparison is an equality
; procedure.
(define (hash-table=? value=? table1 table2)
  (if (not (procedure? value=?))
      (error:wrong-type-argument value=? #f 'hash-table=?))
  (and (= (hash-table-size table1) (hash-table-size table2))
       (hash-table-every
        (lambda (key value)
          (and (hash-table-contains? table2 key)
               (value=? value (%hash-table-ref-primitive table2 key))))
        table1)
       #t))

; The set operations keep table1's value for a key in both tables.
(define (hash-table-union! table1 table2)
  (hash-table-walk table2
                   (lambda (key value)
                     (if (not (hash-table-contains? table1 key))
                         (hash-table-set! table1 key value))))
  table1)

(define (hash-table-intersection! table1 table2)
  (for-each (lambda (key)
              (if (not (hash-table-contains? table2 key))
                  (hash-table-delete! table1 key)))
            (hash-table-keys table1))
  table1)

(define (hash-table-difference! table1 table2)
  (for-each (lambda (key)
              (if (hash-table-contains? table2 key)
                  (hash-table-delete! table1 key)))
            (hash-table-keys table1))
  table1)

(define (hash-table-xor! table1 table2)
  (hash-table-walk table2
                   (lambda (key value)
                     (if (hash-table-contains? table1 key)
                         (hash-table-delete! table1 key)
                         (hash-table-set! table1 key value))))
  table1)

(define %hash-table-missing (list 'missing))

(define (hash-table/lookup table key if-found if-not-found)
  (let ((value (%hash-table-ref-primitive table key %hash-table-missing)))
    (if (eq? value %hash-table-missing)
        (if-not-found)
        (if-found value))))

; MIT's (hash-table/modify! table key default procedure): store and return
; (procedure value), where value is default when key is absent.
(define (hash-table/modify! table key default procedure)
  (let ((value (procedure (%hash-table-ref-primitive table key default))))
    (hash-table-set! table key value)
    value))

;;; ============================================================================
;;; Vector and string library additions
;;; ============================================================================

(define (%require-vector-range who vec start end)
  (if (not (vector? vec))
      (%wrong-type who vec))
  (%require-vector-index who start)
  (%require-vector-index who end)
  (if (> end (vector-length vec)) (%bad-range who end))
  (if (> start end) (%bad-range who start))
  #t)

(define (vector-copy vec . rest)
  (if (> (length rest) 2)
      (error "vector-copy: too many arguments"))
  (let* ((start (if (pair? rest) (car rest) 0))
         (rest2 (if (pair? rest) (cdr rest) '()))
         (end (if (pair? rest2) (car rest2) (if (vector? vec)
                                                 (vector-length vec)
                                                 0))))
    (%require-vector-range "vector-copy" vec start end)
    (%vector-slice vec start end)))

(define (vector-copy! to at from . rest)
  (if (> (length rest) 2)
      (error "vector-copy!: too many arguments"))
  (let* ((start (if (pair? rest) (car rest) 0))
         (rest2 (if (pair? rest) (cdr rest) '()))
         (end (if (pair? rest2) (car rest2) (if (vector? from)
                                                 (vector-length from)
                                                 0))))
    ; MIT's vector-copy! takes the default end from vector-length, and
    ; leaves the rest to subvector-move-left!, which reports it.
    (if (and (not (pair? rest2)) (not (vector? from)))
        (%wrong-type-at "vector-length" from 1))
    (%require-subvector-move "subvector-move-left!" from start end to at)
    (%vector-copy-range! to at from start end)))

(define (vector-append . vecs)
  (apply %vector-append vecs))

(define (%sequence-limit length-of first rest)
  (let loop ((rest rest) (limit (length-of first)))
    (if (null? rest)
        limit
        (let ((length (length-of (car rest))))
          (loop (cdr rest) (min limit length))))))

; The elements at index i of each of the sequences seqs.
(define (%sequence-refs ref seqs i)
  (let loop ((seqs seqs) (acc '()))
    (if (pair? seqs)
        (loop (cdr seqs) (cons (ref (car seqs) i) acc))
        (reverse acc))))

; validate, unless #f, checks each value as soon as proc returns it.
(define (%sequence-map length-of ref proc first rest validate)
  (let ((limit (%sequence-limit length-of first rest)))
    (cond
     ((null? rest)
      (let loop ((i 0) (result '()))
        (if (= i limit)
            (reverse result)
            (let ((value (proc (ref first i))))
              (if validate (validate value))
              (loop (+ i 1) (cons value result))))))
     ((null? (cdr rest))
      (let ((second (car rest)))
        (let loop ((i 0) (result '()))
          (if (= i limit)
              (reverse result)
              (let ((value (proc (ref first i) (ref second i))))
                (if validate (validate value))
                (loop (+ i 1) (cons value result)))))))
     (else
      (let loop ((i 0) (result '()))
        (if (= i limit)
            (reverse result)
            (let ((value (apply proc (ref first i)
                                (%sequence-refs ref rest i))))
              (if validate (validate value))
              (loop (+ i 1) (cons value result)))))))))

(define (%sequence-for-each length-of ref proc first rest)
  (let ((limit (%sequence-limit length-of first rest)))
    (cond
     ((null? rest)
      (let loop ((i 0))
        (if (< i limit)
            (begin
              (proc (ref first i))
              (loop (+ i 1))))))
     ((null? (cdr rest))
      (let ((second (car rest)))
        (let loop ((i 0))
          (if (< i limit)
              (begin
                (proc (ref first i) (ref second i))
                (loop (+ i 1)))))))
     (else
      (let loop ((i 0))
        (if (< i limit)
            (begin
              (apply proc (ref first i) (%sequence-refs ref rest i))
              (loop (+ i 1)))))))))

(define (vector-map proc vec . vecs)
  (if (and (null? vecs) (vector? vec))
      ; Single-vector fast path: no per-element ref/validate indirection.
      (let ((n (vector-length vec)))
        (let loop ((i 0) (acc '()))
          (if (= i n)
              (list->vector (reverse acc))
              (loop (+ i 1) (cons (proc (vector-ref vec i)) acc)))))
      (list->vector (%sequence-map vector-length vector-ref proc vec vecs
                                   #f))))

(define (vector-for-each proc vec . vecs)
  (if (and (null? vecs) (vector? vec))
      (let ((n (vector-length vec)))
        (let loop ((i 0))
          (if (< i n)
              (begin (proc (vector-ref vec i))
                     (loop (+ i 1))))))
      (%sequence-for-each vector-length vector-ref proc vec vecs)))

(define (string-map proc str . strs)
  (if (and (null? strs) (string? str))
      ; Single-string fast path, as for vector-map.
      (let ((n (string-length str)))
        (let loop ((i 0) (acc '()))
          (if (= i n)
              (list->string (reverse acc))
              (let ((char (proc (string-ref str i))))
                (if (not (char? char))
                    (error "string-map: expected character"))
                (loop (+ i 1) (cons char acc))))))
      (list->string
       (%sequence-map string-length string-ref proc str strs
                      (lambda (value)
                        (if (not (char? value))
                            (error "string-map: expected character")))))))

(define (string-for-each proc str . strs)
  (if (and (null? strs) (string? str))
      (let ((n (string-length str)))
        (let loop ((i 0))
          (if (< i n)
              (begin (proc (string-ref str i))
                     (loop (+ i 1))))))
      (%sequence-for-each string-length string-ref proc str strs)))

(define (string* objects)
  (%require-proper-list "string*" objects)
  (call-with-output-string
    (lambda (port)
      (for-each (lambda (obj) (display obj port)) objects))))

(define (string-append* strings)
  (%require-proper-list "string-append*" strings)
  (for-each
    (lambda (string)
      (if (not (string? string))
          (error "string-append*: expected a list of strings")))
    strings)
  (%string-concatenate strings))

(define (string-compare string1 string2 if-eq if-lt if-gt)
  (cond ((string=? string1 string2) (if-eq))
        ((string<? string1 string2) (if-lt))
        (else (if-gt))))

(define (string-compare-ci string1 string2 if-eq if-lt if-gt)
  (string-compare (string-foldcase string1)
                  (string-foldcase string2)
                  if-eq
                  if-lt
                  if-gt))

(define (string-upper-case? str)
  (string=? str (string-upcase str)))

(define (string-lower-case? str)
  (string=? str (string-downcase str)))

(define (string-count proc str . strs)
  (let ((limit (%sequence-limit string-length str strs)))
    (let loop ((i 0) (count 0))
      (if (= i limit)
          count
          (let ((value (if (null? strs)
                           (proc (string-ref str i))
                           (apply proc (string-ref str i)
                                  (map (lambda (s) (string-ref s i)) strs)))))
            (loop (+ i 1) (if value (+ count 1) count)))))))

(define (string-any proc str . strs)
  (let ((limit (%sequence-limit string-length str strs)))
    (let loop ((i 0))
      (if (= i limit)
          #f
          (let ((value (if (null? strs)
                           (proc (string-ref str i))
                           (apply proc (string-ref str i)
                                  (map (lambda (s) (string-ref s i)) strs)))))
            (if value value (loop (+ i 1))))))))

(define (string-every proc str . strs)
  (let ((limit (%sequence-limit string-length str strs)))
    (let loop ((i 0) (last #t))
      (if (= i limit)
          last
          (let ((value (if (null? strs)
                           (proc (string-ref str i))
                           (apply proc (string-ref str i)
                                  (map (lambda (s) (string-ref s i)) strs)))))
            (if value (loop (+ i 1) value) #f))))))

(define (string-null? str)
  (= (string-length str) 0))

(define (string-head str end)
  (substring str 0 end))

(define (string-tail str start)
  (substring str start))

(define (string-hash str . maybe-modulus)
  (if (> (length maybe-modulus) 1)
      (error "string-hash: expected at most one modulus"))
  (let ((has-modulus? (pair? maybe-modulus))
        (modulus (if (pair? maybe-modulus) (car maybe-modulus) #f)))
    ;; A supplied #f is still an argument and must not be confused with
    ;; the omitted-modulus case.
    (if (and has-modulus?
             (or (not (exact-integer? modulus))
                 (<= modulus 0)))
        (error "string-hash: modulus must be a positive integer"))
    ; MIT/GNU Scheme's SRFI-69 hash is FNV-1a over each character's
    ; minimal little-endian byte representation, reduced to 32 bits after
    ; every byte (done natively by %string-hash).
    (let ((hash (%string-hash str)))
      (if has-modulus? (modulo hash modulus) hash))))

(define (string-hash-ci str . maybe-modulus)
  (apply string-hash (string-foldcase str) maybe-modulus))

;; SRFI-69 names the case-insensitive variant string-ci-hash.  Keep the
;; existing MIT-compatible spelling as an alias as well.
(define string-ci-hash string-hash-ci)

(define (string-builder . maybe-buffer-length)
  (if (or (> (length maybe-buffer-length) 1)
          (and (pair? maybe-buffer-length)
               (or (not (exact-nonnegative-integer?
                          (car maybe-buffer-length)))
                   (= (car maybe-buffer-length) 0))))
      (error "string-builder: buffer length must be a positive integer"))
  ; chunks holds the appended characters and string copies, newest first.
  (let ((chunks '())
        (count 0))
    (let ((finish (lambda () (%string-builder-result chunks))))
      (lambda args
      (if (and (pair? args) (pair? (cdr args)))
          (error "string-builder: expected at most one argument"))
      (cond
        ((null? args)
         (finish))
        ((char? (car args))
         (let ((char (car args)))
           ; Reject a character no string can hold when it is appended,
           ; with string's own error.
           (if (or (eqv? char #\null)
                   (let ((code (char->integer char)))
                     (and (>= code #xD800) (< code #xE000))))
               (string char))
           (set! chunks (cons char chunks))
           (set! count (+ count 1))))
        ((eq? (car args) 'immutable)
         (finish))
        ((eq? (car args) 'mutable)
         (string-copy (finish)))
        ((eq? (car args) 'nfc)
         (string-normalize-nfc (finish)))
        ((eq? (car args) 'empty?)
         (= count 0))
        ((eq? (car args) 'count)
         count)
        ((eq? (car args) 'reset!)
         (set! chunks '())
         (set! count 0))
        ((string? (car args))
         ; The builder owns the text appended at this point, even if the
         ; caller subsequently mutates the source string or a shared slice.
         (set! chunks (cons (string-copy (car args)) chunks))
         (set! count (+ count (string-length (car args)))))
        (else
         (error "string-builder: expected character, string, or command"
                (car args))))))))

; A fresh string of a builder's pieces (characters and strings, newest
; first).  Runs of characters become one string each; joining the list in C
; avoids the VM's argument limit that applying string-append would impose.
(define (%string-builder-result chunks)
  (let loop ((chunks chunks) (run '()) (pieces '()))
    (cond ((null? chunks)
           (%string-concatenate
            (if (null? run) pieces (cons (list->string run) pieces))))
          ((char? (car chunks))
           (loop (cdr chunks) (cons (car chunks) run) pieces))
          (else
           (loop (cdr chunks)
                 '()
                 (cons (car chunks)
                       (if (null? run)
                           pieces
                           (cons (list->string run) pieces))))))))

(define (check-keyword-args args keys name)
  (let loop ((xs args) (seen '()))
    (if (null? xs)
        #t
        (if (null? (cdr xs))
            (error name "keyword argument missing value")
            (let ((key (car xs)))
              (if (or (not (symbol? key))
                      (not (memq key keys)))
                  (error name "unknown keyword" key)
                  (if (memq key seen)
                      (error name "duplicate keyword" key)
                      (loop (cddr xs) (cons key seen)))))))))

(define (keyword-arg args key default)
  (let loop ((xs args))
    (cond ((null? xs) default)
          ((null? (cdr xs)) (error "keyword argument missing value" key))
          ((eq? (car xs) key) (cadr xs))
          (else (loop (cddr xs))))))

; string-join - join strings with an optional separator/prefix/suffix.
; Each argument is picked up positionally (like the other optional-arg
; wrappers in this file), so 1 or 2 optional args apply just that many
; instead of silently discarding a 2-arg (sep, prefix) call.
(define (string-join strings . args)
  (%require-proper-list "string-join" strings)
  (for-each
    (lambda (string)
      (if (not (string? string))
          (error "string-join: expected a list of strings")))
    strings)
  (if (> (length args) 3)
      (error "string-join: expected at most separator, prefix, and suffix"))
  (let* ((infix (if (pair? args) (car args) " "))
         (rest1 (if (pair? args) (cdr args) '()))
         (prefix (if (pair? rest1) (car rest1) ""))
         (rest2 (if (pair? rest1) (cdr rest1) '()))
         (suffix (if (pair? rest2) (car rest2) "")))
    (if (or (not (string? infix))
            (not (string? prefix))
            (not (string? suffix)))
        (error "string-join: expected string separator, prefix, and suffix"))
    ; Write each component once.  Repeated string-append would copy the
    ; growing prefix on every iteration, making long joins quadratic.
    (call-with-output-string
     (lambda (port)
       (write-string prefix port)
       (let loop ((xs strings) (first? #t))
         (if (null? xs)
             (write-string suffix port)
             (begin
               (if (not first?)
                   (write-string infix port))
               (write-string (car xs) port)
               (loop (cdr xs) #f))))))))

(define (%make-string-list-joiner args)
  (check-keyword-args args '(infix prefix suffix) "string-joiner")
  (let ((infix (keyword-arg args 'infix ""))
        (prefix (keyword-arg args 'prefix ""))
        (suffix (keyword-arg args 'suffix "")))
    (if (or (not (string? infix))
            (not (string? prefix))
            (not (string? suffix)))
        (error "string-joiner: infix, prefix, and suffix must be strings"))
    ;; Capture the text between elements at construction; the first prefix
    ;; and last suffix still refer to the caller's strings.
    (let ((between (string-append suffix infix prefix)))
     (lambda (strings)
      (%require-proper-list "string-joiner*" strings)
      ;; Validate before writing, retaining string-append's error for an
      ;; invalid element without creating intermediate strings for valid ones.
      (for-each (lambda (s)
                  (if (not (string? s)) (string-append prefix s suffix)))
                strings)
      (call-with-output-string
       (lambda (port)
         (if (pair? strings)
             (begin
               (write-string prefix port)
               (write-string (car strings) port)
               (let loop ((xs (cdr strings)))
                 (if (pair? xs)
                     (begin
                       (write-string between port)
                       (write-string (car xs) port)
                       (loop (cdr xs)))))
               (write-string suffix port)))))))))

(define (string-joiner . args)
  (let ((join (%make-string-list-joiner args)))
    (lambda strings (join strings))))

(define (string-joiner* . args)
  (%make-string-list-joiner args))

(define (delimiter-procedure delimiter)
  (cond ((procedure? delimiter) delimiter)
        ((char? delimiter) (lambda (ch) (char=? ch delimiter)))
        ((char-set? delimiter)
         (lambda (ch) (char-in-set? ch delimiter)))
        (else (error "string-splitter: unsupported delimiter" delimiter))))

(define (string-splitter . args)
  (check-keyword-args args '(delimiter allow-runs? copier copy?) "string-splitter")
  (let ((delimiter (delimiter-procedure
                     (keyword-arg args 'delimiter char-whitespace?)))
        (allow-runs? (keyword-arg args 'allow-runs? #t))
        (copy? (keyword-arg args 'copy? #f))
        (copier (keyword-arg args 'copier string-slice)))
    (if (not (boolean? allow-runs?))
        (error "string-splitter: allow-runs? must be boolean"))
    (if (not (boolean? copy?))
        (error "string-splitter: copy? must be boolean"))
    (if (not (procedure? copier))
        (error "string-splitter: copier must be a procedure"))
    ; MIT validates an explicitly supplied copier even when copy? would
    ; otherwise replace it with substring.
    (if copy? (set! copier substring))
    (lambda (str)
      (let ((len (string-length str)))
        (let loop ((i 0) (start 0) (parts '()))
          (cond
            ((>= i len)
             ;; Scan first, then apply the copier from the last segment to
             ;; the first while constructing the result in input order.
             (let copy-loop ((ranges (if (and allow-runs? (= start i))
                                         parts
                                         (cons (cons start i) parts)))
                             (result '()))
               (if (null? ranges)
                   result
                   (let ((range (car ranges)))
                     (copy-loop (cdr ranges)
                                (cons (copier str (car range) (cdr range))
                                      result))))))
            ((delimiter (string-ref str i))
             (let skip ((j (+ i 1)))
               (if (and allow-runs?
                        (< j len)
                        (delimiter (string-ref str j)))
                   (skip (+ j 1))
                   ;; With runs enabled, the first non-delimiter at j was
                   ;; already tested by skip; do not call the predicate twice.
                   (loop (if (and allow-runs? (< j len)) (+ j 1) j) j
                         (if (and allow-runs? (= start i))
                             parts
                             (cons (cons start i) parts))))))
            (else
             (loop (+ i 1) start parts))))))))

;; Repeats via one string-append per remaining copy, each on a string that
;; has grown by one more `piece`, is O(count^2 * (string-length piece))
;; overall - noticeable once count reaches the tens of thousands (e.g.
;; string-pad-left/right on a large target width). Halving instead gives
;; O(log count) appends, each on progressively doubling strings, for
;; O(count * (string-length piece)) total work.
(define (repeat-string piece count)
  (cond
    ((<= count 0) "")
    ((= count 1) piece)
    (else
     (let ((half (repeat-string piece (quotient count 2))))
       (if (even? count)
           (string-append half half)
           (string-append half half piece))))))

;; A grapheme here follows the common extended-cluster cases needed by the
;; padding utilities: CRLF, Hangul syllables, combining and spacing marks,
;; prepend characters, emoji modifiers, ZWJ joins, and paired regional
;; indicators. Boundary properties use Unicode 15.1 data, including
;; extended pictographic and Indic conjunct properties.  Ordinary string APIs remain code-point based.
(define (%code-point-between? code low high)
  (and (<= low code) (<= code high)))

(define (%string-grapheme-regional-indicator? char)
  (%code-point-between? (char->integer char) #x1F1E6 #x1F1FF))

;; Hangul clusters join leading, vowel, and trailing jamo, including
;; precomposed syllables followed by a trailing jamo.
(define (%string-grapheme-hangul-class char)
  (let ((code (char->integer char)))
    (cond ((or (%code-point-between? code #x1100 #x115F)
               (%code-point-between? code #xA960 #xA97C)) 'L)
          ((or (%code-point-between? code #x1160 #x11A7)
               (%code-point-between? code #xD7B0 #xD7C6)) 'V)
          ((or (%code-point-between? code #x11A8 #x11FF)
               (%code-point-between? code #xD7CB #xD7FB)) 'T)
          ((%code-point-between? code #xAC00 #xD7A3)
           (if (zero? (modulo (- code #xAC00) 28)) 'LV 'LVT))
          (else #f))))

(define (%string-grapheme-hangul-join? previous current)
  (let ((left (%string-grapheme-hangul-class previous))
        (right (%string-grapheme-hangul-class current)))
    (or (and (eq? left 'L) (memq right '(L V LV LVT)))
        (and (memq left '(LV V)) (memq right '(V T)))
        (and (memq left '(LVT T)) (eq? right 'T)))))

(define (%string-grapheme-boundaries str)
  (let ((length (string-length str)))
    (let loop ((i 0)
               (boundaries (if (> length 0) '(0) '()))
               (previous #f)
               (previous-property 0)
               (regional-run 0)
               (emoji-prefix? #f)
               (emoji-zwj? #f)
               (indic-state 0))
      (if (= i length)
          (reverse (cons length boundaries))
          (let* ((current (string-ref str i))
                 (flags (%char-grapheme-property current))
                 (current-property (bitwise-and flags 7))
                 (pictographic? (not (zero? (bitwise-and flags 8))))
                 (indic-consonant? (not (zero? (bitwise-and flags 16))))
                 (indic-linker? (not (zero? (bitwise-and flags 32))))
                 (indic-extend? (not (zero? (bitwise-and flags 64))))
                 (regional? (%string-grapheme-regional-indicator? current))
                 (previous-regional?
                  (and previous
                       (%string-grapheme-regional-indicator? previous)))
                 (joined? (and emoji-zwj? pictographic?))
                 (indic-joined? (and (= indic-state 2) indic-consonant?))
                 (current-zwj? (char=? current #\x200d))
                 (paired-regional?
                  (and regional? previous-regional? (odd? regional-run)))
                 (boundary?
                  (and (> i 0)
                       (not (and (char=? previous #\return)
                                 (char=? current #\newline)))
                       (or (= previous-property 1) (= current-property 1)
                           (char=? previous #\return) (char=? previous #\newline)
                           (char=? current #\return) (char=? current #\newline)
                           (not (or (%string-grapheme-hangul-join? previous current)
                                    (= current-property 2) (= current-property 3)
                                    (= previous-property 4)
                                    indic-joined?
                                    joined?
                                    current-zwj?
                                    paired-regional?)))))
                 (next-boundaries (if boundary?
                                     (cons i boundaries)
                                     boundaries))
                 (next-regional-run (if regional? (+ regional-run 1) 0))
                 (next-emoji-prefix? (or pictographic?
                                         (and (= current-property 2) emoji-prefix?)))
                 (next-emoji-zwj? (and current-zwj? emoji-prefix?))
                 (next-indic-state (cond (indic-consonant? 1)
                                         (indic-linker? (if (> indic-state 0) 2 0))
                                         (indic-extend? indic-state)
                                         (else 0))))
            (loop (+ i 1) next-boundaries current current-property next-regional-run
                  next-emoji-prefix? next-emoji-zwj? next-indic-state))))))

(define (%string-grapheme-count str)
  (- (length (%string-grapheme-boundaries str)) 1))

(define (string-padder . args)
  (check-keyword-args args '(where fill-with clip?) "string-padder")
  (let ((where (keyword-arg args 'where 'leading))
        (fill-with (keyword-arg args 'fill-with " "))
        (clip? (keyword-arg args 'clip? #t)))
    (if (not (or (eq? where 'leading) (eq? where 'trailing)))
        (error "string-padder: where must be leading or trailing"))
    (if (or (not (string? fill-with))
            (not (= (%string-grapheme-count fill-with) 1)))
        (error "string-padder: fill-with must contain exactly one grapheme"))
    (if (not (boolean? clip?))
        (error "string-padder: clip? must be boolean"))
    (lambda (str len)
      (%require-nonnegative-integer "string-padder" len)
      (let* ((boundaries (%string-grapheme-boundaries str))
             (n (- (length boundaries) 1)))
        (cond
          ((< n len)
           (let ((padding (repeat-string fill-with (- len n))))
             (if (eq? where 'trailing)
                 (string-append str padding)
                 (string-append padding str))))
          ((and clip? (> n len))
           (let ((start (if (eq? where 'trailing)
                            0
                            (list-ref boundaries (- n len))))
                 (end (if (eq? where 'trailing)
                          (list-ref boundaries len)
                          (string-length str))))
             (string-slice str start end)))
          (else str))))))

; True when every character is its own grapheme cluster: nothing at or
; above U+0300 (combining marks, joiners, regional indicators, Hangul
; jamo, emoji modifiers...) and no #\return, which pairs with #\newline.
(define (%string-trivial-graphemes? str)
  (let ((n (string-length str)))
    (let loop ((i 0))
      (or (= i n)
          (let ((c (string-ref str i)))
            (and (char<? c #\x300)
                 (not (char=? c #\return))
                 (loop (+ i 1))))))))

; string-pad-left/right on text and fill that need no grapheme analysis.
; Anything else, and every error, goes through string-padder.
(define (%pad-string who where str k fill)
  (if (and (string? str)
           (char? fill)
           (exact-nonnegative-integer? k)
           (<= k 2305843009213693951) ; else string-padder reports it
           (char<? fill #\x300)
           (not (char=? fill #\return))
           (%string-trivial-graphemes? str))
      (let ((n (string-length str)))
        (cond ((< n k)
               (let ((padding (make-string (- k n) fill)))
                 (if (eq? where 'trailing)
                     (string-append str padding)
                     (string-append padding str))))
              ((> n k)
               (if (eq? where 'trailing)
                   (string-slice str 0 k)
                   (string-slice str (- n k) n)))
              (else str)))
      ((string-padder 'where where
                      'fill-with (string fill))
       str
       k)))

(define (string-pad-left str k . maybe-char)
  (if (> (length maybe-char) 1)
      (error "string-pad-left: too many arguments"))
  (%pad-string "string-pad-left" 'leading str k
               (if (null? maybe-char) #\space (car maybe-char))))

(define (string-pad-right str k . maybe-char)
  (if (> (length maybe-char) 1)
      (error "string-pad-right: too many arguments"))
  (%pad-string "string-pad-right" 'trailing str k
               (if (null? maybe-char) #\space (car maybe-char))))

(define (trim-procedure to-trim)
  (cond ((procedure? to-trim) to-trim)
        ((char? to-trim) (lambda (ch) (char=? ch to-trim)))
        ((char-set? to-trim) (lambda (ch) (char-in-set? ch to-trim)))
        (else (error "string-trimmer: unsupported trim predicate" to-trim))))

(define (string-trimmer . args)
  (check-keyword-args args '(where to-trim copier copy?) "string-trimmer")
  (let ((where (keyword-arg args 'where 'both))
        (to-trim (trim-procedure (keyword-arg args 'to-trim char-whitespace?)))
        (copy? (keyword-arg args 'copy? #f))
        (copier (keyword-arg args 'copier string-slice)))
    (if (not (or (eq? where 'leading)
                 (eq? where 'trailing)
                 (eq? where 'both)))
        (error "string-trimmer: where must be leading, trailing, or both"))
    (if (not (boolean? copy?))
        (error "string-trimmer: copy? must be boolean"))
    (if (not (procedure? copier))
        (error "string-trimmer: copier must be a procedure"))
    (if copy? (set! copier substring))
    (lambda (str)
      (let* ((len (string-length str))
             (start (if (or (eq? where 'leading) (eq? where 'both))
                        (let loop ((i 0))
                          (if (and (< i len) (to-trim (string-ref str i)))
                              (loop (+ i 1))
                              i))
                        0))
             (end (if (or (eq? where 'trailing) (eq? where 'both))
                      (let loop ((i (- len 1)))
                        (if (and (>= i start) (to-trim (string-ref str i)))
                            (loop (- i 1))
                            (+ i 1)))
                      len)))
        (copier str start end)))))

(define (string-replace str char1 char2)
  (if (not (char? char1))
      (error "string-replace: expected first character"))
  (if (not (char? char2))
      (error "string-replace: expected replacement character"))
  (list->string
    (map (lambda (ch) (if (char=? ch char1) char2 ch))
         (string->list str))))

(define (%require-string-range who str start end)
  (if (not (string? str))
      (%wrong-type who str))
  (%require-index-range who start end (string-length str))
  #t)

(define (string-copy! to at from . rest)
  (if (> (length rest) 2)
      (error "string-copy!: too many arguments"))
  (let* ((start (if (pair? rest) (car rest) 0))
         (rest2 (if (pair? rest) (cdr rest) '()))
         (end (if (pair? rest2) (car rest2)
                  (if (string? from) (string-length from) 0))))
    (%require-string-range "string-copy!" from start end)
    (if (not (string? to))
        (%wrong-type "string-copy!" to))
    (%require-nonnegative-integer "string-copy!" at)
    (let ((count (- end start)))
      (if (or (> at (string-length to))
              (> count (- (string-length to) at)))
          (%bad-range "string-copy!" at))
      ; %string-copy-range! rejects an immutable destination even when
      ; nothing is copied, after these range checks, as MIT orders them.
      (%string-copy-range! to at from start end))))

;;; ============================================================================
;;; Additional R7RS compatibility procedures
;;; ============================================================================

(define (boolean=? first second . rest)
  (and (boolean? first)
       (boolean? second)
       (eq? first second)
       (let loop ((xs rest))
         (or (null? xs)
             (and (boolean? (car xs))
                  (eq? first (car xs))
                  (loop (cdr xs)))))))

(define (call-with-port port proc)
  (let ((returned? #f))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (call-with-values
          (lambda () (proc port))
          (lambda results
            (set! returned? #t)
            (apply values results))))
      (lambda ()
        (if returned?
            (close-port port))))))

(define (close-port port)
  (cond
    ((input-port? port) (close-input-port port))
    ((output-port? port) (close-output-port port))
    (else (%wrong-type "close-port" port))))

(define exact inexact->exact)
(define inexact exact->inexact)

(define (exact-integer? x)
  (and (integer? x) (exact? x)))

(define (exact-integer-sqrt n)
  (if (not (exact-nonnegative-integer? n))
      (error "exact-integer-sqrt: expected exact nonnegative integer" n)
      (if (< n 2)
          (values n 0)
          (let ((root (%integer-sqrt n)))
            (values root (- n (* root root)))))))

; The floor of the square root of n >= 1, by integer Newton iteration. From an
; overestimate the iterates decrease monotonically to the floor; stop at the
; first one that does not decrease. The root of the upper half of the bits,
; rounded up, is an overestimate that is a step or two away.
(define (%integer-sqrt n)
  (let* ((bits (%integer-length n))
         (low (quotient bits 4)))
    (let loop ((x (if (< bits 16)
                      256
                      (arithmetic-shift
                       (+ 1 (%integer-sqrt (arithmetic-shift n (* -2 low))))
                       low))))
      (let ((y (quotient (+ x (quotient n x)) 2)))
        (if (>= y x)
            x
            (loop y))))))

(define (exact-nonnegative-integer? x)
  (and (exact-integer? x) (>= x 0)))

(define (exact-rational? x)
  (and (rational? x) (exact? x)))

(define (1+ z) (+ z 1))
(define (-1+ z) (- z 1))

(define (copysign x y)
  (let ((mag (abs x)))
    (if (or (< y 0)
            (and (= y 0) (< (/ 1.0 y) 0)))
        (- mag)
        mag)))

(define (integer-select divproc n d selector)
  (call-with-values
    (lambda () (divproc n d))
    selector))

(define (euclidean/ n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r)
      (cond
        ((< r 0)
         (if (> d 0)
             (values (- q 1) (+ r d))
             (values (+ q 1) (- r d))))
        (else (values q r))))))

(define (ceiling/ n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r)
      (if (and (not (= r 0))
               (or (and (> n 0) (> d 0))
                   (and (< n 0) (< d 0))))
          (values (+ q 1) (- r d))
          (values q r)))))

(define (round/ n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r)
      (let* ((abs-r (abs r))
             (abs-d (abs d))
             (twice-r (* 2 abs-r))
             (same-sign? (or (and (> n 0) (> d 0))
                             (and (< n 0) (< d 0))))
             (adjust? (or (> twice-r abs-d)
                          (and (= twice-r abs-d) (odd? q)))))
        (if adjust?
            (if same-sign?
                (values (+ q 1) (- r d))
                (values (- q 1) (+ r d)))
            (values q r))))))

(define (euclidean-quotient n d)
  (integer-select euclidean/ n d (lambda (q r) q)))

(define (euclidean-remainder n d)
  (integer-select euclidean/ n d (lambda (q r) r)))

(define (floor-quotient n d)
  (call-with-values
    (lambda () (floor/ n d))
    (lambda (q r) q)))

(define (floor-remainder n d)
  (call-with-values
    (lambda () (floor/ n d))
    (lambda (q r) r)))

(define (ceiling-quotient n d)
  (integer-select ceiling/ n d (lambda (q r) q)))

(define (ceiling-remainder n d)
  (integer-select ceiling/ n d (lambda (q r) r)))

(define (truncate-quotient n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r) q)))

(define (truncate-remainder n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r) r)))

(define (round-quotient n d)
  (integer-select round/ n d (lambda (q r) q)))

(define (round-remainder n d)
  (integer-select round/ n d (lambda (q r) r)))

(define integer-floor floor-quotient)
(define integer-ceiling ceiling-quotient)
(define integer-truncate truncate-quotient)
(define integer-round round-quotient)

(define (integer-divide n d)
  (call-with-values
    (lambda () (truncate/ n d))
    (lambda (q r) (vector q r))))

(define (integer-divide-quotient qr)
  (vector-ref qr 0))

(define (integer-divide-remainder qr)
  (vector-ref qr 1))

(define (modexp b e m)
  (if (not (exact-integer? b))
      (error "modexp: base must be an exact integer"))
  (if (not (exact-nonnegative-integer? e))
      (error "modexp: exponent must be a nonnegative exact integer"))
  (if (not (and (exact-integer? m) (> m 0)))
      (error "modexp: modulus must be a positive exact integer"))
  ; MIT returns 1 for exponent zero even with modulus one.  Reduce only
  ; after an exponent bit is consumed so that identity is preserved.
  (let loop ((base (modulo b m))
             (exp e)
             (result 1))
    (cond
      ((= exp 0) result)
      ((odd? exp)
       (loop (modulo (* base base) m)
             (quotient exp 2)
             (modulo (* result base) m)))
      (else
       (loop (modulo (* base base) m)
             (quotient exp 2)
             result)))))

(define (floor->exact x) (exact (floor x)))
(define (ceiling->exact x) (exact (ceiling x)))
(define (truncate->exact x) (exact (truncate x)))
(define (round->exact x) (exact (round x)))

(define (rationalize->exact x y)
  (exact (rationalize x y)))

(define (simplest-rational x y)
  (rationalize (/ (+ x y) 2) (/ (abs (- y x)) 2)))

(define (simplest-exact-rational x y)
  (exact (simplest-rational x y)))

(define logp1 log1p)
(define (exp2 z) (expt 2 z))
(define (exp10 z) (expt 10 z))
(define (exp2m1 z) (expm1 (* z (log 2))))
(define (exp10m1 z) (expm1 (* z (log 10))))
(define (log2 z) (/ (log z) (log 2)))
(define (log10 z) (/ (log z) (log 10)))
(define (log2p1 z) (/ (log1p z) (log 2)))
(define (log10p1 z) (/ (log1p z) (log 10)))
(define (log1mexp x)
  (cond ((<= x (- (log 2))) (log1p (- (exp x))))
        ((zero? x) -inf.0)
        (else (log (- (expm1 x))))))

(define (versin z) (- 1 (cos z)))
(define (exsec z) (/ (versin z) (cos z)))
(define (aversin z) (acos (- 1 z)))
(define (aexsec z) (acos (/ 1 (+ 1 z))))

(define (logistic x)
  (if (< x 0)
      (let ((e (exp x))) (/ e (+ 1 e)))
      (/ 1 (+ 1 (exp (exact->inexact (- x)))))))

(define (logit p)
  (log (/ p (- 1 p))))

(define (logistic-1/2 x)
  (- (logistic x) 1/2))

(define (logit1/2+ p)
  (logit (+ 1/2 p)))

(define (log-logistic x)
  (- (log1pexp (- x))))

(define (logit-exp x)
  (- x (log1mexp x)))

(define (logsumexp xs)
  (%require-proper-list "logsumexp" xs)
  (if (null? xs)
      (log 0)
      (let ((m (apply max xs)))
        (if (infinite? m)
            m
            (+ m (log (apply + (map (lambda (x) (exp (- x m))) xs))))))))

(define pi (acos -1))
(define (sin-pi* x) (sin (* pi x)))
(define (cos-pi* x) (cos (* pi x)))
(define (tan-pi* x) (tan (* pi x)))
(define (versin-pi* x) (versin (* pi x)))
(define (exsec-pi* x) (exsec (* pi x)))
(define (asin/pi x) (/ (asin x) pi))
(define (acos/pi x) (/ (acos x) pi))
(define (atan/pi x) (/ (atan x) pi))
(define (atan2/pi y x) (/ (atan y x) pi))
(define (aversin/pi x) (/ (aversin x) pi))
(define (aexsec/pi x) (/ (aexsec x) pi))

(define (rsqrt z) (/ 1 (sqrt z)))
(define (compound z1 z2) (expt (+ 1 z1) z2))
(define (compoundm1 z1 z2) (expm1 (* z2 (log1p z1))))
(define (conjugate z)
  (make-rectangular (real-part z) (- (imag-part z))))

;; Unicode Nd digits occur in contiguous runs that start at digit zero, so a
;; digit's value is its offset from the start of its run, modulo 10 (the
;; mathematical digits U+1D7CE..U+1D7FF are five adjacent runs).
(define (digit-value ch)
  (let ((code (and (char? ch) (char->integer ch))))
    (if (and code (<= 48 code) (<= code 57))
        (- code 48)                     ; ASCII 0-9
        (%digit-value-unicode ch))))

; Other decimal digits come in runs of ten starting at zero: count back to
; the start of the run.
(define (%digit-value-unicode ch)
  (and (char-numeric? ch)
       (let loop ((n (char->integer ch)) (k 0))
         (if (and (> n 0) (< k 50) (char-numeric? (integer->char (- n 1))))
             (loop (- n 1) (+ k 1))
             (modulo k 10)))))

(define (char-alphanumeric? ch)
  (if (not (char? ch))
      (error "char-alphanumeric?: expected character"))
  (or (char-alphabetic? ch) (char-numeric? ch)))

(define (char->digit ch . maybe-radix)
  (if (not (char? ch))
      (error "char->digit: expected character"))
  (if (and (pair? maybe-radix) (pair? (cdr maybe-radix)))
      (error "char->digit: too many arguments"))
  (let ((radix (if (null? maybe-radix) 10 (car maybe-radix))))
    (if (or (not (exact-integer? radix)) (< radix 2) (> radix 36))
        (%wrong-type "char->digit" radix))
    (let* ((code (char->integer ch))
           (digit (cond ((< code 48) #f)
                        ((<= code 57) (- code 48))          ; 0-9
                        ((< code 65) #f)
                        ((<= code 90) (- code 55))          ; A-Z
                        ((< code 97) #f)
                        ((<= code 122) (- code 87))         ; a-z
                        ((< code 128) #f)
                        (else (%digit-value-unicode ch)))))
      (and digit (< digit radix) digit))))

(define (digit->char digit . maybe-radix)
  (if (> (length maybe-radix) 1)
      (error "digit->char: too many arguments"))
  (let ((radix (if (null? maybe-radix) 10 (car maybe-radix))))
    (if (or (not (integer? radix)) (not (exact? radix))
            (< radix 2) (> radix 36))
        (%wrong-type "digit->char" radix))
    (%require-nonnegative-integer "digit->char" digit)
    (if (>= digit radix)
        (%bad-range "digit->char" digit))
    ; MIT/GNU Scheme produces lower-case letters for digits above 9.
    (integer->char
     (if (< digit 10)
         (+ (char->integer #\0) digit)
         (+ (char->integer #\a) (- digit 10))))))

(define (char->name ch)
  (if (not (char? ch))
      (error "char->name: expected character"))
  (let ((code (char->integer ch)))
    (cond ((= code 7) "alarm")
          ((= code 8) "backspace")
          ((= code 127) "delete")
          ((= code 27) "escape")
          ((= code 10) "newline")
          ((= code 0) "null")
          ((= code 13) "return")
          ((= code 32) "space")
          ((= code 9) "tab")
          ((and (> code 32) (< code 127)) (string ch))
          (else (string-append "x" (number->string code 16))))))

(define (name->char name)
  (if (not (string? name))
      (error "name->char: expected string"))
  (if (= (string-length name) 1)
      (string-ref name 0)
      (let ((special
             (cond ((string-ci=? name "alarm") 7)
                   ((string-ci=? name "backspace") 8)
                   ((string-ci=? name "delete") 127)
                   ((string-ci=? name "escape") 27)
                   ((string-ci=? name "newline") 10)
                   ((string-ci=? name "null") 0)
                   ((string-ci=? name "return") 13)
                   ((string-ci=? name "space") 32)
                   ((string-ci=? name "tab") 9)
                   ((string-ci=? name "altmode") 27)
                   ((string-ci=? name "linefeed") 10)
                   ((string-ci=? name "nul") 0)
                   ((string-ci=? name "page") 12)
                   ((string-ci=? name "rubout") 127)
                   (else #f))))
        ;; Code point zero is a valid result for "null" but is false in
        ;; Scheme, so distinguish the absent-name sentinel explicitly.
        (if (not (eq? special #f))
            (integer->char special)
            (if (and (> (string-length name) 1)
                     (or (char=? (string-ref name 0) #\x)
                         (char=? (string-ref name 0) #\X)
                         (and (> (string-length name) 2)
                              (char-ci=? (string-ref name 0) #\u)
                              (char=? (string-ref name 1) #\+))))
                (let ((code (string->number
                             (substring name
                                        (if (char=? (string-ref name 1) #\+)
                                            2
                                            1)
                                        (string-length name))
                             16)))
                  (if (and code (integer? code) (exact? code))
                      (integer->char code)
                      (%bad-range "name->char" name)))
                (%bad-range "name->char" name))))))

;;; ============================================================================
;;; Pathname/File Utilities
;;; ============================================================================

(define (path-separator) "/")

(define (path-absolute? path)
  (and (> (string-length path) 0)
       (char=? (string-ref path 0) #\/)))

(define (path-strip-trailing-separators path)
  (let loop ((end (string-length path)))
    (if (and (> end 1) (char=? (string-ref path (- end 1)) #\/))
        (loop (- end 1))
        (substring path 0 end))))

(define (path-join . parts)
  (define (empty-part? s) (= (string-length s) 0))
  (define (trim-left s)
    (let loop ((i 0))
      (if (and (< i (string-length s)) (char=? (string-ref s i) #\/))
          (loop (+ i 1))
          (substring s i (string-length s)))))
  (define (trim-right s)
    (path-strip-trailing-separators s))
  (let loop ((parts parts) (out ""))
    (cond ((null? parts) (if (string=? out "") "." out))
          ((empty-part? (car parts)) (loop (cdr parts) out))
          ((or (string=? out "") (path-absolute? (car parts)))
           (loop (cdr parts) (trim-right (car parts))))
          (else
           (let ((left (trim-right out))
                 (right (trim-left (car parts))))
             (loop (cdr parts)
                   (if (string=? left "/")
                       (string-append left right)
                       (string-append left "/" right))))))))

(define (path-basename path)
  (let* ((p (path-strip-trailing-separators path))
         (len (string-length p)))
    (let loop ((i (- len 1)))
      (cond ((< i 0) p)
            ((char=? (string-ref p i) #\/) (substring p (+ i 1) len))
            (else (loop (- i 1)))))))

(define (path-directory path)
  (let* ((p (path-strip-trailing-separators path))
         (len (string-length p)))
    (let loop ((i (- len 1)))
      (cond ((< i 0) ".")
            ((char=? (string-ref p i) #\/)
             (if (= i 0) "/" (substring p 0 i)))
            (else (loop (- i 1)))))))

(define (path-extension path)
  (let ((base (path-basename path)))
    (let loop ((i (- (string-length base) 1)))
      (cond ((<= i 0) "")
            ((char=? (string-ref base i) #\.) (substring base (+ i 1) (string-length base)))
            (else (loop (- i 1)))))))

(define (path-with-extension path extension)
  (let* ((base (path-basename path))
         (dir (path-directory path))
         (stem
          (let loop ((i (- (string-length base) 1)))
            (cond ((<= i 0) base)
                  ((char=? (string-ref base i) #\.) (substring base 0 i))
                  (else (loop (- i 1)))))))
    (path-join dir
               (string-append stem
                              (if (and (> (string-length extension) 0)
                                       (not (char=? (string-ref extension 0) #\.)))
                                  "."
                                  "")
                              extension))))

(define *supported-r7rs-environments*
  '((scheme base)
    (scheme case-lambda)
    (scheme char)
    (scheme complex)
    (scheme cxr)
    (scheme eval)
    (scheme file)
    (scheme inexact)
    (scheme lazy)
    (scheme load)
    (scheme process-context)
    (scheme read)
    (scheme repl)
    (scheme sort)
    (scheme time)
    (scheme write)))

(define (%valid-r7rs-import-identifiers? identifiers)
  (and (proper-list? identifiers)
       (every symbol? identifiers)))

(define (%valid-r7rs-rename-list? renames)
  (and (proper-list? renames)
       (every (lambda (rename)
                (and (proper-list? rename)
                     (= (length rename) 2)
                     (symbol? (car rename))
                     (symbol? (cadr rename))))
              renames)))

(define (%valid-r7rs-prefix? args)
  (and (pair? args) (null? (cdr args)) (symbol? (car args))))

(define (supported-r7rs-environment? spec)
  (let loop ((spec spec) (seen '()))
    (and (pair? spec) (pair? (cdr spec))
         (not (memq spec seen))
         (case (car spec)
           ((scheme) (and (member spec *supported-r7rs-environments*) #t))
           ((only except)
            (and (%valid-r7rs-import-identifiers? (cddr spec))
                 (loop (cadr spec) (cons spec seen))))
           ((prefix)
            (and (%valid-r7rs-prefix? (cddr spec))
                 (loop (cadr spec) (cons spec seen))))
           ((rename)
            (and (%valid-r7rs-rename-list? (cddr spec))
                 (loop (cadr spec) (cons spec seen))))
           (else #f)))))

(define (environment . specs)
  (for-each
    (lambda (spec)
      (if (not (supported-r7rs-environment? spec))
          (error "environment: unsupported library specifier" spec)))
    specs)
  (%r7rs-environment specs))

;; User exports carry a reference to the original binding and its syntax
;; flag. Built-in entries carry the source symbol. Import modifiers change
;; only the external name, including when a library re-exports an import.
(define *library-exports* '())

(define (%import-set-bindings spec)
  (%resolve-import-set spec #f))

;; Small modifiers use the existing alist directly. For long request
;; lists, index both sides once and reuse the request index for selection
;; or simultaneous renaming. Filter/map still follow the inner export order.
(define (%checked-import-names names inner message spec)
  (let* ((index (%record-name-index names))
         (exports (and index (%lset-index make-strong-eq-hash-table
                                          (map car inner)))))
    (if (not (every (lambda (id)
                      (if exports (hash-table-exists? exports id) (assq id inner)))
                    names))
        (error message spec))
    index))

(define (%select-import-bindings inner args spec)
  (let ((message "import: unknown or invalid identifier"))
    (if (not (%valid-r7rs-import-identifiers? args))
        (error message spec))
    (let ((index (%checked-import-names args inner message spec))
          (only? (eq? (car spec) 'only)))
      (filter (lambda (b)
                (let ((selected (if index
                                    (hash-table-exists? index (car b))
                                    (memq (car b) args))))
                  (if only? selected (not selected))))
              inner))))

(define (%rename-import-bindings inner args spec)
  (let ((message "import: unknown or invalid rename"))
    (if (not (%valid-r7rs-rename-list? args))
        (error message spec))
    (let* ((names (map car args))
           (index (%checked-import-names names inner message spec)))
      (if (%record-duplicates? names index)
          (error message spec))
      (if index
          (for-each (lambda (r) (hash-table-set! index (car r) r)) args))
      (let ((renamed
             (map (lambda (b)
                    (let ((r (if index
                                 (hash-table-ref/default index (car b) #f)
                                 (assq (car b) args))))
                      (if r (cons (cadr r) (cdr b)) b)))
                  inner)))
        (if (record-duplicates? (map car renamed))
            (error "import: conflicting renamed identifiers" spec))
        renamed))))

(define (%resolve-import-set spec resolve?)
  (if (and (pair? spec) (memq (car spec) '(only except prefix rename))
           (pair? (cdr spec))
           (or (not (eq? (car spec) 'prefix)) (pair? (cddr spec))))
      (let ((inner (%resolve-import-set (cadr spec) resolve?))
            (args (cddr spec)))
        (and inner
             (case (car spec)
               ((only except) (%select-import-bindings inner args spec))
               ((rename) (%rename-import-bindings inner args spec))
               ((prefix)
                (if (not (%valid-r7rs-prefix? args))
                    (error "import: invalid prefix" spec))
                (let ((prefix (symbol->string (car args))))
                  (map (lambda (b)
                         (cons (string->symbol
                                (string-append prefix (symbol->string (car b))))
                               (cdr b)))
                       inner))))))
      (let ((entry (assoc spec *library-exports*)))
        (cond (entry (if resolve? (cdr entry)
                         (map (lambda (b) (cons (car b) (car b))) (cdr entry))))
              ((member spec *supported-r7rs-environments*)
               (map (lambda (n) (cons n n))
                    (%r7rs-library-binding-names spec)))
              (else #f)))))

;; Core forms and the cond markers have binding-aware alias handling.
;; syntax-rules markers and quasiquote markers need separate support.
(define %importable-core-forms
  '(quote lambda if define set! begin letrec cond and or cond-expand
    define-syntax let-syntax letrec-syntax else =>))

(define (%import-definition binding rename)
  (let ((name (car binding)) (source (cdr binding)))
    (cond
      ((pair? source)
       (if (cdr source)
           `(,(rename 'define-syntax) ,name (%import-syntax ,(car source)))
           `(,(rename 'define) ,name (,(rename 'quote) ,(car source)))))
      ;; The standard environment already supplies unmodified built-ins.
      ((eq? name source) #f)
      ((memq source %importable-core-forms)
       (let ((rest (gensym)))
         `(,(rename 'define-syntax) ,name
           (%import-core-syntax ,source
             (,(rename 'syntax-rules) ()
               ((_ . ,rest) (,(rename source) . ,rest)))))))
      (else
       (%import-definition
        (cons name (%library-reference source system-global-environment))
        rename)))))

;; Keep the reference inside a pair. Binding it directly to a Scheme
;; variable would make that variable an alias and dereference it on read.
(define (%library-reference source env)
  (cons (%import-binding-reference source env)
        (%syntax-transformer? (eval source env))))

(define-syntax import
  (er-macro-transformer
   (lambda (form rename compare)
     (let ((defs '()))
       (for-each
        (lambda (spec)
          (let ((bindings (%resolve-import-set spec #t)))
            (if (not bindings)
                (error "import: unknown or malformed library" spec))
            (for-each
             (lambda (binding)
               (let ((def (%import-definition binding rename)))
                 (if def (set! defs (cons def defs)))))
             bindings)))
        (cdr form))
       (cons (rename 'begin) (reverse defs))))))

(define (%library-export spec env)
  (if (not (or (symbol? spec)
               (and (pair? spec) (eq? (car spec) 'rename)
                    (proper-list? spec) (= (length spec) 3)
                    (symbol? (cadr spec)) (symbol? (caddr spec)))))
      (error "define-library: invalid export" spec))
  (let* ((source (if (symbol? spec) spec (cadr spec)))
         (name (if (symbol? spec) spec (caddr spec))))
    ;; Unshadowed core forms have no value cell. Keep their keyword so
    ;; import can build the usual core alias under the external name.
    (cons name (if (memq source %importable-core-forms)
                   (guard (e (#t source)) (%library-reference source env))
                   (%library-reference source env)))))

(define (%define-library name clauses)
  ;; Start with a fresh copy of the standard bindings, never the caller's
  ;; frame. Evaluate forms separately so earlier syntax is available to the
  ;; compiler of the next form. Publish only after all exports resolve.
  (if (not (and (pair? name) (proper-list? name)
                (every (lambda (part)
                         (or (symbol? part)
                             (and (integer? part) (exact? part) (>= part 0))))
                       name)))
      (error "define-library: invalid name" name))
  (let ((env (%r7rs-environment)) (exports '()) (body '()))
    (for-each
     (lambda (clause)
       (if (not (and (pair? clause) (proper-list? clause)))
           (error "define-library: invalid declaration" clause))
       (case (car clause)
         ((import) (eval clause env))
         ((export) (set! exports (append (cdr clause) exports)))
         ((begin) (set! body (append (reverse (cdr clause)) body)))
         ((include include-ci) (set! body (cons clause body)))
         (else (error "define-library: unknown declaration" clause))))
     clauses)
    (for-each (lambda (form) (eval form env)) (reverse body))
    (let ((bindings (map (lambda (spec) (%library-export spec env)) exports))
          (entry (assoc name *library-exports*)))
      (if (record-duplicates? (map car bindings))
          (error "define-library: duplicate export" name))
      (if entry
          (set-cdr! entry bindings)
          (set! *library-exports* (cons (cons name bindings) *library-exports*)))
      (if #f #f))))

(define-syntax define-library
  (syntax-rules ()
    ((_ name clause ...)
     (%define-library 'name '(clause ...)))))

(define-syntax include
  (syntax-rules ()
    ((include filename ...)
     (begin (load filename) ...))))

(define-syntax include-ci
  (syntax-rules ()
    ((include-ci filename ...)
     (include filename ...))))

;; Internal definitions, which are letrec* by definition: each init sees the
;; ones before it assigned, and an init that assigns an earlier variable
;; keeps that assignment - (letrec* ((x 1) (y (set! x 9))) x) is 9, as in
;; MIT. letrec puts the earlier variables back after each init (it binds its
;; inits as if to temporaries), so it cannot stand in for letrec*. Reading a
;; later variable early is still "Unassigned variable: NAME".
(define-syntax letrec*
  (syntax-rules ()
    ((letrec* ((var init) ...) body ...)
     (let ()
       (define var init) ...
       (let () body ...)))))

(define (list-set! lst k obj)
  (set-car! (list-tail lst k) obj))

(define (port? obj)
  (or (input-port? obj) (output-port? obj)))

(define (i/o-port? obj)
  (and (input-port? obj) (output-port? obj)))

(define (square x)
  (* x x))

(define (string->vector str . rest)
  (if (> (length rest) 2)
      (error "string->vector: too many arguments"))
  (let* ((start (if (null? rest) 0 (car rest)))
         (end (if (or (null? rest) (null? (cdr rest)))
                  (string-length str)
                  (cadr rest))))
    (%require-string-range "string->vector" str start end)
    (%string-range->vector str start end)))

(define (symbol=? first second . rest)
  (if (not (symbol? first))
      (error "symbol=?: expected symbol" first))
  (let loop ((next second) (remaining rest))
    (if (not (symbol? next))
        (error "symbol=?: expected symbol" next))
    (and (eq? first next)
         (or (null? remaining)
             (loop (car remaining) (cdr remaining))))))

(define (vector->string vec . rest)
  (if (> (length rest) 2)
      (error "vector->string: too many arguments"))
  (let* ((start (if (null? rest) 0 (car rest)))
         (end (if (or (null? rest) (null? (cdr rest)))
                  (vector-length vec)
                  (cadr rest))))
    (%require-vector-range "vector->string" vec start end)
    (%vector-range->string vec start end)))

;;; ============================================================================
;;; SRFI-2: and-let* (guarded evaluation)
;;; ============================================================================

;; (and-let* ((var expr) ...) body ...)
;; Sequential binding with short-circuit on #f
(define-syntax and-let*
  (syntax-rules ()
    ((and-let* ())
     #t)
    ((and-let* () body body* ...)
     (let () body body* ...))
    ;; With no body, the final clause supplies the result itself.
    ((and-let* ((var expr))) (let ((var expr)) var))
    ((and-let* ((expr))) expr)
    ((and-let* (var)) var)
    ((and-let* ((expr) more ...) body ...)
     (if expr
         (and-let* (more ...) body ...)
         #f))
    ((and-let* ((var expr) more ...) body ...)
     (let ((var expr))
       (if var
           (and-let* (more ...) body ...)
           #f)))
    ((and-let* (var more ...) body ...)
     (if var
         (and-let* (more ...) body ...)
         #f))))

;;; ============================================================================
;;; MIT library procedures
;;; ============================================================================
;;; List, vector, stream, debugging and timing procedures from MIT/GNU Scheme
;;; 12.1, with its argument orders, empty-input results and error cases.

;;; --- Lists ------------------------------------------------------------------

; fold-left - fold from the left with the accumulator first: (proc acc elt ...)
; over one or more lists, stopping at the shortest (MIT).
(define (fold-left proc initial lst . more-lists)
  (%require-circular-lists "fold" (cons lst more-lists))   ; as MIT names it
  (if (null? more-lists)
      (let loop ((lst lst) (acc initial))
        (if (if (pair? lst) #f (%null-list? lst "fold"))
            acc
            (let ((next (proc acc (car lst))))
              (loop (cdr lst) next))))
      (if (null? (cdr more-lists))
          (let loop ((a lst) (b (car more-lists)) (acc initial))
            (if (and (pair? a) (pair? b))
                (let ((next (proc acc (car a) (car b))))
                  (loop (cdr a) (cdr b) next))
                (begin (%null-list? a "fold") (%null-list? b "fold") acc)))
          (let loop ((lists (cons lst more-lists)) (acc initial))
            (if (%fold-list-end? lists "fold")
                acc
                (let ((next (apply proc acc (%cars lists))))
                  (loop (%cdrs lists) next)))))))

; reduce-left - left-associative reduce: (((a b) c) d); initial only for ().
(define (reduce-left proc initial lst)
  (if (not (list? lst))
      (%wrong-type "reduce-left" lst))   ; the whole list, as MIT reports it
  (if (null? lst)
      initial
      (fold-left proc (car lst) (cdr lst))))

; MIT's argument order is (list predicate); the results are any's and
; every's (the predicate's own true value). MIT checks the successor before
; applying the predicate, so a dotted final tail remains an error even when
; the last element would otherwise decide the result.
(define (%mit-quantify items predicate exists?)
  (let ((who (if exists? "any" "every")))   ; the names MIT reports
    (let loop ((rest items))
      (if (if (pair? rest) #f (%null-list? rest who))
          (not exists?)
          (let ((next (cdr rest)))
            (if (if (pair? next) #f (%null-list? next who))
                (predicate (car rest))
                (if exists?
                    (or (predicate (car rest)) (loop next))
                    (and (predicate (car rest)) (loop next)))))))))

(define (there-exists? items predicate)
  (%mit-quantify items predicate #t))

(define (for-all? items predicate)
  (%mit-quantify items predicate #f))

; MIT's list-head and sublist are take and drop, and report their errors
; under those names; a list that runs out fails in car or cdr.
(define (%list-head lst k)
  (let loop ((lst lst) (k k) (acc '()))
    (if (= k 0)
        (reverse! acc)
        (let ((item (car lst)))
          (loop (cdr lst) (- k 1) (cons item acc))))))

; list-head - a fresh list of the first k elements (only those are visited)
(define (list-head lst k)
  (%require-nonnegative-integer "take" k)
  (%list-head lst k))

; sublist - the elements of list from index start up to (not including) end
(define (sublist lst start end)
  (%require-nonnegative-integer "drop" start)
  (%require-nonnegative-integer "take" end)
  (if (> start end)
      (%wrong-type "take" (- end start)))
  (let loop ((lst lst) (i start))
    (if (= i 0)
        (%list-head lst (- end start))
        (loop (cdr lst) (- i 1)))))

; except-last-pair - a fresh copy of a non-empty list without its last pair
(define (except-last-pair lst)
  (if (not (pair? lst))
      (%wrong-type "except-last-pair" lst))
  (%require-finite-list "except-last-pair" lst)
  (let loop ((lst lst) (acc '()))
    (if (pair? (cdr lst))
        (loop (cdr lst) (cons (car lst) acc))
        (reverse! acc))))

; except-last-pair! - the same, by cutting the list before its last pair
(define (except-last-pair! lst)
  (if (not (pair? lst))
      (%wrong-type "except-last-pair!" lst))
  (%require-finite-list "except-last-pair!" lst)
  (if (pair? (cdr lst))
      (let loop ((prev lst))
        (if (pair? (cddr prev))
            (loop (cdr prev))
            (begin
              (set-cdr! prev '())
              lst)))
      '()))

(define (make-initialized-list n init-proc)
  (%require-nonnegative-integer "list-tabulate" n)   ; as MIT names it
  (list-tabulate n init-proc))

; list-of-type? / vector-of-type? - is object a list (vector) whose every
; element satisfies predicate?
(define (list-of-type? object predicate)
  (and (list? object)
       (let loop ((lst object))
         (or (null? lst)
             (and (predicate (car lst))
                  (loop (cdr lst)))))))

(define (vector-of-type? object predicate)
  (and (vector? object)
       (let ((n (vector-length object)))
         (let loop ((i 0))
           (or (= i n)
               (and (predicate (vector-ref object i))
                    (loop (+ i 1))))))))

; Association-list deletion. Like MIT, the whole alist is validated, and the
; non-destructive forms always return a fresh list.
(define (%require-alist who alist)
  (%require-proper-list who alist)
  (if (not (list-of-type? alist pair?))
      (%wrong-type who alist)))

(define (%del-ass who same? key alist)
  (%require-alist who alist)
  (let loop ((alist alist) (acc '()))
    (cond ((null? alist) (reverse! acc))
          ((same? key (caar alist)) (loop (cdr alist) acc))
          (else (loop (cdr alist) (cons (car alist) acc))))))

(define (%del-ass! who same? key alist)
  (%require-alist who alist)
  (let skip ((alist alist))
    (cond ((null? alist) '())
          ((same? key (caar alist)) (skip (cdr alist)))
          (else
           (let loop ((prev alist))
             (let ((next (cdr prev)))
               (cond ((null? next) alist)
                     ((same? key (caar next))
                      (set-cdr! prev (cdr next))
                      (loop prev))
                     (else (loop next)))))))))

(define (del-assq key alist) (%del-ass "del-assq" eq? key alist))
(define (del-assv key alist) (%del-ass "del-assv" eqv? key alist))
(define (del-assoc key alist) (%del-ass "del-assoc" equal? key alist))
(define (del-assq! key alist) (%del-ass! "del-assq!" eq? key alist))
(define (del-assv! key alist) (%del-ass! "del-assv!" eqv? key alist))
(define (del-assoc! key alist) (%del-ass! "del-assoc!" equal? key alist))

;;; --- Vectors ----------------------------------------------------------------

(define (make-initialized-vector n initialization)
  (%require-vector-index "make-initialized-vector" n)
  (let ((vec (make-vector n)))
    (let loop ((i 0))
      (if (= i n)
          vec
          (begin
            (vector-set! vec i (initialization i))
            (loop (+ i 1)))))))

; vector-binary-search - MIT 12.1's (vector key<? unwrap-key key): search a
; vector sorted by key<? on (unwrap-key element) for key, returning the
; element found (not its index) or #f.
(define (vector-binary-search vector key<? unwrap-key key)
  (if (not (vector? vector))
      (error "vector-binary-search: expected vector"))
  (let loop ((start 0) (end (vector-length vector)))
    (and (< start end)
         (let* ((midpoint (quotient (+ start end) 2))
                (item (vector-ref vector midpoint))
                (item-key (unwrap-key item)))
           (cond ((key<? key item-key) (loop start midpoint))
                 ((key<? item-key key) (loop (+ midpoint 1) end))
                 (else item))))))

(define (subvector vector start end)
  (%require-vector-range "subvector" vector start end)
  (vector-copy vector start end))

(define (vector-head vector end)
  (subvector vector 0 end))

(define (vector-tail vector start)
  (if (not (vector? vector))
      (%wrong-type "vector-tail" vector))
  (subvector vector start (vector-length vector)))

; vector-grow - a new vector of length n holding vector's elements first
(define (vector-grow vector n)
  (if (not (vector? vector))
      (%wrong-type "vector-grow" vector))
  (%require-vector-index "vector-grow" n)
  (let ((len (vector-length vector)))
    (if (< n len)
        (%bad-range "vector-grow" n))
    (let ((new (make-vector n #f)))
      (%subvector-move-left! vector 0 len new 0)
      new)))

; As MIT's, these fail in vector-ref on an empty vector or a non-vector.
(define (vector-first vector)
  (vector-ref vector 0))

(define (vector-last vector)
  (if (not (vector? vector))
      (%wrong-type "vector-last" vector))
  (vector-ref vector (- (vector-length vector) 1)))

; vector->list and vector-fill! report a bad range under these names, as MIT.
(define (subvector->list vector start end)
  (if (not (vector? vector)) (%wrong-type "subvector->list" vector))
  (vector->list vector start end))

; MIT: fill string[start, end) with char.
(define (substring-fill! string start end char)
  (string-fill! string char start end))

(define (subvector-fill! vector start end value)
  (if (not (vector? vector)) (%wrong-type "subvector-fill!" vector))
  (vector-fill! vector value start end))

; These copy element by element, from the left and from the right. That is what
; copying all at once does, unless it runs into what it has already copied.
(define (%subvector-move-left! from start end to at)
  (if (and (eq? from to) (< start at end))
      (let loop ((i start) (j at))
        (if (< i end)
            (begin
              (vector-set! to j (vector-ref from i))
              (loop (+ i 1) (+ j 1)))))
      (%vector-copy-range! to at from start end)))

(define (%subvector-move-right! from start end to at)
  (if (and (eq? from to) (< at start (+ at (- end start))))
      (let loop ((i (- end 1)) (j (+ at (- end start 1))))
        (if (>= i start)
            (begin
              (vector-set! to j (vector-ref from i))
              (loop (- i 1) (- j 1)))))
      (%vector-copy-range! to at from start end)))

; MIT's subvector-move-left! and -right! (from start end to at) check every
; argument's type in order, then the ranges of end, start and at, and name
; each by its position. A negative or huge integer index is out of range.
(define (%require-subvector-move who from start end to at)
  (define (index? k) (and (integer? k) (exact? k)))
  (cond ((not (vector? from)) (%wrong-type-at who from 1))
        ((not (index? start)) (%wrong-type-at who start 2))
        ((not (index? end)) (%wrong-type-at who end 3))
        ((not (vector? to)) (%wrong-type-at who to 4))
        ((not (index? at)) (%wrong-type-at who at 5))
        ((or (< end 0) (> end (vector-length from)))
         (%bad-range-at who end 3))
        ((or (< start 0) (> start end)) (%bad-range-at who start 2))
        ((or (< at 0) (> at (- (vector-length to) (- end start))))
         (%bad-range-at who at 5))))

; subvector-move-left! copies in ascending index order, subvector-move-right!
; in descending order; within one vector they differ when the ranges overlap.
(define (subvector-move-left! from start end to at)
  (%require-subvector-move "subvector-move-left!" from start end to at)
  (%subvector-move-left! from start end to at))

(define (subvector-move-right! from start end to at)
  (%require-subvector-move "subvector-move-right!" from start end to at)
  (%subvector-move-right! from start end to at))

;;; --- Streams ----------------------------------------------------------------
;;; A stream is () or a pair whose cdr is a promise of the rest (SICP, MIT).

(define-syntax cons-stream
  (syntax-rules ()
    ((_ a b) (cons a (delay b)))))

; (cons-stream* a b ... rest) is (cons-stream a (cons-stream b ... rest))
(define-syntax cons-stream*
  (syntax-rules ()
    ((_ a) a)
    ((_ a b c ...) (cons-stream a (cons-stream* b c ...)))))

(define the-empty-stream '())

(define (stream-pair? object)
  (and (pair? object) (promise? (cdr object))))

(define (stream-null? object) (null? object))
(define (empty-stream? object) (null? object))

(define (stream-car stream)
  (if (not (stream-pair? stream))
      (error "stream-car: expected stream pair"))
  (car stream))

(define (stream-cdr stream)
  (if (not (stream-pair? stream))
      (error "stream-cdr: expected stream pair"))
  (force (cdr stream)))

(define (stream-first stream) (stream-car stream))
(define (stream-rest stream) (stream-cdr stream))

(define (stream . objects) (list->stream objects))

; list->stream - lazy, like MIT: a dotted tail is reported when reached
(define (list->stream lst)
  (if (pair? lst)
      (cons-stream (car lst) (list->stream (cdr lst)))
      (begin
        (if (not (null? lst))
            (error "list->stream: expected list"))
        '())))

; stream->list - the elements as a list; the optional limit (MIT 9.2) stops
; after that many without forcing the rest.
(define (stream->list stream . limit)
  (if (> (length limit) 1)
      (error "stream->list: too many arguments"))
  (let loop ((stream stream)
             (n (and (pair? limit)
                     (%require-nonnegative-integer "stream->list" (car limit))))
             (acc '()))
    (cond ((and n (= n 0))
           (if (not (or (null? stream) (stream-pair? stream)))
               (error "stream->list: expected stream"))
           (reverse acc))
          ((stream-pair? stream)
           (if (and n (= n 1))
               (reverse (cons (car stream) acc))
               (let ((head (car stream)))
                 (loop (force (cdr stream)) (and n (- n 1))
                       (cons head acc)))))
          ((null? stream) (reverse acc))
          (else (error "stream->list: expected stream")))))

; stream-head - a list of the first index elements. As in MIT, the tail
; after the last one taken is forced too.
(define (stream-head stream index)
  (%require-nonnegative-integer "stream-head" index)
  (let loop ((stream stream) (index index) (acc '()))
    (if (> index 0)
        (begin
          (if (not (stream-pair? stream))
              (%bad-range "stream-head" index))   ; the count left, as MIT
          (loop (force (cdr stream)) (- index 1) (cons (car stream) acc)))
        (reverse acc))))

(define (stream-tail stream index)
  (%require-nonnegative-integer "stream-tail" index)
  (let loop ((stream stream) (index index))
    (if (> index 0)
        (begin
          (if (not (stream-pair? stream))
              (%bad-range "stream-tail" index))   ; the count left, as MIT
          (loop (force (cdr stream)) (- index 1)))
        stream)))

(define (stream-ref stream index)
  (let ((tail (stream-tail stream index)))
    (if (not (stream-pair? tail))
        (error "stream-ref: index out of range"))
    (car tail)))

(define (stream-length stream)
  (let loop ((stream stream) (n 0))
    (cond ((stream-pair? stream) (loop (force (cdr stream)) (+ n 1)))
          ((null? stream) n)
          (else (error "stream-length: expected stream")))))

(define (stream-last-pair stream)
  (if (not (stream-pair? stream))
      (error "stream-last-pair: expected non-empty stream"))
  (let loop ((stream stream))
    (let ((next (force (cdr stream))))
      (cond ((stream-pair? next) (loop next))
            ((null? next) stream)
            (else (error "stream-last-pair: expected stream"))))))

(define (stream-last stream)
  (car (stream-last-pair stream)))

; Are we at the end of any of these streams? Each must be a stream.
(define (%streams-end? who streams)
  (let loop ((streams streams))
    (cond ((null? streams) #f)
          ((stream-pair? (car streams)) (loop (cdr streams)))
          ((null? (car streams)) #t)
          (else (error (string-append who ": expected stream"))))))

(define (%streams-rest streams)
  (map (lambda (stream) (force (cdr stream))) streams))

; stream-map - lazy; with several streams, stops at the shortest
(define (stream-map procedure stream . streams)
  (if (null? streams)
      (let loop ((stream stream))
        (cond ((stream-pair? stream)
               (cons-stream (procedure (car stream))
                            (loop (force (cdr stream)))))
              ((null? stream) '())
              (else (error "stream-map: expected stream"))))
      (let loop ((streams (cons stream streams)))
        (if (%streams-end? "stream-map" streams)
            '()
            (cons-stream (apply procedure (map car streams))
                         (loop (%streams-rest streams)))))))

(define (stream-for-each procedure stream . streams)
  (if (null? streams)
      (let loop ((stream stream))
        (cond ((stream-pair? stream)
               (procedure (car stream))
               (loop (force (cdr stream))))
              ((not (null? stream))
               (error "stream-for-each: expected stream"))))
      (let loop ((streams (cons stream streams)))
        (if (not (%streams-end? "stream-for-each" streams))
            (begin
              (apply procedure (map car streams))
              (loop (%streams-rest streams)))))))

; stream-append - lazy; the last stream becomes the tail as it is
(define (stream-append . streams)
  (if (null? streams)
      '()
      (let outer ((streams streams))
        (if (null? (cdr streams))
            (car streams)
            (let inner ((stream (car streams)))
              (cond ((stream-pair? stream)
                     (cons-stream (car stream) (inner (force (cdr stream)))))
                    ((null? stream) (outer (cdr streams)))
                    (else (error "stream-append: expected stream"))))))))

; stream-append-map - lazily append the streams procedure returns
(define (stream-append-map procedure stream . streams)
  (let outer ((results (apply stream-map procedure stream streams)))
    (if (stream-pair? results)
        (let inner ((stream (car results)))
          (cond ((stream-pair? stream)
                 (cons-stream (car stream) (inner (force (cdr stream)))))
                ((null? stream) (outer (force (cdr results))))
                (else (error "stream-append-map: expected stream"))))
        '())))

; stream-filter - lazy; finds each next match only when it is asked for
(define (stream-filter predicate stream)
  (let loop ((stream stream))
    (cond ((stream-pair? stream)
           (if (predicate (car stream))
               (cons-stream (car stream) (loop (force (cdr stream))))
               (loop (force (cdr stream)))))
          ((null? stream) '())
          (else (error "stream-filter: expected stream")))))

; stream-accumulate - right fold, (procedure elt acc), in constant stack
(define (stream-accumulate procedure initial stream)
  (let loop ((stream stream) (rev '()))
    (cond ((stream-pair? stream)
           (loop (force (cdr stream)) (cons stream rev)))
          ((null? stream)
           (fold (lambda (pair acc) (procedure (car pair) acc)) initial rev))
          (else (error "stream-accumulate: expected stream")))))

; stream-truncate - lazy prefix of the elements before the first satisfying
; predicate
(define (stream-truncate stream predicate)
  (let loop ((stream stream))
    (cond ((stream-pair? stream)
           (if (predicate (car stream))
               '()
               (cons-stream (car stream) (loop (force (cdr stream))))))
          ((null? stream) '())
          (else (error "stream-truncate: expected stream")))))

; stream-write - MIT's {a b c} notation
(define (stream-write stream . port)
  (if (> (length port) 1)
      (error "stream-write: expected at most one output port"))
  (let ((port (if (pair? port) (car port) (current-output-port))))
    (if (not (output-port? port))
        (error "stream-write: expected output port"))
    (cond ((stream-pair? stream)
           (write-char #\{ port)
           (write (car stream) port)
           (stream-for-each (lambda (object)
                              (write-char #\space port)
                              (write object port))
                            (force (cdr stream)))
           (write-char #\} port))
          ((null? stream) (write-string "{}" port))
          (else (error "stream-write: expected stream")))))

; The primes, as a stream extended on demand by trial division.
(define prime-numbers-stream
  (letrec ((primes (cons-stream 2 (primes-from 3)))
           (primes-from
            (lambda (n)
              (if (prime? n)
                  (cons-stream n (primes-from (+ n 2)))
                  (primes-from (+ n 2)))))
           (prime?
            (lambda (n)
              (let loop ((ps primes))
                (let ((p (car ps)))
                  (cond ((> (* p p) n) #t)
                        ((= (remainder n p) 0) #f)
                        (else (loop (force (cdr ps))))))))))
    primes))

;;; --- Special forms ----------------------------------------------------------

; fluid-let - dynamically rebind existing variables for the extent of the
; body, swapping values on every entry and exit (continuations included).
; Each variable's other value lives in a temporary of its own, and the swap
; calls no procedure, so the target may be car, cdr, list or any other global
; the expansion would otherwise use; dynamic-wind is reached through a
; private alias for the same reason. %fluid-let-swaps nests one scope per
; variable, chaining each swap onto the previous ones (one tmp per scope, so
; the temporaries never need distinct names).
(define-syntax fluid-let
  (syntax-rules ()
    ((_ () body ...) (let () body ...))
    ((_ bindings body ...)
     (let ((swap! (lambda () #t)))
       (%fluid-let-swaps bindings swap! body ...)))))

(define-syntax %fluid-let-swaps
  (syntax-rules ()
    ((_ () swap! body ...)
     (%dynamic-wind swap! (lambda () body ...) swap!))
    ((_ ((var value) more ...) prev body ...)
     (let ((tmp value))
       (let ((swap! (lambda ()
                      (prev)
                      (let ((old var))
                        (set! var tmp)
                        (set! tmp old)))))
         (%fluid-let-swaps (more ...) swap! body ...))))))

; declare - MIT's compiler declarations ((declare (usual-integrations)),
; (declare (integrate x)), ...) are accepted and ignored. The empty begin is
; legal both at top level and among a body's leading definitions.
(define-syntax declare
  (syntax-rules ()
    ((_ . declarations) (begin))))

; define-integrable - MIT's inlining hint; here an ordinary define
(define-syntax define-integrable
  (syntax-rules ()
    ((_ form body ...) (define form body ...))))

; assert - MIT signals ";Assertion failed: <expression> <extra> ..."
(define-syntax assert
  (syntax-rules ()
    ((_ condition extra ...)
     (if (not condition)
         (error "Assertion failed:" 'condition extra ...)))))

;;; --- Miscellaneous ----------------------------------------------------------

(define (write-line object . port)
  (let ((port (if (pair? port) (car port) (current-output-port))))
    (write object port)
    (newline port)))

(define (symbol-append . objects)
  (string->symbol (apply string objects)))

(define (char-ascii? char)
  (< (char->integer char) 128))

(define (cube z) (* z z z))

(define with-values call-with-values)

(define (constant-procedure k)
  (lambda arguments k))

; MIT's older hash-table names, still in 12.1
(define (hash-table/get table key default)
  (hash-table-ref/default table key default))
(define (hash-table/put! table key value) (hash-table-set! table key value))
(define (hash-table/remove! table key) (hash-table-delete! table key))
(define (hash-table/count table) (hash-table-size table))
(define (hash-table/key-list table) (hash-table-keys table))
(define (hash-table/datum-list table) (hash-table-values table))
(define (hash-table/clear! table) (hash-table-clear! table))

; guarantee - return object if it satisfies predicate, else signal MIT's
; wrong-type error
(define (guarantee predicate object . caller)
  (if (predicate object)
      object
      (error (%object-complaint object (if (pair? caller) (car caller) #f)
                                "the correct type"))))

;;; --- Timing -----------------------------------------------------------------
;;; runtime (CPU seconds as a flonum) is a primitive. MIT's internal time
;;; ticks are milliseconds.

(define %real-time-origin (current-jiffy))

; real-time - wall-clock milliseconds since the epoch, as a flonum (MIT 9.2)
(define (real-time)
  (/ (* 1000. (current-jiffy)) (jiffies-per-second)))

; real-time-clock - wall-clock ticks since startup, as an exact integer
(define (real-time-clock)
  (quotient (* 1000 (- (current-jiffy) %real-time-origin))
            (jiffies-per-second)))

; process-time-clock - CPU ticks, as an exact integer
(define (process-time-clock)
  (exact (round (* 1000 (runtime)))))

(define (internal-time/ticks->seconds ticks)
  (/ ticks 1000.))

(define (internal-time/seconds->ticks seconds)
  (exact (round (* seconds 1000))))

; with-timings - call thunk, then receiver with the run time, GC time and real
; time it took in ticks; return thunk's values. Vesper does not time its
; collector, so the GC time is always 0.
(define (with-timings thunk receiver)
  (let ((process-start (process-time-clock))
        (real-start (real-time-clock)))
    (call-with-values thunk
      (lambda results
        (let ((process-end (process-time-clock))
              (real-end (real-time-clock)))
          (receiver (- process-end process-start)
                    0
                    (- real-end real-start))
          (apply values results))))))

;;; --- Tracing ----------------------------------------------------------------
;;; (trace name) rebinds the variable name to a wrapper that reports each call
;;; and return to (trace-output-port) in MIT's format:
;;;
;;;   [Entering #[compound-procedure 12 fact]
;;;       Args: 3]
;;;   [6
;;;         <== #[compound-procedure 12 fact]
;;;       Args: 3]
;;;
;;; MIT advises the procedure object itself; here the binding is wrapped, so
;;; the trace forms are macros that take a variable name.

(define trace-output-port (make-parameter (current-output-port)))

; The wrapper calls only these private aliases, so tracing the public ones
; cannot recurse into the tracer.
(define %trace-apply apply)
(define %trace-call-with-values call-with-values)
(define %trace-values values)

; True while the tracer itself is running: calls it makes, even to a traced
; procedure such as car, are not traced. It is cleared before control
; returns to user code.
(define %trace-busy? #f)

; Each traced binding: #(name original wrapper getter setter entry? exit?)
(define %traced '())

; MIT prints procedures with their object-hash number; numbers are assigned
; on first trace and kept for the procedure.
(define %trace-numbers '())

(define (%trace-number procedure)
  (let ((known (assq procedure %trace-numbers)))
    (if known
        (cdr known)
        (let ((n (+ 1 (length %trace-numbers))))
          (set! %trace-numbers (cons (cons procedure n) %trace-numbers))
          n))))

(define (%trace-write-truncated text limit port)
  (if (> (string-length text) limit)
      (begin
        (write-string (substring text 0 limit) port)
        (write-string "..." port))
      (write-string text port)))

; One value is written as itself; zero or several (MIT's #[multi-values 12])
; as #[multi-values v ...].
(define (%trace-results-text results)
  (if (and (pair? results) (null? (cdr results)))
      (write-to-string (car results))
      (call-with-output-string
       (lambda (port)
         (write-string "#[multi-values" port)
         (for-each (lambda (value)
                     (write-char #\space port)
                     (write value port))
                   results)
         (write-string "]" port)))))

; As in MIT's frame-based output, a rest parameter's list is one argument.
(define (%trace-shown-arguments procedure arguments)
  (let ((arity (and (compound-procedure? procedure)
                    (procedure-arity procedure))))
    ; (min . #f): a rest parameter follows the min required arguments.
    (if (and arity (not (cdr arity)) (>= (length arguments) (car arity)))
        (let loop ((n (car arity)) (args arguments) (acc '()))
          (if (= n 0)
              (reverse! (cons args acc))
              (loop (- n 1) (cdr args) (cons (car args) acc))))
        arguments)))

; Lines are truncated to MIT's widths for an 80-column port.
(define (%trace-display record arguments results)
  (let ((port (trace-output-port))
        (procedure (vector-ref record 1))
        (width 79))
    (if results
        (begin
          (write-string "[" port)
          (%trace-write-truncated (%trace-results-text results) (- width 2)
                                  port)
          (newline port)
          (write-string "      <== " port))
        (write-string "[Entering " port))
    (write-string (string-append (if (compound-procedure? procedure)
                                     "#[compound-procedure "
                                     "#[compiled-procedure ")
                                 (number->string (%trace-number procedure))
                                 " "
                                 (symbol->string (vector-ref record 0))
                                 "]")
                  port)
    (let loop ((args (%trace-shown-arguments procedure arguments))
               (prefix "    Args: "))
      (if (pair? args)
          (begin
            (newline port)
            (write-string prefix port)
            (%trace-write-truncated (write-to-string (car args)) (- width 11)
                                    port)
            (loop (cdr args) "          "))))
    (write-string "]" port)
    (newline port)))

; The wrapper sets %trace-busy? before touching anything a user could trace.
; A call without exit tracing stays a tail call.
(define (%make-trace-wrapper record)
  (let ((original (vector-ref record 1)))
    (lambda arguments
      (if %trace-busy?
          (%trace-apply original arguments)
          (begin
            (set! %trace-busy? #t)
            (if (vector-ref record 5)
                (%trace-display record arguments #f))
            (if (vector-ref record 6)
                (begin
                  (set! %trace-busy? #f)
                  (%trace-call-with-values
                   (lambda () (%trace-apply original arguments))
                   (lambda results
                     (set! %trace-busy? #t)
                     (%trace-display record arguments results)
                     (set! %trace-busy? #f)
                     (%trace-apply %trace-values results))))
                (begin
                  (set! %trace-busy? #f)
                  (%trace-apply original arguments))))))))

; The record of the trace wrapping this binding's current value, if any.
; Records whose binding has since been given another value are dropped.
(define (%trace-record value)
  (set! %traced
        (filter (lambda (record)
                  (eq? ((vector-ref record 3)) (vector-ref record 2)))
                %traced))
  (let loop ((records %traced))
    (cond ((null? records) #f)
          ((eq? (vector-ref (car records) 2) value) (car records))
          (else (loop (cdr records))))))

(define (%trace! who name value getter setter entry? exit?)
  (set! %trace-busy? #t)
  (let ((record (%trace-record value)))
    (cond (record
           (if entry? (vector-set! record 5 #t))
           (if exit? (vector-set! record 6 #t)))
          ((procedure? value)
           (let ((record (vector name value #f getter setter entry? exit?)))
             (vector-set! record 2 (%make-trace-wrapper record))
             (set! %traced (cons record %traced))
             (setter (vector-ref record 2))))
          (else
           (set! %trace-busy? #f)
           (error (string-append who ": expected procedure") value))))
  (set! %trace-busy? #f)
  (if #f #f))

(define (%untrace-record! record entry? exit?)
  (if entry? (vector-set! record 5 #f))
  (if exit? (vector-set! record 6 #f))
  (if (not (or (vector-ref record 5) (vector-ref record 6)))
      (begin
        ((vector-ref record 4) (vector-ref record 1))
        (set! %traced
              (filter (lambda (other) (not (eq? other record))) %traced)))))

(define (%untrace! who name value entry? exit?)
  (set! %trace-busy? #t)
  (let ((record (%trace-record value)))
    (if (not record)
        (begin
          (set! %trace-busy? #f)
          (error (string-append who ": not traced:") name)))
    (%untrace-record! record entry? exit?))
  (set! %trace-busy? #f)
  (if #f #f))

(define (%untrace-all! entry? exit?)
  (set! %trace-busy? #t)
  (%trace-record #f)
  (for-each (lambda (record) (%untrace-record! record entry? exit?))
            %traced)
  (set! %trace-busy? #f)
  (if #f #f))

;; The trace forms take the variable whose procedure is traced.
(define-syntax trace-entry
  (syntax-rules ()
    ((_ name) (%trace! "trace-entry" 'name name (lambda () name)
                       (lambda (value) (set! name value)) #t #f))))

(define-syntax trace-exit
  (syntax-rules ()
    ((_ name) (%trace! "trace-exit" 'name name (lambda () name)
                       (lambda (value) (set! name value)) #f #t))))

(define-syntax trace-both
  (syntax-rules ()
    ((_ name) (%trace! "trace-both" 'name name (lambda () name)
                       (lambda (value) (set! name value)) #t #t))))

(define-syntax trace
  (syntax-rules ()
    ((_ name) (%trace! "trace" 'name name (lambda () name)
                       (lambda (value) (set! name value)) #t #t))))

;; Without a name, the untrace forms apply to every traced procedure.
(define-syntax untrace-entry
  (syntax-rules ()
    ((_) (%untrace-all! #t #f))
    ((_ name) (%untrace! "untrace-entry" 'name name #t #f))))

(define-syntax untrace-exit
  (syntax-rules ()
    ((_) (%untrace-all! #f #t))
    ((_ name) (%untrace! "untrace-exit" 'name name #f #t))))

(define-syntax untrace
  (syntax-rules ()
    ((_) (%untrace-all! #t #t))
    ((_ name) (%untrace! "untrace" 'name name #t #t))))

;;; --- Pretty printer ---------------------------------------------------------
;;; pp follows MIT's layout: an expression that fits on the line is printed
;;; flat; otherwise a combination keeps its first argument on the operator's
;;; line and aligns the rest under it, falling back to one element per line.
;;; As code, if/cond/and/or always break, define/lambda/let-style forms put
;;; their bodies on new lines indented two columns, and quoted data and vector
;;; contents are laid out as tables. Compound procedures print as objects:
;;; Vesper does not retain their source.

(define %pp-x-size 79)

; Nodes: an atom is its written text (a string), or (symbol . text) for a
; symbol; a list is #(list size subnodes head-symbol); a prefix node, for
; quote forms and vectors, is #(prefix size prefix-text subnode).
(define (%pp-size node)
  (cond ((string? node) (string-length node))
        ((pair? node) (string-length (cdr node)))
        (else (vector-ref node 1))))

(define (%pp-quote-prefix object)
  (and (pair? (cdr object))
       (null? (cddr object))
       (case (car object)
         ((quote) "'")
         ((quasiquote) "`")
         ((unquote) ",")
         ((unquote-splicing) ",@")
         (else #f))))

; Build the node tree, escaping through cycle with #f on circular structure.
(define (%pp-walk object abbreviate? cycle)
  (let ((active (make-strong-eqv-hash-table)))
    (define (enter! container)
      (if (hash-table-ref/default active container #f)
          (cycle #f))
      (hash-table-set! active container #t))
    (define (walk object)
      (cond ((pair? object)
             (let ((prefix (and abbreviate? (%pp-quote-prefix object))))
               (if prefix
                   (begin
                     (enter! object)
                     (let ((sub (walk (cadr object))))
                       (hash-table-delete! active object)
                       (vector 'prefix (+ (string-length prefix) (%pp-size sub))
                               prefix sub)))
                   (walk-list object
                              (and (symbol? (car object)) (car object))))))
            ((and (vector? object) (> (vector-length object) 0))
             (enter! object)
             (let ((sub (walk-list (vector->list object) #f)))
               (hash-table-delete! active object)
               (vector 'prefix (+ 1 (%pp-size sub)) "#" sub)))
            ((symbol? object) (cons object (write-to-string object)))
            (else (write-to-string object))))
    (define (walk-list lst head)
      (let loop ((rest lst) (spine '()) (nodes '()))
        (cond ((pair? rest)
               (enter! rest)
               (let ((node (walk (car rest))))
                 (loop (cdr rest) (cons rest spine) (cons node nodes))))
              (else
               (let ((nodes (if (null? rest)
                                nodes
                                (cons (walk rest) (cons "." nodes)))))
                 (for-each (lambda (pair) (hash-table-delete! active pair))
                           spine)
                 (vector 'list
                         (fold (lambda (node size) (+ size (%pp-size node) 1))
                               1 nodes)
                         (reverse! nodes)
                         head))))))
    (walk object)))

(define (%pp-special-kind head)
  (case head
    ((cond if and or) 'forced)
    ((let) 'let)
    ((define lambda named-lambda let* letrec letrec* let-values let*-values
      fluid-let parameterize)
     'procedure)
    ((case) 'case)
    (else
     (and (symbol? head)
          (string-prefix? "define-" (symbol->string head))
          'procedure))))

(define (%pp-print node column depth code? port)
  (define (size node) (%pp-size node))
  (define (emit text) (write-string text port))
  (define (tab-to column)
    (newline port)
    (emit (make-string column #\space)))
  (define (fits-within? node column depth)
    (> (- %pp-x-size depth) (+ column (size node))))
  (define (fits-as-column? column nodes depth)
    (let loop ((nodes nodes))
      (if (null? (cdr nodes))
          (fits-within? (car nodes) column depth)
          (and (> %pp-x-size (+ column (size (car nodes))))
               (loop (cdr nodes))))))
  (define (print-flat node)
    (cond ((string? node) (emit node))
          ((pair? node) (emit (cdr node)))
          ((eq? (vector-ref node 0) 'prefix)
           (emit (vector-ref node 2))
           (print-flat (vector-ref node 3)))
          (else
           (emit "(")
           (print-flat (car (vector-ref node 2)))
           (for-each (lambda (node) (emit " ") (print-flat node))
                     (cdr (vector-ref node 2)))
           (emit ")"))))
  (define (print-flat-column nodes column)
    (print-flat (car nodes))
    (for-each (lambda (node) (tab-to column) (print-flat node)) (cdr nodes)))
  (define (print-column nodes column depth code?)
    (let loop ((nodes nodes))
      (if (null? (cdr nodes))
          (print-node (car nodes) column depth code?)
          (begin
            (print-node (car nodes) column 0 code?)
            (tab-to column)
            (loop (cdr nodes))))))
  (define (print-node node column depth code?)
    (cond ((or (string? node) (pair? node)) (print-flat node))
          ((eq? (vector-ref node 0) 'prefix)
           (let ((prefix (vector-ref node 2)))
             (emit prefix)
             ; What follows a quote or a vector's # is data.
             (print-node (vector-ref node 3) (+ column (string-length prefix))
                         depth #f)))
          (else
           (let* ((nodes (vector-ref node 2))
                  (kind (and code? (pair? (cdr nodes))
                             (%pp-special-kind (vector-ref node 3)))))
             (cond (kind (print-special kind nodes column depth))
                   ((fits-within? node column depth) (print-flat node))
                   (code? (print-combination nodes column depth))
                   (else (print-table nodes column depth)))))))
  (define (print-combination nodes column depth)
    (emit "(")
    (let ((column (+ column 1)) (depth (+ depth 1)))
      (cond ((null? (cdr nodes)) (print-node (car nodes) column depth #t))
            ((two-on-first-line? nodes column depth)
             (print-flat (car nodes))
             (emit " ")
             (print-flat-column (cdr nodes) (+ column 1 (size (car nodes)))))
            (else (print-column nodes column depth #t))))
    (emit ")"))
  (define (two-on-first-line? nodes column depth)
    (let ((column (+ column 1 (size (car nodes)))))
      (and (>= %pp-x-size column)
           (fits-as-column? column (cdr nodes) depth))))
  ; A special form: the keyword, then its own layout of the rest. Optimistic
  ; is the column after the keyword, pessimistic the body indentation.
  (define (print-special kind nodes column depth)
    (emit "(")
    (print-flat (car nodes))
    (emit " ")
    (let ((nodes (cdr nodes))
          (optimistic (+ column 2 (size (car nodes))))
          (pessimistic (+ column 2))
          (depth (+ depth 1)))
      (define (print-body nodes)
        (if (pair? nodes)
            (begin
              (tab-to pessimistic)
              (print-column nodes pessimistic depth #t))))
      (case kind
        ((forced) (print-column nodes optimistic depth #t))
        ((procedure)
         (print-node (car nodes) optimistic (if (pair? (cdr nodes)) 0 depth) #t)
         (print-body (cdr nodes)))
        ((let)
         (cond ((null? (cdr nodes))
                (print-node (car nodes) optimistic depth #t))
               ((pair? (car nodes))     ; named let
                (emit (cdr (car nodes)))
                (let ((bindings (cadr nodes))
                      (after-name (+ optimistic 1 (size (car nodes)))))
                  (cond ((fits-within? bindings after-name 0)
                         (emit " ")
                         (print-flat bindings))
                        ((and (vector? bindings)
                              (eq? (vector-ref bindings 0) 'list)
                              (fits-as-column? (+ after-name 2)
                                               (vector-ref bindings 2) 0))
                         (emit " (")
                         (print-flat-column (vector-ref bindings 2)
                                            (+ after-name 1))
                         (emit ")"))
                        (else
                         (tab-to optimistic)
                         (print-node bindings optimistic 0 #t))))
                (print-body (cddr nodes)))
               ((fits-within? (car nodes) optimistic 0)
                (print-flat (car nodes))
                (print-body (cdr nodes)))
               (else
                (print-node (car nodes) optimistic 0 #t)
                (print-body (cdr nodes)))))
        ((case)
         (cond ((null? (cdr nodes))
                (print-node (car nodes) optimistic depth #t))
               ((fits-within? (car nodes) optimistic 0)
                (print-flat (car nodes))
                (print-body (cdr nodes)))
               (else
                (tab-to (+ pessimistic 2))
                (print-node (car nodes) optimistic 0 #t)
                (print-body (cdr nodes)))))))
    (emit ")"))
  ; Data that does not fit: as many columns as fit, MIT's table layout.
  (define (print-table nodes column depth)
    (emit "(")
    (maybe-print-table nodes (+ column 1) (+ depth 1))
    (emit ")"))
  (define (maybe-print-table nodes column depth)
    (let* ((available (- %pp-x-size column))
           (n-nodes (length nodes))
           (max-cols (quotient (+ n-nodes 1) 2))
           (nodev (list->vector nodes))
           (last-size (size (vector-ref nodev (- n-nodes 1)))))
      (define (default) (print-column nodes column depth #f))
      (define (fit? n widths)
        (and (>= available (+ (- n 1) (apply + widths)))
             (let ((last-n-1 (remainder (- n-nodes 1) n)))
               (>= available
                   (+ last-n-1 (apply + (list-head widths last-n-1))
                      last-size depth)))))
      (define (find-widths n)
        (let recur ((start 0))
          (if (= start n)
              '()
              (cons (let loop ((posn start) (width 0))
                      (if (< posn n-nodes)
                          (loop (+ posn n)
                                (max width (size (vector-ref nodev posn))))
                          width))
                    (recur (+ start 1))))))
      (define (try n)
        (if (< n 2)
            (default)
            (let ((widths (find-widths n)))
              (if (fit? n widths)
                  (print-table-rows
                   nodes column
                   ; Prefer one column fewer when it needs no more rows.
                   (let ((next-n (- n 1)))
                     (if (or (= n 2)
                             (not (= (quotient (+ n-nodes next-n) n)
                                     (quotient (+ n-nodes (- next-n 1))
                                               next-n)))
                             (not (fit? next-n (find-widths next-n))))
                         widths
                         (find-widths next-n))))
                  (try (- n 1))))))
      (if (< n-nodes 4)
          (default)
          (let loop ((n 1) (rest (cdr nodes))
                     (space (- available (size (car nodes)))))
            (cond ((> n max-cols) (try max-cols))
                  ((>= space 0)
                   (loop (+ n 1) (cdr rest) (- space (+ 1 (size (car rest))))))
                  (else (try (max 2 (- n 1)))))))))
  (define (print-table-rows nodes column all-widths)
    (let loop ((row nodes) (widths all-widths) (spaces 0))
      (cond ((null? row))
            ((null? widths)
             (tab-to column)
             (loop row all-widths 0))
            (else
             (emit (make-string spaces #\space))
             (print-flat (car row))
             (loop (cdr row) (cdr widths)
                   (+ 1 (- (car widths) (size (car row)))))))))
  (print-node node column depth code?))

(define (%pp-object object port as-code? indentation)
  (let ((node (call-with-current-continuation
               (lambda (cycle) (%pp-walk object as-code? cycle)))))
    (if (> indentation 0)
        (write-string (make-string indentation #\space) port))
    (if node
        (%pp-print node indentation 0 as-code? port)
        (write object port))
    (newline port)))

; pp - (pp object [port [as-code? [indentation]]]). A user-defined record is
; followed by its fields, one (name value) per line, as in MIT.
(define (pp object . options)
  (let ((port (if (pair? options) (car options) (current-output-port)))
        (as-code? (if (and (pair? options) (pair? (cdr options)))
                      (cadr options)
                      #t))
        (indentation (if (and (pair? options) (pair? (cdr options))
                              (pair? (cddr options)))
                         (caddr options)
                         0)))
    (if (not (output-port? port))
        (error "pp: expected output port"))
    (%require-nonnegative-integer "pp" indentation)
    (%pp-object object port as-code? indentation)
    (if (and (record? object)
             (not (%record-type-sealed? (record-type-descriptor object))))
        (let ((type (record-type-descriptor object)))
          (for-each (lambda (field)
                      (%pp-object
                       (list field ((record-accessor type field) object))
                       port as-code? 0))
                    (record-type-field-names type))))))

; MIT #!optional lambda lists are lowered at procedure creation (see reader.c);
; unsupplied optionals are bound to the #!default object.
(define-syntax default-object?
  (syntax-rules ()
    ((_ x) (eq? x '#!default))))

(define (%optional-extra-args rest)
  (if (pair? rest)
      (error "Too many arguments supplied to procedure:" rest)
      #f))

(define (bit-count n)
  (let loop ((n (if (negative? n) (bitwise-not n) n)) (count 0))
    (if (zero? n)
        count
        (loop (arithmetic-shift n -1) (+ count (bitwise-and n 1))))))
(define (generate-uninterned-symbol . args) (gensym))

; MIT cells and weak pairs. Weak pairs hold their car strongly here: the
; collector has no weak-pair type, so weak-pair/car? is simply "car is not #f".
(define-record-type cell (make-cell contents) cell? (contents cell-contents set-cell-contents!))
(define-record-type weak-pair (weak-cons car cdr) weak-pair?
  (car weak-car weak-set-car!) (cdr weak-cdr weak-set-cdr!))
(define (weak-pair/car? p) (if (weak-car p) #t #f))

(define (char-code char) (char->integer char))
(define (eq-hash object #!optional modulus)
  (let ((h (hash object))) (if (default-object? modulus) h (modulo h modulus))))
(define eqv-hash eq-hash)
(define (equal-hash object #!optional modulus)
  (let ((h (if (string? object) (string-hash object) (hash object))))
    (if (default-object? modulus) h (modulo h modulus))))
(define (make-settable-parameter value #!optional converter)
  (%make-parameter value (if (default-object? converter) (lambda (x) x) converter) #t))
(define (make-unsettable-parameter value #!optional converter)
  (%make-parameter value (if (default-object? converter) (lambda (x) x) converter) #f))

; More MIT/SRFI conveniences.
(define (string-concatenate strings) (apply string-append strings))
(define (char->string char) (make-string 1 char))
(define (exact-positive-integer? object)
  (and (exact-integer? object) (positive? object)))
(define (identity-procedure object) object)
(define (boolean/or . args)
  (let loop ((args args)) (cond ((null? args) #f) ((car args) #t) (else (loop (cdr args))))))
(define (boolean/and . args)
  (let loop ((args args)) (cond ((null? args) #t) ((car args) (loop (cdr args))) (else #f))))
(define (cons-last list object) (append list (cons object '())))
(define (find-map procedure list)
  (let loop ((list list))
    (and (pair? list) (or (procedure (car list)) (loop (cdr list))))))

(define (string-fold kons knil string . range)
  (let ((end (if (and (pair? range) (pair? (cdr range))) (cadr range) (string-length string))))
    (let loop ((i (if (pair? range) (car range) 0)) (acc knil))
      (if (< i end) (loop (+ i 1) (kons (string-ref string i) acc)) acc))))
(define (string-fold-right kons knil string . range)
  (let ((start (if (pair? range) (car range) 0)))
    (let loop ((i (- (if (and (pair? range) (pair? (cdr range))) (cadr range) (string-length string)) 1))
               (acc knil))
      (if (>= i start) (loop (- i 1) (kons (string-ref string i) acc)) acc))))

(define (vector-second v) (vector-ref v 1))
(define (vector-third v) (vector-ref v 2))
(define (vector-fourth v) (vector-ref v 3))
(define (vector-fifth v) (vector-ref v 4))
(define (vector-sixth v) (vector-ref v 5))
(define (vector-seventh v) (vector-ref v 6))
(define (vector-eighth v) (vector-ref v 7))

(define (bytevector-fill! bytevector fill . range)
  (if (not (and (exact-integer? fill) (<= 0 fill 255)))
      (error (string-append "The object " (write-to-string fill)
                            ", passed as the second argument to bytevector-fill!, is not "
                            (if (exact-integer? fill)
                                "in the correct range."
                                "the correct type."))))
  (let ((end (if (and (pair? range) (pair? (cdr range))) (cadr range) (bytevector-length bytevector))))
    (do ((i (if (pair? range) (car range) 0) (+ i 1))) ((>= i end))
      (bytevector-u8-set! bytevector i fill))))
(define (bytevector->list bytevector . range)
  (let ((end (if (and (pair? range) (pair? (cdr range))) (cadr range) (bytevector-length bytevector))))
    (let loop ((i (- end 1)) (acc '()))
      (if (< i (if (pair? range) (car range) 0)) acc
          (loop (- i 1) (cons (bytevector-u8-ref bytevector i) acc))))))
(define (list->bytevector list) (apply bytevector list))
(define (bytevector=? a b)
  (and (= (bytevector-length a) (bytevector-length b))
       (equal? a b)))

(define (bitwise-merge mask a b)
  (bitwise-ior (bitwise-and mask a) (bitwise-and (bitwise-not mask) b)))
(define bitwise-if bitwise-merge)

(define (hash-table-intern! table key get-default)
  (if (hash-table-contains? table key)
      (hash-table-ref table key)
      (let ((value (get-default)))
        (hash-table-set! table key value)
        value)))
(define hash-table/intern! hash-table-intern!)
(define (hash-table-prune! predicate table)
  (for-each (lambda (key)
              (if (predicate key (hash-table-ref table key))
                  (hash-table-delete! table key)))
            (hash-table-keys table)))
(define (hash-table-clean! table) (if #f #f))
(define (hash-table-map->list procedure table)
  (reverse
   (%hash-table-fold table
                     (lambda (key value acc) (cons (procedure key value) acc))
                     '())))
(define (hash-table-find procedure table failure)
  (let ((entries (%hash-table-snapshot table)))
    (let loop ((i (- (vector-length entries) 2)))
      (if (< i 0)
          (failure)
          (or (procedure (vector-ref entries i) (vector-ref entries (+ i 1)))
              (loop (- i 2)))))))

; MIT restarts: a dynamically bound list of named recovery points.
(define-record-type restart
  (%make-restart name reporter effector interactor)
  restart?
  (name restart/name)
  (reporter %restart-reporter)
  (effector restart/effector)
  (interactor restart/interactor))

(define %bound-restarts (make-parameter '()))

(define (bound-restarts) (%bound-restarts))

(define (with-restart name reporter effector interactor thunk)
  (parameterize ((%bound-restarts
                  (cons (%make-restart name reporter effector interactor)
                        (%bound-restarts))))
    (thunk)))

(define (with-simple-restart name reporter thunk)
  (call-with-current-continuation
   (lambda (k)
     (with-restart name reporter (lambda () (k (if #f #f))) values thunk))))

(define (find-restart name #!optional restarts)
  (let loop ((restarts (if (default-object? restarts) (%bound-restarts) restarts)))
    (cond ((null? restarts) #f)
          ((eq? (restart/name (car restarts)) name) (car restarts))
          (else (loop (cdr restarts))))))

(define (invoke-restart restart . arguments)
  (apply (restart/effector restart) arguments))

(define (invoke-restart-interactively restart)
  (let ((interactor (restart/interactor restart)))
    (if interactor
        (call-with-values interactor (restart/effector restart))
        ((restart/effector restart)))))

(define (%invoke-named-restart name arguments restarts)
  (let ((restart (find-restart name (if (default-object? restarts) (%bound-restarts) restarts))))
    (if restart (apply invoke-restart restart arguments))))

(define (continue #!optional restarts) (%invoke-named-restart 'continue '() restarts))
(define (retry #!optional restarts) (%invoke-named-restart 'retry '() restarts))
(define (use-value value #!optional restarts) (%invoke-named-restart 'use-value (list value) restarts))
(define (store-value value #!optional restarts) (%invoke-named-restart 'store-value (list value) restarts))

(define (condition/restarts condition) (%bound-restarts))

(define (access-condition condition field)
  (if (not (condition? condition))
      (error "The object, passed as the first argument to access-condition, is not a condition:" condition))
  (case field
    ((message) (error-object-message condition))
    ((irritants) (error-object-irritants condition))
    (else (error "access-condition: no such field:" field))))

;; MIT names the caller only when it is a symbol or a procedure.
(define (%argument-error-caller caller)
  (if (or (symbol? caller) (procedure? caller))
      (string-append ", passed as an argument to " (write-to-string caller)
                     ",")
      ""))

(define (error:bad-range-argument object caller)
  (error (string-append "The object " (write-to-string object)
                        (%argument-error-caller caller)
                        " is not in the correct range.")))

;; (error:wrong-type-argument object expected caller), as in MIT 12. A string
;; expected names the type the object should have had.
(define (error:wrong-type-argument object expected caller)
  (error (string-append "The object " (write-to-string object)
                        (%argument-error-caller caller)
                        " is not "
                        (if (string? expected)
                            (string-append
                             (if (and (> (string-length expected) 0)
                                      (memv (char-downcase
                                             (string-ref expected 0))
                                            '(#\a #\e #\i #\o #\u)))
                                 "an "
                                 "a ")
                             expected)
                            "the correct type")
                        ".")))

;; MIT's other error signallers, in the same words. caller, when given, names
;; the procedure to blame (see %argument-error-caller).
(define (error:datum-out-of-range object #!optional caller)
  (error:bad-range-argument object (if (default-object? caller) #f caller)))

(define (error:wrong-type-datum object expected)
  (error:wrong-type-argument object expected #f))

(define (error:not-a predicate object #!optional caller)
  (error:wrong-type-argument object #f
                             (if (default-object? caller) #f caller)))

(define (error:divide-by-zero operator #!optional operands)
  (error (string-append "Division by zero signalled by "
                        (if (symbol? operator)
                            (symbol->string operator)
                            (write-to-string operator))
                        ".")))

; MIT's ignore-errors: thunk's value, or the condition object of an error it
; signals. Vesper has no condition to wrap any other raised object in, so
; that is raised on.
(define (ignore-errors thunk)
  (call-with-current-continuation
    (lambda (k)
      (with-exception-handler
        (lambda (e)
          (if (error-object? e) (k e) (raise-continuable e)))
        thunk))))

;; MIT list operations specialized to eq? and eqv?.
(define (delq item lst)
  (%require-proper-list "delq" lst)
  (remove (lambda (x) (eq? item x)) lst))
(define (delv item lst)
  (%require-proper-list "delv" lst)
  (remove (lambda (x) (eqv? item x)) lst))
(define (delq! item lst)
  (%require-proper-list "delq!" lst)
  (remove! (lambda (x) (eq? item x)) lst))
(define (delv! item lst)
  (%require-proper-list "delv!" lst)
  (remove! (lambda (x) (eqv? item x)) lst))

; MIT's procedure makers: deletor is list-deletor or list-deletor!, which
; turns a predicate into a procedure that deletes what it accepts.
(define (delete-member-procedure deletor predicate)
  (lambda (item lst)
    ((deletor (lambda (x) (predicate item x))) lst)))

(define (delete-association-procedure deletor predicate selector)
  (lambda (key alist)
    ((deletor (lambda (entry) (predicate (selector entry) key))) alist)))

(define (association-procedure predicate selector #!optional caller)
  (lambda (key items)
    (let loop ((rest items))
      (cond ((pair? rest)
             (if (predicate (selector (car rest)) key)
                 (car rest)
                 (loop (cdr rest))))
            ((null? rest) #f)
            (else (error (%object-complaint items #f "the correct type")))))))

(define (add-member-procedure predicate #!optional caller)
  (lambda (item lst)
    (let loop ((rest lst))
      (cond ((pair? rest)
             (if (predicate item (car rest)) lst (loop (cdr rest))))
            ((null? rest) (cons item lst))
            ; MIT names the improper tail, and no procedure.
            (else (error (%object-complaint rest #f "the correct type")))))))

(define (reverse* lst tail)
  (append-reverse lst tail))

; cons-last! - add item to the end of lst, destructively; the result is lst
; (or a new list, for an empty one).
(define (cons-last! item lst)
  (cond ((pair? lst) (set-cdr! (last-pair lst) (list item)) lst)
        ((null? lst) (list item))
        (else (%wrong-type "cons-last!" lst))))

(define (char-set-empty? char-set)
  (= (char-set-size char-set) 0))

; MIT's argument order: the set, then the character.
(define (char-set-member? char-set char)
  (char-in-set? char char-set))

;; Unsigned 16- and 32-bit bytevector access, little- and big-endian.
; MIT's check of the index of a size-byte field: anything but an exact
; integer with the field inside the bytevector is out of range under the
; ref procedure (even for a set!). A negative index gets past it, to be
; reported by bytevector-u8-ref or bytevector-u8-set!.
(define (%bytevector-uint-index who bytevector index size)
  (if (not (and (exact-integer? index)
                (<= (+ index size) (bytevector-length bytevector))))
      (%bad-range who index)))

(define (%bytevector-uint-ref who bytevector index size big-endian?)
  (%bytevector-uint-index who bytevector index size)
  (let loop ((k 0) (value 0))
    (if (= k size)
        value
        (loop (+ k 1)
              (+ (* value 256)
                 (bytevector-u8-ref bytevector
                                    (+ index (if big-endian? k (- size 1 k)))))))))

(define (%bytevector-uint-set! who bytevector index value size big-endian?)
  (%bytevector-uint-index
   (string-append (substring who 0 (- (string-length who) 5)) "-ref")
   bytevector index size)
  (if (not (and (exact-nonnegative-integer? value)
                (< value (expt 256 size))))
      (%wrong-type who value))
  (let loop ((k 0) (value value))
    (if (< k size)
        (begin
          (bytevector-u8-set! bytevector
                              (+ index (if big-endian? (- size 1 k) k))
                              (remainder value 256))
          (loop (+ k 1) (quotient value 256))))))

(define (bytevector-u16le-ref bv index)
  (%bytevector-uint-ref "bytevector-u16le-ref" bv index 2 #f))
(define (bytevector-u16be-ref bv index)
  (%bytevector-uint-ref "bytevector-u16be-ref" bv index 2 #t))
(define (bytevector-u32le-ref bv index)
  (%bytevector-uint-ref "bytevector-u32le-ref" bv index 4 #f))
(define (bytevector-u32be-ref bv index)
  (%bytevector-uint-ref "bytevector-u32be-ref" bv index 4 #t))
(define (bytevector-u16le-set! bv index value)
  (%bytevector-uint-set! "bytevector-u16le-set!" bv index value 2 #f))
(define (bytevector-u16be-set! bv index value)
  (%bytevector-uint-set! "bytevector-u16be-set!" bv index value 2 #t))
(define (bytevector-u32le-set! bv index value)
  (%bytevector-uint-set! "bytevector-u32le-set!" bv index value 4 #f))
(define (bytevector-u32be-set! bv index value)
  (%bytevector-uint-set! "bytevector-u32be-set!" bv index value 4 #t))

; MIT fixnum, integer and flonum operator families, as aliases of the generic ones.
(define fix:+ +)
(define fix:- -)
(define fix:* *)
(define fix:= =)
(define fix:< <)
(define fix:> >)
(define fix:<= <=)
(define fix:>= >=)
(define fix:quotient quotient)
(define fix:remainder remainder)
(define fix:zero? zero?)
(define fix:positive? positive?)
(define fix:negative? negative?)
(define fix:min min)
(define fix:max max)
(define fix:1+ 1+)
(define fix:-1+ -1+)
(define fix:and bitwise-and)
(define fix:or bitwise-ior)
(define fix:xor bitwise-xor)
(define fix:not bitwise-not)
(define fix:lsh arithmetic-shift)
(define int:+ +)
(define int:- -)
(define int:* *)
; MIT's int:= is a separate two-argument procedure, so make-hash-table can
; accept it without accepting =.
(define (int:= x y) (= x y))
(define int:< <)
(define int:> >)
(define int:<= <=)
(define int:>= >=)
(define int:quotient quotient)
(define int:remainder remainder)
(define int:zero? zero?)
(define int:positive? positive?)
(define int:negative? negative?)
(define int:abs abs)
(define (int:negate x) (- x))
(define int:1+ 1+)
(define int:-1+ -1+)
(define flo:+ +)
(define flo:- -)
(define flo:* *)
(define flo:/ /)
(define flo:= =)
(define flo:< <)
(define flo:> >)
(define flo:<= <=)
(define flo:>= >=)
(define flo:abs abs)
(define flo:sqrt sqrt)
(define flo:exp exp)
(define flo:log log)
(define flo:sin sin)
(define flo:cos cos)
(define flo:tan tan)
(define flo:atan atan)
(define flo:atan2 atan)
(define flo:asin asin)
(define flo:acos acos)
(define flo:expt expt)
(define flo:floor floor)
(define flo:ceiling ceiling)
(define flo:round round)
(define flo:truncate truncate)
(define flo:zero? zero?)
(define flo:positive? positive?)
(define flo:negative? negative?)
(define flo:min min)
(define flo:max max)
(define flo:finite? finite?)
(define flo:nan? nan?)
(define flo:floor->exact floor->exact)
(define flo:ceiling->exact ceiling->exact)
(define flo:round->exact round->exact)
(define flo:truncate->exact truncate->exact)
(define (flo:negate x) (- x))
(define (fix:fixnum? x) (and (exact-integer? x) (<= -1073741824 x 1073741823)))
(define fixnum? fix:fixnum?)
(define (index-fixnum? x) (and (fix:fixnum? x) (>= x 0)))
(define (flo:flonum? x) (and (real? x) (inexact? x) (not (nan? x)) #t))
(define (flonum? x) (and (real? x) (inexact? x) #t))
(define (char-graphic? c) (and (char? c) (not (char-whitespace? c)) (not (char<? c #\space)) (not (char=? c #\delete)) #t))
(define (char-printing? c) (or (char-graphic? c) (char=? c #\space)))
(define (char-newline? c) (char=? c #\newline))
(define (char-cased? c) (not (char=? (char-upcase c) (char-downcase c))))
(define (char-titlecase c) (char-upcase c))
(define char-code-limit 1114112)
(define (symbol . objects) (string->symbol (apply string objects)))
(define (symbol>? a b) (symbol<? b a))
(define (vector-any predicate vector)
  (let ((n (vector-length vector)))
    (let loop ((i 0))
      (and (< i n) (or (predicate (vector-ref vector i)) (loop (+ i 1)))))))
(define (vector-every predicate vector)
  (let ((n (vector-length vector)))
    (let loop ((i 0) (last #t))
      (if (< i n)
          (let ((r (predicate (vector-ref vector i)))) (and r (loop (+ i 1) r)))
          last))))
(define (%exit . args) (apply exit args))

;;; --- MIT associations: 1D tables, 2D tables, association-procedure ----------
;;; A 1D table maps keys (compared with eqv?) to values. MIT holds its keys
;;; weakly; here they are strong. The alist is kept newest first, and listed
;;; oldest first, as MIT lists it.
(define %1d-table-type (%make-record-type '1d-table '(alist) '(opaque sealed)))
(define (make-1d-table) (%make-record %1d-table-type #f '()))
(define (1d-table? object) (%record-of? object %1d-table-type))
(define (%1d-table-alist table who)
  (guarantee 1d-table? table who)
  (%record-ref table %1d-table-type 0 who))
(define (1d-table/put! table key value)
  (let ((entry (assv key (%1d-table-alist table '1d-table/put!))))
    (if entry
        (set-cdr! entry value)
        (%record-set! table %1d-table-type 0
                      (cons (cons key value) (%record-ref table %1d-table-type 0 '1d-table/put!))
                      '1d-table/put!))))
(define (1d-table/get table key default)
  (let ((entry (assv key (%1d-table-alist table '1d-table/get))))
    (if entry (cdr entry) default)))
(define (1d-table/lookup table key if-found if-not-found)
  (let ((entry (assv key (%1d-table-alist table '1d-table/lookup))))
    (if entry (if-found (cdr entry)) (if-not-found))))
(define (1d-table/remove! table key)
  (let ((alist (%1d-table-alist table '1d-table/remove!)))
    (%record-set! table %1d-table-type 0
                  (remove (lambda (entry) (eqv? (car entry) key)) alist)
                  '1d-table/remove!)))
(define (1d-table/alist table)
  (map (lambda (entry) (cons (car entry) (cdr entry)))
       (reverse (%1d-table-alist table '1d-table/alist))))
(define (1d-table/for-each procedure table)
  (for-each (lambda (entry) (procedure (car entry) (cdr entry)))
            (1d-table/alist table)))

;;; 2D association tables: a global property list keyed by two objects (eqv?).
;;; Each x has its alist of (y . value), newest first, as MIT lists them.
(define %2d-table '())
(define (2d-put! x y value)
  (let ((row (assv x %2d-table)))
    (if row
        (let ((entry (assv y (cdr row))))
          (if entry
              (set-cdr! entry value)
              (set-cdr! row (cons (cons y value) (cdr row)))))
        (set! %2d-table (cons (list x (cons y value)) %2d-table)))))
(define (2d-get x y)
  (let ((row (assv x %2d-table)))
    (and row
         (let ((entry (assv y (cdr row))))
           (and entry (cdr entry))))))
(define (2d-remove! x y)
  (let ((row (assv x %2d-table)))
    (and row
         (begin
           (set-cdr! row (remove (lambda (entry) (eqv? (car entry) y)) (cdr row)))
           (if (null? (cdr row))
               (set! %2d-table (remove (lambda (r) (eq? r row)) %2d-table)))))))
(define (2d-get-alist-x x)
  (let ((row (assv x %2d-table)))
    (if row
        (map (lambda (entry) (cons (car entry) (cdr entry))) (cdr row))
        '())))
(define (2d-get-alist-y y)
  (let loop ((rows %2d-table) (result '()))
    (if (null? rows)
        (reverse result)
        (let ((entry (assv y (cdar rows))))
          (loop (cdr rows)
                (if entry (cons (cons (caar rows) (cdr entry)) result) result))))))

;;; (association-procedure eqv? selector) => (lambda (key items) ...), which
;;; returns the first item whose selected part is eqv? to key, or #f.
(define (association-procedure eqv? selector)
  (lambda (key items)
    (let loop ((rest items))
      (cond ((pair? rest)
             (if (eqv? (selector (car rest)) key)
                 (car rest)
                 (loop (cdr rest))))
            ((null? rest) #f)
            (else
             (error (string-append "The object " (write-to-string items)
                                   " is not the correct type.")))))))

;;; --- MIT promise procedures ---------------------------------------------------
(define (promise-forced? promise)
  (guarantee promise? promise 'promise-forced?)
  (if (car (%promise-state promise)) #t #f))
;; The thunk's value must itself be a promise, as with delay-force.
(define (make-unforced-promise thunk)
  (%make-lazy-promise thunk))
(define (promise-value promise)
  (guarantee promise? promise 'promise-value)
  (let ((state (%promise-state promise)))
    (if (car state)
        (cdr state)
        (error "Promise not yet forced:" promise))))

;;; (within-continuation k thunk) calls thunk in k's dynamic state and passes
;;; its values to k; the call/cc wrapper does the winding (see %continuation).
(define (within-continuation continuation thunk)
  (guarantee continuation? continuation 'within-continuation)
  (if (compound-procedure? continuation)
      (begin
        (set! %within-continuation-thunk thunk)
        (continuation))
      (call-with-values thunk continuation)))

(define int:->flonum exact->inexact)
(define int:modulo modulo)
(define int:integer? exact-integer?)
