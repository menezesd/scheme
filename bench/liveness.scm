; A suspended caller needs the length but no longer needs the list itself.
; Allocate in the callee to trigger collections while the caller is waiting.
(define (allocate n)
  (let loop ((i n))
    (if (zero? i) 1
        (begin (iota 10000) (loop (- i 1))))))
(define (consume xs)
  (+ (length xs) (allocate 28)))
(write (let loop ((i 30) (s 0))
         (if (zero? i) s
             (loop (- i 1) (+ s (consume (iota 100000)))))))
(newline)
