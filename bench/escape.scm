; Invoke a continuation inside its original dynamic extent.
(define (choose n)
  (call/cc (lambda (return)
             (if (odd? n) (return 1))
             2)))
(write (let loop ((i 250000) (s 0))
         (if (zero? i) s
             (loop (- i 1) (+ s (choose i))))))
(newline)
