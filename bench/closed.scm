; Repeat a lambda expression that captures no local binding.
(define (make-op) (lambda (x) (+ x 1)))
(define (run n)
  (let loop ((i n) (s 0))
    (if (= i 0) s (loop (- i 1) ((make-op) s)))))
(write (run 1500000))
(newline)
