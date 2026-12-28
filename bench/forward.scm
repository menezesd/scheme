; A procedure and its arguments flow through a local forwarding call.
(define (forward x d)
  (let ((combine (lambda (a b) (+ a b d))) (a x) (b 1))
    (combine a b)))
(define (run n)
  (let loop ((i n) (x 0))
    (if (zero? i) x (loop (- i 1) (forward x 2)))))
(write (run 800000))
(newline)
