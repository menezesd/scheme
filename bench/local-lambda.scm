; A transient procedure captures a parameter and has one local call site.
(define (offset x d)
  (let ((f (lambda (y) (+ y d)))) (f x)))
(write (let loop ((n 600000) (x 0))
         (if (zero? n) x (loop (- n 1) (offset x 2)))))
(newline)
