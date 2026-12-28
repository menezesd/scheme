; Ordinary and tail calls through local procedure arguments.
(define (twice f x) (f (f x)))
(define (inc x) (+ x 1))
(define (repeat f n x)
  (if (= n 0) x (repeat f (- n 1) (twice f x))))
(write (repeat inc 1500000 0))
(newline)
