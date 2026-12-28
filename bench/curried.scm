(define (combine a b) (((lambda (x) (lambda (y) (+ x y))) a) b))
(write (let loop ((n 800000) (s 0))
         (if (zero? n) s (loop (- n 1) (combine s 1)))))
(newline)
