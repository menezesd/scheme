; Select one field of a temporary pair.
(define (first x y) (car (cons x y)))
(define (second x y) (cdr (cons x y)))
(write (let loop ((n 2000000) (s 0))
         (if (= n 0) s
             (loop (- n 1) (+ (first s n) (second n 1))))))
(newline)
