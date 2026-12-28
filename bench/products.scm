; Products of local values with a single consumer.
(define (dot a b c d) (+ (* a b) (* c d)))
(define (step x a b) (+ (* a x) b))
(define (iterate n a b c d)
  (let loop ((i n) (x 1.0))
    (if (= i 0) x
        (loop (- i 1) (step (dot x a c d) a b)))))
(write (iterate 1200000 0.5 0.25 0.125 0.5))
(newline)
