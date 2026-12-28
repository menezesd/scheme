; A loop with an invariant step and an unboxed accumulator.
(define (advance n x d)
  (let loop ((i 0) (s x))
    (if (< i n) (loop (+ i 1) (+ s d)) s)))
(write (advance 6000000 1.0 0.125))
(newline)
