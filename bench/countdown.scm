; A stable flonum addition in a descending loop.
(define (advance n x d)
  (let loop ((i n) (s x))
    (if (= i 0) s (loop (- i 1) (+ s d)))))
(write (advance 6000000 1.0 0.125))
(newline)
