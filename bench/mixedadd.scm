; Alternate flonums and fixnums at the same addition site.
(define (advance n x d)
  (let loop ((i 0) (s x))
    (if (< i n) (loop (+ i 1) (+ s d)) s)))
(write (let loop ((i 100000) (n 0))
         (if (= i 0) n (loop (- i 1) (+ n (advance 30 0.0 0.125) (advance 30 0 1))))))
(newline)
