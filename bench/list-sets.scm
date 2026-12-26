; Equal sets in opposite orders, followed by partially overlapping sets.
(define left (iota 8000))
(define right (reverse left))
(write (list (lset= eqv? left right)
             (length (lset-intersection eqv? left (iota 8000 4000)))))
(newline)
