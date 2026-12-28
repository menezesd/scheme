; Keep the number of pairs visited comparable across the old 1000-pair
; fast-loop limit. Use the same list for both length and list?.
(define (scan xs count)
  (let loop ((n count) (sum 0))
    (if (= n 0)
        sum
        (loop (- n 1) (+ sum (if (list? xs) (length xs) 0))))))

(write (scan (iota 999) 5000))
(newline)
(write (scan (iota 1001) 5000))
(newline)
(write (scan (iota 2000) 2500))
(newline)
