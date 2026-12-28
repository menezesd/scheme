; Reuse the input strings to measure numeric conversion independently of I/O.
(define (parse-many text count)
  (let loop ((i count) (last #f))
    (if (= i 0)
        (begin (write last) (newline))
        (loop (- i 1) (string->number text)))))

(parse-many "12345-67890i" 200000)
(parse-many "1.25e-2+2.5e+3i" 100000)
(parse-many "1/3+2/7i" 30000)
(parse-many "#e1.25e2-2.5i" 30000)
(parse-many "123456789" 200000)
