; Fraction reduction with coprime and reducible operands beyond int64.
(define (parse-fraction text)
  (let loop ((i 50000) (last #f))
    (if (= i 0)
        (begin (write last) (newline))
        (loop (- i 1) (string->number text)))))

(parse-fraction "18446744073709551617/18446744073709551616")
(parse-fraction "123456789012345678900/150")
(parse-fraction "#e12345678901234567890.125")
