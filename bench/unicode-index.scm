; Walk every position in a mixed-width string in a nonsequential order.
(define text (list->string (map (lambda (i) (string-ref "xλ界🙂" (modulo i 4)))
                                (iota 32000))))
(define n (string-length text))
(write (do ((i 0 (+ i 1))
            (s 0 (+ s (char->integer (string-ref text (modulo (* 9887 i) n))))))
           ((= i n) s)))
(newline)
