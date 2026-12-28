; Search across multibyte text in both directions, including bounded misses.
(define text (string-append "😀" (make-string 1024 #\λ) "界"))
(define targets (char-set "acegikmoqsuwy界😀"))
(define (search-many count)
  (let loop ((n count) (sum 0))
    (if (= n 0)
        sum
        (loop (- n 1)
              (+ sum
                 (string-find-next-char-in-set text targets 1)
                 (string-find-previous-char-in-set text targets 0 1025)
                 (if (string-find-next-char-in-set text targets 1 1025) 1 0))))))
(write (search-many 100))
(newline)
