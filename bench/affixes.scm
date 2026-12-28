; Short case-insensitive matches at either end of a long Unicode string.
(define text (string-append "Straße" (make-string 8192 #\λ) "ﬃ"))
(write
  (let loop ((n 200) (count 0))
    (if (= n 0) count
        (loop (- n 1)
              (if (and (string-prefix-ci? "STRASSE" text)
                       (string-suffix-ci? "fi" text))
                  (+ count 1) count)))))
(newline)
