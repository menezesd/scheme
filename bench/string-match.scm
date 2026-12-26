; Compare long matching runs around a small edit. The differing characters
; share leading bytes (😀 and 😁) or trailing bytes (é and ĩ).
(define run (make-string 32768 #\λ))
(define left (string-append run "😀é" run))
(define right (string-append run "😁ĩ" run))
(write
  (let loop ((n 24) (total 0))
    (if (zero? n)
        total
        (loop (- n 1)
              (+ total
                 (string-match-forward left right)
                 (string-match-backward left right)
                 (string-search-backward "λλ" left))))))
(newline)
