; Alternate members and gaps to exercise lookup across many distinct ranges.
(define members (map integer->char (iota 4000 128 2)))
(define sparse (list->char-set members))
(write (count (lambda (c) (char-set-contains? sparse c))
              (map integer->char (iota 8000 128))))
(newline)
