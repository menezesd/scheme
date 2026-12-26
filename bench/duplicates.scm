; Distinct keys exercise every failed membership search. A second pass
; checks that the first occurrence of each key wins.
(define keys (iota 4000))
(define unique (delete-duplicates (append keys (reverse keys)) eqv?))
(write (list (length unique) (equal? unique keys)))
(newline)
