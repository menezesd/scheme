; Only one slice observes these edits. Keep unrelated views live throughout.
(define other (make-string 10 #\x))
(define views (list-tabulate 2000 (lambda (i) (string-slice other 0 5))))
(define text (make-string 10000 #\a))
(define watched (string-slice text 500 505))
(do ((i 0 (+ i 1))) ((= i 10000)) (string-set! text i #\b))
(write (list (length views) (car views) watched))
(newline)
