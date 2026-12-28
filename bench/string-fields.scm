; Long multibyte runs, sparse separators and retained ranges.
(define word (make-string 512 #\λ))
(define fields (string-append word "😀界" word "界" word))
(define separators (char-set "界😀"))
(define split (string-splitter 'delimiter separators))
(define padded (string-append word "😀界" word))
(write (let loop ((n 200) (count 0))
         (if (= n 0) count
             (loop (- n 1)
                   (+ count (length (split fields))
                      (length (string-split fields #\界))
                      (string-length (string-trim padded separators)))))))
(newline)
