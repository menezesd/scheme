; Interleave sequential reads of three independently allocated UTF-8 strings.
(define (scan a b c)
  (do ((i 0 (+ i 1))
       (matches 0 (if (char=? (string-ref a i) (string-ref b i) (string-ref c i))
                      (+ matches 1)
                      matches)))
      ((= i (string-length a)) matches)))
(write (scan (make-string 16000 #\λ) (make-string 16000 #\λ) (make-string 16000 #\λ)))
(newline)
