; Drain a table without depending on the order in which keys are removed.
(define table (make-equal-hash-table))
(do ((i 0 (+ i 1))) ((= i 8000))
  (hash-table-set! table i (+ i 1)))
(write
 (let loop ((sum 0))
   (if (hash-table-empty? table)
       sum
       (call-with-values (lambda () (hash-table-pop! table))
         (lambda (key value) (loop (+ sum (- value key))))))))
(newline)
