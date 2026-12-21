; Compilation: macro expansion and eval.
(define env user-initial-environment)
(define-syntax my-or
  (syntax-rules () ((_) #f) ((_ e) e) ((_ e r ...) (let ((t e)) (if t t (my-or r ...))))))
(define-syntax while
  (syntax-rules () ((_ c b ...) (let lp () (when c b ... (lp))))))
(define (form i)
  `(let* ((x ,i) (y (* x 2)))
     (define (f a b) (cond ((my-or #f (= a 0)) b) (else (f (- a 1) (+ b y)))))
     (let ((n 0))
       (while (< n 3) (set! n (+ n 1)))
       (case (f 3 n) ((1 2 3) 'small) (else (+ x y n))))))
(write (let loop ((i 0) (s 0)) (if (= i 4000) s (loop (+ i 1) (+ s (let ((v (eval (form i) env))) (if (number? v) v 0)))))))
(newline)
