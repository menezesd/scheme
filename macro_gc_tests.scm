;;; Loaded with a minimal library so the first macro lookup happens under
;;; GC stress. The full library already initializes the private markers.

(define (helper x) (+ x 2))

(define-syntax twice
  (syntax-rules ()
    ((_ expr)
     (let* ((a (helper expr)) (b (helper a)))
       ((lambda (c) `(got ,c ,expr)) b)))))

;; The argument belongs to the caller. The references to helper and the
;; introduced binders belong to the template, even after a collection.
(write (let ((helper (lambda (x) #f)) (a 7)) (twice a)))
(newline)

(write
  (let-syntax ((pair (syntax-rules ()
                       ((_ expr)
                        (let* ((v (helper expr)) (w (helper v)))
                          (list v w))))))
    (let ((helper (lambda (x) #f))) (pair 10))))
(newline)
