; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x27 (and (and (distinct (- 1) 0) true) (> 8 0) (>= 7 0) (< 7 8) (>= (+ 7 (* (- 1) (- 8 1))) 0) (> 8 (+ 7 (* (- 1) (- 8 1)))))))
(let (($x9 (> param_N 0)))
(not (and $x9 $x9 $x27)))))
(check-sat)
