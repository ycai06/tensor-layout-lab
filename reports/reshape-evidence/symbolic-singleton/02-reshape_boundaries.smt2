; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let (($x168 (not (<= param_N 1))))
(and $x168 (not (or (not (= param_N 1)) (= (* (- 3) param_N) 0))))))
(check-sat)
