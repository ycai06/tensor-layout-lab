; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 5))
(assert
 (not (and (> param_N 0))))
(check-sat)
