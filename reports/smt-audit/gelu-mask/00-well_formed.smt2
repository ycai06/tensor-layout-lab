; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (not (and (> param_N 0))))
(check-sat)
