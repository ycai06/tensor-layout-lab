; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_R () Int)
(declare-fun param_W () Int)
(assert
 (>= param_R 1))
(assert
 (<= param_R 2147483647))
(assert
 (>= param_W 1))
(assert
 (<= param_W 2147483647))
(assert
 (let ((?x13 (* param_R param_W)))
 (> 2147483393 ?x13)))
(assert
 (not (and (> param_R 0) (> param_W 0))))
(check-sat)
