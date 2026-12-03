; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_P () Int)
(declare-fun param_F () Int)
(declare-fun param_G () Int)
(declare-fun param_J () Int)
(assert
 (>= param_P 1))
(assert
 (>= param_F 0))
(assert
 (<= param_F 4))
(assert
 (>= param_G 0))
(assert
 (<= param_G 4))
(assert
 (>= param_J 0))
(assert
 (<= param_J 4))
(assert
 (< param_F param_G))
(assert
 (< param_G param_J))
(assert
 (let (($x394 (and (>= 0 0) (< 0 param_P) (>= 1 0) (<= 1 (+ param_P 1)))))
(let (($x498 (and (>= 5 0) (> param_P 0) (> 3 0) (> 8 0))))
(not (and $x498 $x394 $x394)))))
(check-sat)
