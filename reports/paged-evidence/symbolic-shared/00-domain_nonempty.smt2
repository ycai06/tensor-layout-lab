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
(check-sat)
