; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 1))
(assert
 (>= param_T 1))
(assert
 (or (and (distinct param_B param_B) true) (and (distinct 4 4) true) (and (distinct param_T param_T) true) (and (distinct 32 32) true)))
(check-sat)
