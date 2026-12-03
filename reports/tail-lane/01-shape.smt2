; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x20 (div (+ 7 param_N) 8)))
(or (and (distinct ?x20 ?x20) true) (and (distinct 8 8) true))))
(check-sat)
