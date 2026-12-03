; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x93 (* (* (* 1 param_N) 2) 3)))
(and (distinct ?x93 (* (* 1 param_N) 6)) true)))
(check-sat)
