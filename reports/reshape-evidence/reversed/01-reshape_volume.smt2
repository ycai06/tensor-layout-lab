; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x153 (* (* (* 1 2) param_N) 3)))
(and (distinct ?x153 (* 1 (* param_N 6))) true)))
(check-sat)
