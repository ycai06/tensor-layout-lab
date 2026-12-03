; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x209 (* (* (* 1 param_N) 1) 3)))
(and (distinct ?x209 (* 1 (* param_N 3))) true)))
(check-sat)
