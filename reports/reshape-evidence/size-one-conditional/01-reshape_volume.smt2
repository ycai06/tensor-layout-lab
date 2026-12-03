; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 1))
(assert
 (let ((?x265 (* (* 1 2) param_N)))
(and (distinct ?x265 (* 1 (* 2 param_N))) true)))
(check-sat)
