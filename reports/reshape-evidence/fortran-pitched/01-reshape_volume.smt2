; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x267 (* (* (* 1 2) 3) param_N)))
(and (distinct ?x267 (* (* 1 6) param_N)) true)))
(check-sat)
