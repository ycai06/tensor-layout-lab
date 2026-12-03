; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x171 (* 1 param_N)))
(let ((?x279 (* ?x171 2)))
(and (distinct ?x279 (* ?x171 3)) true))))
(check-sat)
