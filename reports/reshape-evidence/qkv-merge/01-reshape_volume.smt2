; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 0))
(assert
 (>= param_T 0))
(assert
 (let ((?x92 (* (* (* (* 1 param_B) param_T) 4) 32)))
(and (distinct ?x92 (* (* (* 1 param_B) param_T) 128)) true)))
(check-sat)
