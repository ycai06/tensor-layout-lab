; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_A () Int)
(declare-fun param_B () Int)
(declare-fun param_C () Int)
(assert
 (>= param_A 1))
(assert
 (>= param_B 1))
(assert
 (>= param_C 1))
(assert
 (let ((?x71 (* param_A param_B)))
 (= param_C ?x71)))
(assert
 (let ((?x108 (* (* (* 1 param_A) param_B) 2)))
(and (distinct ?x108 (* (* 1 param_C) 2)) true)))
(check-sat)
