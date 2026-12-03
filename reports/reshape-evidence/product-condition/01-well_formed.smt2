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
 (let (($x113 (>= 2 0)))
(let (($x167 (>= param_C 0)))
(let (($x66 (>= param_B 0)))
(let (($x91 (>= param_A 0)))
(not (and $x91 $x66 $x113 $x167 $x113)))))))
(check-sat)
