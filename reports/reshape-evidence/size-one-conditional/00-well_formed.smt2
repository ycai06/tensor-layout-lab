; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 1))
(assert
 (let ((?x170 (* 2 param_N)))
(let (($x120 (>= ?x170 0)))
(let (($x66 (>= param_N 0)))
(let (($x83 (>= 2 0)))
(not (and $x83 $x66 $x120)))))))
(check-sat)
