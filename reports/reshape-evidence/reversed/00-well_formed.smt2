; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x162 (* param_N 6)))
(let (($x345 (>= ?x162 0)))
(let (($x61 (>= 3 0)))
(let (($x119 (>= param_N 0)))
(let (($x178 (>= 2 0)))
(not (and $x178 $x119 $x61 $x345))))))))
(check-sat)
