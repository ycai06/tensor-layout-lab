; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x102 (- param_N 1)))
(let ((?x342 (* 2 ?x102)))
(let (($x34 (>= ?x342 0)))
(let (($x51 (>= 2 0)))
(let (($x55 (>= ?x102 0)))
(not (and $x55 $x51 $x34))))))))
(check-sat)
