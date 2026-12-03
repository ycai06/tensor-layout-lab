; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 7))
(assert
 (let ((?x45 (* 2 param_N)))
(let (($x71 (>= ?x45 0)))
(let (($x170 (>= param_N 0)))
(let (($x99 (>= 2 0)))
(not (and $x99 $x170 $x71)))))))
(check-sat)
