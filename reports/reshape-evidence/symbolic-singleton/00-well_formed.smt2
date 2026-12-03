; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let ((?x47 (* param_N 3)))
(let (($x260 (>= ?x47 0)))
(let (($x236 (>= 3 0)))
(let (($x247 (>= 1 0)))
(let (($x345 (>= param_N 0)))
(not (and $x345 $x247 $x236 $x260))))))))
(check-sat)
