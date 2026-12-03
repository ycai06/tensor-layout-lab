; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let (($x156 (>= 6 0)))
(let (($x119 (>= param_N 0)))
(let (($x171 (>= 3 0)))
(let (($x130 (>= 2 0)))
(not (and $x119 $x130 $x171 $x119 $x156)))))))
(check-sat)
