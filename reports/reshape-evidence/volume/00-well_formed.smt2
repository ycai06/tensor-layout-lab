; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x247 (>= 3 0)))
(let (($x170 (>= param_N 0)))
(let (($x278 (>= 2 0)))
(not (and $x170 $x278 $x170 $x247))))))
(check-sat)
