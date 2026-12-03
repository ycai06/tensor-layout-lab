; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x425 (= (mod 8 4) 0)))
(let (($x409 (> 8 0)))
(let (($x494 (> param_N 0)))
(not (and $x494 $x409 $x425))))))
(check-sat)
