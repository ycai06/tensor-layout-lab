; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x106 (= (mod 16 8) 0)))
(let (($x727 (> 16 0)))
(let (($x282 (> param_N 0)))
(not (and $x282 $x727 $x106))))))
(check-sat)
