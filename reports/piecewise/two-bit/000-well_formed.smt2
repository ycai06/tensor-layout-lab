; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x1513 (= (mod 8 4) 0)))
(let (($x29 (> 8 0)))
(let (($x831 (> param_N 0)))
(not (and $x831 $x29 $x1513))))))
(check-sat)
