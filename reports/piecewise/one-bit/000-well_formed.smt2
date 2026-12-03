; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x427 (= (mod 4 2) 0)))
(let (($x727 (> 4 0)))
(let (($x229 (> param_N 0)))
(not (and $x229 $x727 $x427))))))
(check-sat)
