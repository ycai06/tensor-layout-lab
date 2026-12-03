; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x798 (= (mod 8 4) 0)))
(let (($x667 (> 8 0)))
(let (($x1994 (> param_N 0)))
(not (and $x1994 $x667 $x798))))))
(check-sat)
