; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 0))
(assert
 (>= param_T 0))
(assert
 (let (($x161 (>= 128 0)))
(let (($x175 (>= param_T 0)))
(let (($x111 (>= param_B 0)))
(let (($x197 (>= 32 0)))
(let (($x39 (>= 4 0)))
(not (and $x111 $x175 $x39 $x197 $x111 $x175 $x161))))))))
(check-sat)
