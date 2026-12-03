; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let (($x278 (>= param_N 0)))
(let (($x292 (>= 6 0)))
(let (($x66 (>= 3 0)))
(let (($x230 (>= 2 0)))
(not (and $x230 $x66 $x278 $x292 $x278)))))))
(check-sat)
