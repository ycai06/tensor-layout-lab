; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 1))
(assert
 (>= param_T 1))
(assert
 (let (($x61 (> 32 0)))
(let (($x62 (> param_T 0)))
(let (($x48 (> 4 0)))
(let (($x206 (> param_B 0)))
(let (($x109 (and (and (distinct 1 0) true) (> 1 0) (>= 1 0) (< 1 3) (>= (+ 1 (* 1 (- 1 1))) 0) (> 3 (+ 1 (* 1 (- 1 1)))))))
(let (($x19 (> 3 0)))
(not (and $x206 $x62 $x19 $x48 $x61 $x109 $x206 $x48 $x62 $x61)))))))))
(check-sat)
