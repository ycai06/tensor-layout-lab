; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 1))
(assert
 (>= param_T 1))
(assert
 (let (($x278 (and (and (distinct 1 0) true) (> 1 0) (>= 1 0) (< 1 3) (>= (+ 1 (* 1 (- 1 1))) 0) (> 3 (+ 1 (* 1 (- 1 1)))))))
(let (($x223 (> 32 0)))
(let (($x596 (> 4 0)))
(let (($x7 (> 3 0)))
(let (($x99 (> param_T 0)))
(let (($x334 (> param_B 0)))
(not (and $x334 $x99 $x7 $x596 $x223 $x278)))))))))
(check-sat)
