; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 7))
(assert
 (let (($x274 (<= param_N 0)))
(let (($x23 (or (not (= param_N 1)) $x274)))
(let ((?x157 (* (- 1) param_N)))
(let (($x247 (= param_N 1)))
(let ((?x47 (ite $x247 1 0)))
(let ((?x178 (ite (= param_N 0) (- 14) 0)))
(let (($x193 (not $x274)))
(and $x193 (not (= (+ ?x178 ?x47 ?x157) (- 7))) $x23)))))))))
(check-sat)
