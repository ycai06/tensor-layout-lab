; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (<= param_N 1))
(assert
 (let (($x238 (<= param_N 0)))
(let (($x108 (or $x238 (not (= param_N 1)))))
(let ((?x167 (* (- 1) param_N)))
(let (($x130 (= param_N 1)))
(let ((?x171 (ite $x130 1 0)))
(let ((?x247 (ite (= param_N 0) (- 14) 0)))
(let (($x232 (not $x238)))
(and $x232 (not (= (+ ?x247 ?x171 ?x167) (- 7))) $x108)))))))))
(check-sat)
