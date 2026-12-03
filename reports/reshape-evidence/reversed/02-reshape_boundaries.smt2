; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 0))
(assert
 (let (($x93 (= param_N 1)))
(let ((?x96 (ite $x93 3 0)))
(let ((?x67 (ite $x93 (- 3) 0)))
(let ((?x260 (* 6 param_N)))
(let ((?x173 (ite (= param_N 0) ?x260 0)))
(let (($x265 (<= param_N 0)))
(let (($x274 (not $x265)))
(let ((?x65 (+ (ite $x93 (* (- 3) param_N) 0) (ite $x93 (* 3 param_N) 0))))
(let (($x128 (and $x274 (not (= ?x65 0)))))
(or $x128 (and $x274 (not (= (+ ?x173 ?x67 ?x96) 0))))))))))))))
(check-sat)
