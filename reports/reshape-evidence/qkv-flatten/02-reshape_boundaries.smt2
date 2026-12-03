; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 0))
(assert
 (>= param_T 0))
(assert
 (let (($x56 (= param_T 1)))
(let ((?x137 (ite $x56 (* (- 384) param_T) 0)))
(let ((?x153 (* param_B param_T)))
(let ((?x188 (* (- 384) ?x153)))
(let (($x87 (= ?x153 1)))
(let ((?x212 (ite $x87 ?x188 0)))
(let ((?x55 (ite $x56 (* 384 param_T) 0)))
(let (($x210 (not (<= ?x153 1))))
(let ((?x104 (ite $x56 (- 128) 0)))
(let ((?x152 (ite $x56 384 0)))
(let ((?x30 (+ (ite (= (* 128 ?x153) (* 128 param_T)) ?x188 0) ?x152 ?x104)))
(let (($x183 (not (<= param_T 0))))
(let (($x43 (and $x183 (not (<= (* 128 ?x153) (* 128 param_T))) (not (= ?x30 0)))))
(or $x43 (and $x210 (not (= (+ ?x55 ?x212 ?x137) (- 256)))))))))))))))))))
(check-sat)
