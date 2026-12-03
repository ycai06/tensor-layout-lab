; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_A () Int)
(declare-fun param_B () Int)
(declare-fun param_C () Int)
(assert
 (>= param_A 1))
(assert
 (>= param_B 1))
(assert
 (>= param_C 1))
(assert
 (let ((?x71 (* param_A param_B)))
 (= param_C ?x71)))
(assert
 (let (($x112 (= param_B 1)))
(let (($x310 (not $x112)))
(let (($x265 (<= param_C 1)))
(let (($x161 (or $x265 $x310)))
(let ((?x135 (ite $x112 2 0)))
(let ((?x188 (ite $x112 (- 2) 0)))
(let ((?x71 (* param_A param_B)))
(let ((?x100 (* 2 ?x71)))
(let (($x104 (= (+ (ite (= ?x100 (* 2 param_B)) ?x100 0) ?x188 ?x135) 0)))
(let (($x136 (not (<= param_B 0))))
(let ((?x276 (* 2 param_B)))
(let ((?x121 (ite $x112 ?x276 0)))
(let ((?x137 (ite $x112 (* (- 2) param_B) 0)))
(let (($x32 (and (not (<= ?x71 1)) (not (= (+ ?x137 (ite (= ?x71 1) ?x100 0) ?x121) 0)) $x265)))
(or $x32 (and $x136 (not (<= ?x100 ?x276)) (not $x104) $x161)))))))))))))))))
(check-sat)
