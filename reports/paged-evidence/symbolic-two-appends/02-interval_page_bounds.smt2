; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_P () Int)
(declare-fun param_F () Int)
(declare-fun param_G () Int)
(declare-fun param_J () Int)
(assert
 (>= param_P 1))
(assert
 (>= param_F 0))
(assert
 (<= param_F 4))
(assert
 (>= param_G 0))
(assert
 (<= param_G 4))
(assert
 (>= param_J 0))
(assert
 (<= param_J 4))
(assert
 (< param_F param_G))
(assert
 (= param_G param_J))
(assert
 (let (($x17 (<= 5 param_J)))
(let (($x553 (or (< param_J 0) $x17)))
(let ((?x63 (- (* 1 param_P) 0)))
(let ((?x496 (+ param_P 1)))
(let ((?x50 (- ?x496 ?x63)))
(let ((?x236 (ite (<= param_P ?x50) param_P ?x50)))
(let ((?x57 (- ?x496 1)))
(let ((?x29 (- ?x57 ?x63)))
(let ((?x89 (ite (<= ?x29 0) 0 ?x29)))
(let (($x224 (< ?x89 ?x236)))
(let (($x171 (and $x224 $x553)))
(let ((?x406 (ite (<= param_P ?x29) param_P ?x29)))
(let ((?x19 (- 0 ?x63)))
(let ((?x614 (ite (<= ?x19 0) 0 ?x19)))
(let (($x338 (< ?x614 ?x406)))
(let (($x674 (and $x338 $x553)))
(let (($x427 (<= 5 param_F)))
(let (($x380 (or (< param_F 0) $x427)))
(let ((?x52 (- (* 0 param_P) 0)))
(let ((?x23 (- ?x496 ?x52)))
(let ((?x56 (ite (<= param_P ?x23) param_P ?x23)))
(let ((?x455 (- ?x57 ?x52)))
(let ((?x630 (ite (<= ?x455 0) 0 ?x455)))
(let (($x189 (and (< ?x630 ?x56) $x380)))
(let ((?x35 (ite (<= param_P ?x455) param_P ?x455)))
(let ((?x210 (- 0 ?x52)))
(let ((?x97 (ite (<= ?x210 0) 0 ?x210)))
(let (($x161 (and (< ?x97 ?x35) $x380)))
(let (($x513 (and (> ?x496 0) (> ?x496 (- (* param_P 2) 0)))))
(let (($x44 (or (< param_G 0) (<= 5 param_G))))
(let (($x580 (and $x224 $x44)))
(let (($x762 (and $x338 $x44)))
(or $x513 $x161 $x189 $x762 $x580 $x513 $x161 $x189 $x674 $x171))))))))))))))))))))))))))))))))))
(check-sat)
