; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (let ((?x13 (+ 255 param_N)))
(let ((?x71 (div (ite (<= param_N (- 255)) (+ (- 255) (* (- 1) param_N)) ?x13) 256)))
(let ((?x136 (* (- 1) ?x71)))
(let ((?x190 (ite (<= (- 255) param_N) ?x71 ?x136)))
(let ((?x14 (div ?x13 256)))
(or (and (distinct ?x14 ?x190) true) (and (distinct 256 256) true))))))))
(check-sat)
