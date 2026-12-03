; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (let ((?x21 (+ 255 param_N)))
(let ((?x113 (div (ite (<= param_N (- 255)) (+ (- 255) (* (- 1) param_N)) ?x21) 256)))
(let ((?x114 (* (- 1) ?x113)))
(let ((?x115 (ite (<= (- 255) param_N) ?x113 ?x114)))
(let ((?x22 (div ?x21 256)))
(or (and (distinct ?x22 ?x115) true) (and (distinct 256 256) true))))))))
(check-sat)
