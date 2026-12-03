; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_R () Int)
(declare-fun param_W () Int)
(assert
 (>= param_R 1))
(assert
 (<= param_R 2147483647))
(assert
 (>= param_W 1))
(assert
 (<= param_W 2147483647))
(assert
 (let ((?x13 (* param_R param_W)))
 (> 2147483393 ?x13)))
(assert
 (let ((?x111 (+ (- 1) param_W)))
(let ((?x248 (div (ite (<= param_W 1) (+ 1 (* (- 1) param_W)) ?x111) 32)))
(let ((?x249 (* (- 1) ?x248)))
(let ((?x250 (ite (<= 1 param_W) ?x248 ?x249)))
(let ((?x217 (+ 1 ?x250)))
(let ((?x38 (div (+ 31 param_W) 32)))
(let ((?x24 (+ 3 param_R)))
(let ((?x226 (div (ite (<= param_R (- 3)) (+ (- 3) (* (- 1) param_R)) ?x24) 4)))
(let ((?x227 (* (- 1) ?x226)))
(let ((?x228 (ite (<= (- 3) param_R) ?x226 ?x227)))
(let ((?x32 (div ?x24 4)))
(or (and (distinct ?x32 ?x228) true) (and (distinct 128 128) true) (and (distinct ?x38 ?x217) true))))))))))))))
(check-sat)
