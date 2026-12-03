; benchmark generated from python API
(set-info :status unknown)
(declare-fun alternative_0_1 () Int)
(declare-fun alternative_0_0 () Int)
(assert
 (let (($x213 (= (+ (+ 0 (* 1 alternative_0_0)) (* 2 alternative_0_1)) 2)))
(let (($x619 (= (+ (+ 0 (* 1 alternative_0_0)) (* 1 alternative_0_1)) 0)))
(let (($x1564 (= (+ (+ 0 (* 1 alternative_0_0)) (* 0 alternative_0_1)) 0)))
(and (or (and $x1564)) (or (and $x619)) (or (and $x213)))))))
(check-sat)
