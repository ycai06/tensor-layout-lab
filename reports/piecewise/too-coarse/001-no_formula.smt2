; benchmark generated from python API
(set-info :status unknown)
(declare-fun c_2 () Int)
(declare-fun c_1 () Int)
(declare-fun c_0 () Int)
(assert
 (let (($x130 (= (+ (+ (+ 0 (* 1 c_0)) (* 18734 c_1)) (* 0 c_2)) 149874)))
(let (($x910 (= (+ (+ (+ 0 (* 1 c_0)) (* 0 c_1)) (* 4 c_2)) 4)))
(let (($x1255 (= (+ (+ (+ 0 (* 1 c_0)) (* 2 c_1)) (* 2 c_2)) 16)))
(let (($x1711 (= (+ (+ (+ 0 (* 1 c_0)) (* 0 c_1)) (* 0 c_2)) 0)))
(and $x1711 $x1255 $x910 $x130))))))
(check-sat)
