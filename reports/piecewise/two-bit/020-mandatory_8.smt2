; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x21 (or (and (distinct unique_0 2) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x167 (* 4 unique_2)))
(let (($x281 (= (+ (+ (+ 0 (* 1 unique_0)) (* 54022 unique_1)) ?x167) 432182)))
(let ((?x843 (* 0 unique_2)))
(let (($x1675 (= (+ (+ (+ 0 (* 1 unique_0)) (* 6 unique_1)) ?x843) 50)))
(let (($x295 (= (+ (+ (+ 0 (* 1 unique_0)) (* 2 unique_1)) ?x843) 18)))
(and (and $x295 $x1675 $x281) $x21))))))))
(check-sat)
