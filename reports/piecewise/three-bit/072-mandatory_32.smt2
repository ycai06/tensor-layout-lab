; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x295 (or (and (distinct unique_0 4) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x1556 (* 8 unique_2)))
(let ((?x1046 (* 4 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1022 (+ ?x628 ?x1046)))
(let (($x88 (and (= (+ ?x1022 (* 0 unique_2)) 68) (= (+ (+ ?x628 (* 12 unique_1)) (* 0 unique_2)) 196) (= (+ ?x1022 ?x1556) 76))))
(and $x88 $x295))))))))
(check-sat)
