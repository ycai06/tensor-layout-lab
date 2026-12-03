; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x63 (or (and (distinct unique_0 0) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x658 (* 8 unique_2)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x854 (+ ?x628 (* 0 unique_1))))
(let (($x502 (and (= (+ ?x854 (* 0 unique_2)) 0) (= (+ (+ ?x628 (* 8 unique_1)) (* 0 unique_2)) 128) (= (+ ?x854 ?x658) 8))))
(and $x502 $x63)))))))
(check-sat)
