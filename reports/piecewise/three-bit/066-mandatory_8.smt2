; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x463 (or (and (distinct unique_0 1) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x658 (* 8 unique_2)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1267 (+ ?x628 (* 1 unique_1))))
(let (($x136 (and (= (+ ?x1267 (* 0 unique_2)) 17) (= (+ (+ ?x628 (* 9 unique_1)) (* 0 unique_2)) 145) (= (+ ?x1267 ?x658) 25))))
(and $x136 $x463)))))))
(check-sat)
