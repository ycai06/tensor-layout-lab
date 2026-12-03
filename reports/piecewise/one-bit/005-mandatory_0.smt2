; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x242 (or (and (distinct unique_0 0) true) (and (distinct unique_1 4) true) (and (distinct unique_2 1) true))))
(let ((?x1708 (* 2 unique_2)))
(let ((?x1645 (* 2 unique_1)))
(let ((?x194 (+ 0 (* 1 unique_0))))
(let ((?x877 (+ ?x194 ?x1645)))
(let (($x1435 (and (= (+ (+ ?x194 (* 0 unique_1)) (* 0 unique_2)) 0) (= (+ ?x877 (* 0 unique_2)) 8) (= (+ ?x877 ?x1708) 10))))
(and $x1435 $x242))))))))
(check-sat)
