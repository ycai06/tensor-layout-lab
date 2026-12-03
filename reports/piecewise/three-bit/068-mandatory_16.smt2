; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x68 (or (and (distinct unique_0 2) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x63 (* 8 unique_2)))
(let ((?x1742 (* 2 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x88 (+ ?x628 ?x1742)))
(let (($x631 (and (= (+ ?x88 (* 0 unique_2)) 34) (= (+ (+ ?x628 (* 10 unique_1)) (* 0 unique_2)) 162) (= (+ ?x88 ?x63) 42))))
(and $x631 $x68))))))))
(check-sat)
