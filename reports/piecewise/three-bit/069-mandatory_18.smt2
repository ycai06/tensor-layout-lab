; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 2)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x1556 (* 10 unique_2)))
(let ((?x1742 (* 2 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x88 (+ ?x628 ?x1742)))
(let (($x463 (and (= (+ ?x88 (* 2 unique_2)) 32) (= (+ (+ ?x628 (* 10 unique_1)) (* 2 unique_2)) 160) (= (+ ?x88 ?x1556) 40))))
(and $x463 $x856))))))))
(check-sat)
