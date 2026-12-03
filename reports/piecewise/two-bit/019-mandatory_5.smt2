; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x265 (or (and (distinct unique_0 (- 1)) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x125 (* 5 unique_2)))
(let ((?x219 (* 5 unique_1)))
(let ((?x502 (+ 0 (* 1 unique_0))))
(let ((?x1577 (+ ?x502 ?x219)))
(let (($x179 (and (= (+ (+ ?x502 (* 1 unique_1)) (* 1 unique_2)) 8) (= (+ ?x1577 (* 1 unique_2)) 40) (= (+ ?x1577 ?x125) 44))))
(and $x179 $x265))))))))
(check-sat)
