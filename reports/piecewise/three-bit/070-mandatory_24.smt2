; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x1794 (or (and (distinct unique_0 3) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x387 (* 8 unique_2)))
(let ((?x40 (* 11 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1267 (+ ?x628 ?x40)))
(let (($x130 (and (= (+ (+ ?x628 (* 3 unique_1)) (* 0 unique_2)) 51) (= (+ ?x1267 (* 0 unique_2)) 179) (= (+ ?x1267 ?x387) 187))))
(and $x130 $x1794))))))))
(check-sat)
