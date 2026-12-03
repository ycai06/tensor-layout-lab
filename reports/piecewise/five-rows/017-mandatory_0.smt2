; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x1507 (or (and (distinct unique_0 0) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x229 (* 4 unique_2)))
(let ((?x945 (* 4 unique_1)))
(let ((?x826 (+ 0 (* 1 unique_0))))
(let ((?x1404 (+ ?x826 ?x945)))
(let (($x1556 (and (= (+ (+ ?x826 (* 0 unique_1)) (* 0 unique_2)) 0) (= (+ ?x1404 (* 0 unique_2)) 32) (= (+ ?x1404 ?x229) 36))))
(and $x1556 $x1507))))))))
(check-sat)
