; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x167 (or (and (distinct unique_0 0) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x84 (* 4 unique_2)))
(let ((?x502 (+ 0 (* 1 unique_0))))
(let ((?x175 (+ ?x502 (* 0 unique_1))))
(let (($x824 (and (= (+ ?x175 (* 0 unique_2)) 0) (= (+ (+ ?x502 (* 4 unique_1)) (* 0 unique_2)) 32) (= (+ ?x175 ?x84) 4))))
(and $x824 $x167)))))))
(check-sat)
