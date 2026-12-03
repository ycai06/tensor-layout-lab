; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x99 (or (and (distinct unique_0 6) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x130 (* 8 unique_2)))
(let ((?x195 (* 6 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1562 (+ ?x628 ?x195)))
(let (($x579 (and (= (+ ?x1562 (* 0 unique_2)) 102) (= (+ (+ ?x628 (* 14 unique_1)) (* 0 unique_2)) 230) (= (+ ?x1562 ?x130) 110))))
(and $x579 $x99))))))))
(check-sat)
