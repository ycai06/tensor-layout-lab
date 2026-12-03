; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 6)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x1556 (* 14 unique_2)))
(let ((?x195 (* 6 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1562 (+ ?x628 ?x195)))
(let (($x142 (and (= (+ ?x1562 (* 6 unique_2)) 96) (= (+ (+ ?x628 (* 14 unique_1)) (* 6 unique_2)) 224) (= (+ ?x1562 ?x1556) 104))))
(and $x142 $x856))))))))
(check-sat)
