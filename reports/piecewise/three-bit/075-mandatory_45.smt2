; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 5)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x88 (* 13 unique_2)))
(let ((?x97 (* 5 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x2026 (+ ?x628 ?x97)))
(let (($x1267 (and (= (+ ?x2026 (* 5 unique_2)) 80) (= (+ (+ ?x628 (* 13 unique_1)) (* 5 unique_2)) 208) (= (+ ?x2026 ?x88) 88))))
(and $x1267 $x856))))))))
(check-sat)
