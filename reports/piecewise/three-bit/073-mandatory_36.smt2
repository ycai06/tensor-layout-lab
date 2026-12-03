; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 4)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x130 (* 12 unique_2)))
(let ((?x1046 (* 4 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1022 (+ ?x628 ?x1046)))
(let (($x579 (and (= (+ ?x1022 (* 4 unique_2)) 64) (= (+ (+ ?x628 (* 12 unique_1)) (* 4 unique_2)) 192) (= (+ ?x1022 ?x130) 72))))
(and $x579 $x856))))))))
(check-sat)
