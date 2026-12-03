; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x265 (or (and (distinct unique_0 (- 2)) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x877 (* 6 unique_2)))
(let (($x232 (= (+ (+ (+ 0 (* 1 unique_0)) (* 67630 unique_1)) ?x877) 541044)))
(let ((?x27 (* 2 unique_2)))
(let (($x1555 (= (+ (+ (+ 0 (* 1 unique_0)) (* 6 unique_1)) ?x27) 48)))
(let (($x84 (= (+ (+ (+ 0 (* 1 unique_0)) (* 2 unique_1)) ?x27) 16)))
(and (and $x84 $x1555 $x232) $x265))))))))
(check-sat)
