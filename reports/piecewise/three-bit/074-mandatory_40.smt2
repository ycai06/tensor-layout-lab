; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x477 (or (and (distinct unique_0 5) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x68 (* 8 unique_2)))
(let ((?x97 (* 5 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x2026 (+ ?x628 ?x97)))
(let (($x114 (and (= (+ ?x2026 (* 0 unique_2)) 85) (= (+ (+ ?x628 (* 13 unique_1)) (* 0 unique_2)) 213) (= (+ ?x2026 ?x68) 93))))
(and $x114 $x477))))))))
(check-sat)
