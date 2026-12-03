; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x731 (or (and (distinct unique_0 7) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x562 (* 8 unique_2)))
(let (($x363 (= (+ (+ (+ 0 (* 1 unique_0)) (* 51495 unique_1)) ?x562) 823935)))
(let ((?x702 (* 0 unique_2)))
(let (($x874 (= (+ (+ (+ 0 (* 1 unique_0)) (* 15 unique_1)) ?x702) 247)))
(let (($x401 (= (+ (+ (+ 0 (* 1 unique_0)) (* 7 unique_1)) ?x702) 119)))
(and (and $x401 $x874 $x363) $x731))))))))
(check-sat)
