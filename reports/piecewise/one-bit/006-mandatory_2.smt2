; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x1361 (or (and (distinct unique_0 1) true) (and (distinct unique_1 4) true) (and (distinct unique_2 1) true))))
(let ((?x1708 (* 2 unique_2)))
(let (($x748 (= (+ (+ (+ 0 (* 1 unique_0)) (* 17891 unique_1)) ?x1708) 71567)))
(let ((?x989 (* 0 unique_2)))
(let (($x726 (= (+ (+ (+ 0 (* 1 unique_0)) (* 3 unique_1)) ?x989) 13)))
(let (($x84 (= (+ (+ (+ 0 (* 1 unique_0)) (* 1 unique_1)) ?x989) 5)))
(and (and $x84 $x726 $x748) $x1361))))))))
(check-sat)
