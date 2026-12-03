; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x1744 (or (and (distinct unique_0 (- 1)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x81 (* 9 unique_2)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1267 (+ ?x628 (* 1 unique_1))))
(let (($x917 (and (= (+ ?x1267 (* 1 unique_2)) 16) (= (+ (+ ?x628 (* 9 unique_1)) (* 1 unique_2)) 144) (= (+ ?x1267 ?x81) 24))))
(and $x917 $x1744)))))))
(check-sat)
