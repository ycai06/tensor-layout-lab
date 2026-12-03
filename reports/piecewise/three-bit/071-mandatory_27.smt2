; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 3)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x68 (* 11 unique_2)))
(let ((?x40 (* 11 unique_1)))
(let ((?x628 (+ 0 (* 1 unique_0))))
(let ((?x1267 (+ ?x628 ?x40)))
(let (($x114 (and (= (+ (+ ?x628 (* 3 unique_1)) (* 3 unique_2)) 48) (= (+ ?x1267 (* 3 unique_2)) 176) (= (+ ?x1267 ?x68) 184))))
(and $x114 $x856))))))))
(check-sat)
