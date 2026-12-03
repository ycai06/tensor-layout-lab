; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x1119 (or (and (distinct unique_0 3) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x635 (* 4 unique_2)))
(let (($x38 (= (+ (+ (+ 0 (* 1 unique_0)) (* 30315 unique_1)) ?x635) 242527)))
(let ((?x843 (* 0 unique_2)))
(let (($x1708 (= (+ (+ (+ 0 (* 1 unique_0)) (* 7 unique_1)) ?x843) 59)))
(let (($x149 (= (+ (+ (+ 0 (* 1 unique_0)) (* 3 unique_1)) ?x843) 27)))
(and (and $x149 $x1708 $x38) $x1119))))))))
(check-sat)
