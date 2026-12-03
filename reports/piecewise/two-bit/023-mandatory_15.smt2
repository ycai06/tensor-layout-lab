; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x532 (or (and (distinct unique_0 (- 3)) true) (and (distinct unique_1 8) true) (and (distinct unique_2 1) true))))
(let ((?x167 (* 7 unique_2)))
(let (($x852 (= (+ (+ (+ 0 (* 1 unique_0)) (* 30315 unique_1)) ?x167) 242524)))
(let ((?x776 (* 3 unique_2)))
(let (($x1223 (= (+ (+ (+ 0 (* 1 unique_0)) (* 7 unique_1)) ?x776) 56)))
(let (($x1675 (= (+ (+ (+ 0 (* 1 unique_0)) (* 3 unique_1)) ?x776) 24)))
(and (and $x1675 $x1223 $x852) $x532))))))))
(check-sat)
