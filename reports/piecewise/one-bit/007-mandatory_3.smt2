; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x256 (or (and (distinct unique_0 (- 1)) true) (and (distinct unique_1 4) true) (and (distinct unique_2 1) true))))
(let ((?x36 (* 3 unique_2)))
(let (($x255 (= (+ (+ (+ 0 (* 1 unique_0)) (* 17891 unique_1)) ?x36) 71566)))
(let ((?x135 (* 1 unique_2)))
(let (($x1711 (= (+ (+ (+ 0 (* 1 unique_0)) (* 3 unique_1)) ?x135) 12)))
(let (($x1556 (= (+ (+ (+ 0 (* 1 unique_0)) (* 1 unique_1)) ?x135) 4)))
(and (and $x1556 $x1711 $x255) $x256))))))))
(check-sat)
