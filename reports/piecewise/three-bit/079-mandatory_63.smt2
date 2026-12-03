; benchmark generated from python API
(set-info :status unknown)
(declare-fun unique_2 () Int)
(declare-fun unique_1 () Int)
(declare-fun unique_0 () Int)
(assert
 (let (($x856 (or (and (distinct unique_0 (- 7)) true) (and (distinct unique_1 16) true) (and (distinct unique_2 1) true))))
(let ((?x1254 (* 15 unique_2)))
(let (($x232 (= (+ (+ (+ 0 (* 1 unique_0)) (* 51495 unique_1)) ?x1254) 823928)))
(let ((?x492 (* 7 unique_2)))
(let (($x579 (= (+ (+ (+ 0 (* 1 unique_0)) (* 15 unique_1)) ?x492) 240)))
(let (($x63 (= (+ (+ (+ 0 (* 1 unique_0)) (* 7 unique_1)) ?x492) 112)))
(and (and $x63 $x579 $x232) $x856))))))))
(check-sat)
