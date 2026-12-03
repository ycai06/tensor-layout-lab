; benchmark generated from python API
(set-info :status unknown)
(declare-fun placement_0 () Int)
(declare-fun placement_1 () Int)
(assert
 (let (($x10 (<= placement_0 1)))
 (let (($x8 (>= placement_0 0)))
 (and $x8 $x10))))
(assert
 (let (($x13 (<= placement_1 1)))
 (let (($x12 (>= placement_1 0)))
 (and $x12 $x13))))
(assert
 (let (($x30 (= placement_1 0)))
 (let ((?x31 (ite $x30 (- 1) placement_1)))
 (let (($x27 (= placement_0 0)))
 (let ((?x29 (ite $x27 (- 1) placement_0)))
 (and (distinct ?x29 ?x31) true))))))
(assert
 (let ((?x47 (+ (ite (and (distinct placement_0 0) true) 1 0) (ite (and (distinct placement_1 0) true) 1 0))))
(let ((?x42 (+ (ite (or (= placement_0 1)) 3 0) (ite (or (= placement_1 1)) 1 0))))
(let (($x88 (= ?x42 1)))
(let (($x34 (= placement_1 1)))
(let (($x33 (= placement_0 1)))
(let (($x35 (or $x33 $x34)))
(let ((?x36 (ite $x35 1 0)))
(let (($x86 (= ?x36 1)))
(or (and (< ?x36 1)) (and $x86 (< ?x42 1)) (and $x86 $x88 (< ?x47 1))))))))))))
(check-sat)
