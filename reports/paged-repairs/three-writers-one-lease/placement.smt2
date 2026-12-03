; benchmark generated from python API
(set-info :status unknown)
(declare-fun placement_0 () Int)
(declare-fun placement_1 () Int)
(declare-fun placement_2 () Int)
(assert
 (let (($x10 (<= placement_0 1)))
 (let (($x8 (>= placement_0 0)))
 (and $x8 $x10))))
(assert
 (let (($x13 (<= placement_1 1)))
 (let (($x12 (>= placement_1 0)))
 (and $x12 $x13))))
(assert
 (let (($x60 (<= placement_2 1)))
 (let (($x49 (>= placement_2 0)))
 (and $x49 $x60))))
(assert
 (let ((?x182 (ite (= placement_1 0) (- 2) placement_1)))
 (let ((?x24 (ite (= placement_0 0) (- 2) placement_0)))
 (and (distinct ?x24 ?x182) true))))
(assert
 (let ((?x59 (ite (= placement_2 0) (- 2) placement_2)))
 (let ((?x24 (ite (= placement_0 0) (- 2) placement_0)))
 (and (distinct ?x24 ?x59) true))))
(assert
 (let ((?x59 (ite (= placement_2 0) (- 2) placement_2)))
(let ((?x182 (ite (= placement_1 0) (- 2) placement_1)))
(and (distinct ?x182 ?x59) true))))
(check-sat)
