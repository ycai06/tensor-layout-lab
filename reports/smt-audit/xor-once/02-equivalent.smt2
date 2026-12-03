; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (let ((?x41 (* 16 index_0)))
(let ((?x109 (+ ?x41 index_1)))
(let ((?x16 (ubv_to_int (bvxor ((_ int_to_bv 3) index_0) ((_ int_to_bv 3) index_1)))))
(let ((?x170 (* (- 1) (mod index_1 8))))
(let ((?x45 (+ ?x41 index_1 ?x170 ?x16)))
(let (($x456 (or (and (distinct true true) true) (and true true (or false (and (distinct ?x45 ?x109) true))))))
(let (($x118 (and (and (>= index_0 0) (> 7 index_0)) (and (>= index_1 0) (> 16 index_1)))))
(and $x118 $x456)))))))))
(check-sat)
