; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x1579 (ubv_to_int (bvxor ((_ int_to_bv 3) index_0) ((_ int_to_bv 3) index_1)))))
(let ((?x293 (mod index_1 8)))
(let ((?x625 (* (- 1) ?x293)))
(let ((?x1605 (* 16 index_0)))
(let ((?x84 (+ ?x1605 index_1 ?x625 ?x1579)))
(let ((?x1799 (+ (+ 0 (* (* 1 1) (- 3))) (* (* 1 index_0) 16))))
(let (($x1026 (= ?x293 5)))
(let (($x315 (= (mod index_0 8) 7)))
(let (($x299 (and (and (>= index_0 0) (< index_0 param_N)) (and (>= index_1 0) (> 16 index_1)))))
(and $x299 true $x315 $x1026 (and (distinct (+ ?x1799 (* (* 1 index_1) 1)) ?x84) true))))))))))))
(check-sat)
