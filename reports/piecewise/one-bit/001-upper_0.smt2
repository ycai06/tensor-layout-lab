; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x102 (ubv_to_int (bvxor ((_ int_to_bv 1) index_0) ((_ int_to_bv 1) index_1)))))
(let ((?x1725 (mod index_1 2)))
(let ((?x1647 (* (- 1) ?x1725)))
(let ((?x1235 (* 4 index_0)))
(let ((?x641 (+ ?x1235 index_1 ?x1647 ?x102)))
(let ((?x1708 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) 4))))
(let (($x136 (= ?x1725 0)))
(let (($x714 (= (mod index_0 2) 0)))
(let (($x293 (and (and (>= index_0 0) (< index_0 param_N)) (and (>= index_1 0) (> 4 index_1)))))
(and $x293 true $x714 $x136 (and (distinct (+ ?x1708 (* (* 1 index_1) 1)) ?x641) true))))))))))))
(check-sat)
