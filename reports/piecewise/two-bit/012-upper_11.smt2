; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x347 (ubv_to_int (bvxor ((_ int_to_bv 2) index_0) ((_ int_to_bv 2) index_1)))))
(let ((?x106 (mod index_1 4)))
(let ((?x989 (* (- 1) ?x106)))
(let ((?x430 (* 8 index_0)))
(let ((?x173 (+ ?x430 index_1 ?x989 ?x347)))
(let ((?x1556 (+ (+ 0 (* (* 1 1) (- 2))) (* (* 1 index_0) 8))))
(let (($x1119 (= ?x106 3)))
(let (($x1223 (= (mod index_0 4) 2)))
(let (($x758 (and (and (>= index_0 0) (< index_0 param_N)) (and (>= index_1 0) (> 8 index_1)))))
(and $x758 true $x1223 $x1119 (and (distinct (+ ?x1556 (* (* 1 index_1) 1)) ?x173) true))))))))))))
(check-sat)
