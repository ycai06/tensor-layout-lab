; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x29 (ubv_to_int (bvxor ((_ int_to_bv 2) index_0) ((_ int_to_bv 2) index_1)))))
(let ((?x101 (* (- 1) (mod index_1 4))))
(let ((?x165 (* 8 index_0)))
(let ((?x257 (+ ?x165 index_1 ?x101 ?x29)))
(let ((?x438 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) 8))))
(let (($x219 (or (and (distinct (+ ?x438 (* (* 1 index_1) 1)) ?x257) true))))
(let ((?x619 (mod index_0 4)))
(let (($x430 (= 0 ?x619)))
(let (($x352 (and (and (>= index_0 0) (< index_0 param_N)) (and (>= index_1 0) (> 8 index_1)))))
(and $x352 $x430 $x219)))))))))))
(check-sat)
