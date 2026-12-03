; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (let ((?x359 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) (- 1)))))
(let ((?x258 (* (- 2) index_1)))
(let ((?x22 (* 91 index_0)))
(let ((?x180 (+ 17 ?x22 ?x258)))
(let ((?x150 (+ (+ 0 (* (* 1 1) 17)) (* (* 1 index_0) 0))))
(let (($x588 (or (and (distinct (+ ?x150 (* (* 1 index_1) (- 2))) ?x180) true) (and (distinct (+ ?x359 (* (* 1 index_1) 0)) 0) true))))
(let (($x599 (and (and (>= index_0 0) (> 1 index_0)) (and (>= index_1 0) (> 8 index_1)))))
(and $x599 true $x588)))))))))
(check-sat)
