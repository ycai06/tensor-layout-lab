; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let ((?x628 (div index_0 2)))
(let ((?x117 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) 0))))
(let (($x168 (or (and (distinct ?x117 ?x628) true))))
(let (($x83 (and (and (>= index_0 0) (> 6 index_0)))))
(and $x83 true $x168))))))
(check-sat)
