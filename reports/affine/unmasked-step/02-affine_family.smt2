; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let ((?x191 (+ 0 (* (* 1 1) 0))))
(let ((?x628 (div index_0 2)))
(let (($x108 (or (and (distinct (+ ?x191 (* (* 1 index_0) 0)) ?x628) true) (and (distinct (+ ?x191 (* (* 1 index_0) 1)) 0) true))))
(let (($x83 (and (and (>= index_0 0) (> 6 index_0)))))
(and $x83 true $x108))))))
(check-sat)
