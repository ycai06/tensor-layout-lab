; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let ((?x191 (+ 0 (* (* 1 1) 0))))
(let ((?x477 (* 1 index_0)))
(let ((?x81 (* ?x477 0)))
(let (($x150 (or (and (distinct (+ ?x191 ?x81) (div index_0 2)) true) (and (distinct (+ (+ 0 (* (* 1 1) 1)) ?x81) 0) true) (and (distinct (+ ?x191 (* ?x477 1)) 0) true))))
(let (($x83 (and (and (>= index_0 0) (> 6 index_0)))))
(and $x83 true $x150)))))))
(check-sat)
