; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let (($x39 (= (mod index_0 2) 1)))
(let (($x12 (and (and (>= index_0 0) (> 4 index_0)))))
(and $x12 true $x39 (and (distinct 0 0) true)))))
(check-sat)
