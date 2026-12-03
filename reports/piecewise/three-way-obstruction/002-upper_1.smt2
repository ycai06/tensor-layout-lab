; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let ((?x225 (div index_0 2)))
(let ((?x1794 (* 2 ?x225)))
(let ((?x1598 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) 0))))
(let (($x87 (= (mod index_0 3) 1)))
(let (($x319 (not (<= 3 index_0))))
(let (($x798 (and (and (>= index_0 0) (> 4 index_0)))))
(and $x798 $x319 $x87 (and (distinct ?x1598 ?x1794) true)))))))))
(check-sat)
