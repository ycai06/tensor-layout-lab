; benchmark generated from python API
(set-info :status unknown)
(declare-fun index_0 () Int)
(assert
 (let ((?x1794 (* 2 (div index_0 2))))
(let ((?x727 (+ (+ 0 (* (* 1 1) 0)) (* (* 1 index_0) 1))))
(let (($x1711 (= (mod index_0 3) 0)))
(let (($x319 (not (<= 3 index_0))))
(let (($x798 (and (and (>= index_0 0) (> 4 index_0)))))
(and $x798 $x319 $x1711 (and (distinct ?x727 ?x1794) true))))))))
(check-sat)
