; benchmark generated from python API
(set-info :status unknown)
(declare-fun issued0 () Int)
(declare-fun consumed0 () Int)
(declare-fun published0 () Int)
(assert
 (>= issued0 0))
(assert
 (<= issued0 2))
(assert
 (<= issued0 4))
(assert
 (>= consumed0 0))
(assert
 (<= consumed0 0))
(assert
 (>= published0 0))
(assert
 (<= published0 issued0))
(assert
 (let (($x155 (or (>= (- issued0 0) 4) (>= (- issued0 0) (- 2 consumed0)))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 $x155))))
(assert
 (= consumed0 2))
(check-sat)
