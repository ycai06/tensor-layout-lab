; benchmark generated from python API
(set-info :status unknown)
(declare-fun issued0 () Int)
(declare-fun consumed0 () Int)
(declare-fun published0 () Int)
(declare-fun issued1 () Int)
(declare-fun consumed1 () Int)
(declare-fun published1 () Int)
(declare-fun issued2 () Int)
(declare-fun consumed2 () Int)
(declare-fun published2 () Int)
(assert
 (>= issued0 0))
(assert
 (<= issued0 8))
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
 (let (($x1049 (or (>= (- issued0 0) 0) (>= (- issued0 0) (- 8 consumed0)))))
 (=> (> consumed0 0) $x1049)))
(assert
 (>= issued1 issued0))
(assert
 (<= issued1 8))
(assert
 (<= issued1 (+ consumed0 4)))
(assert
 (>= consumed1 consumed0))
(assert
 (<= consumed1 published0))
(assert
 (>= published1 published0))
(assert
 (<= published1 issued1))
(assert
 (let (($x1342 (or (>= (- issued1 published0) 0) (>= (- issued1 published0) (- 8 consumed1)))))
 (=> (> consumed1 consumed0) $x1342)))
(assert
 (>= issued2 issued1))
(assert
 (<= issued2 8))
(assert
 (<= issued2 (+ consumed1 4)))
(assert
 (>= consumed2 consumed1))
(assert
 (<= consumed2 published1))
(assert
 (>= published2 published1))
(assert
 (<= published2 issued2))
(assert
 (let (($x136 (or (>= (- issued2 published1) 0) (>= (- issued2 published1) (- 8 consumed2)))))
 (=> (> consumed2 consumed1) $x136)))
(assert
 (= consumed2 8))
(check-sat)
