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
(declare-fun issued3 () Int)
(declare-fun consumed3 () Int)
(declare-fun published3 () Int)
(declare-fun issued4 () Int)
(declare-fun consumed4 () Int)
(declare-fun published4 () Int)
(declare-fun issued5 () Int)
(declare-fun consumed5 () Int)
(declare-fun published5 () Int)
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
 (let ((?x1155 (- issued0 0)))
 (let (($x197 (>= ?x1155 (- 8 consumed0))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 (or (>= ?x1155 3) $x197))))))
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
 (let ((?x691 (- issued1 published0)))
 (let (($x1015 (>= ?x691 (- 8 consumed1))))
 (let (($x764 (> consumed1 consumed0)))
 (=> $x764 (or (>= ?x691 3) $x1015))))))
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
 (let ((?x765 (- issued2 published1)))
 (let (($x871 (>= ?x765 (- 8 consumed2))))
 (let (($x877 (> consumed2 consumed1)))
 (=> $x877 (or (>= ?x765 3) $x871))))))
(assert
 (>= issued3 issued2))
(assert
 (<= issued3 8))
(assert
 (<= issued3 (+ consumed2 4)))
(assert
 (>= consumed3 consumed2))
(assert
 (<= consumed3 published2))
(assert
 (>= published3 published2))
(assert
 (<= published3 issued3))
(assert
 (let ((?x1313 (- issued3 published2)))
 (let (($x340 (>= ?x1313 (- 8 consumed3))))
 (let (($x1295 (> consumed3 consumed2)))
 (=> $x1295 (or (>= ?x1313 3) $x340))))))
(assert
 (>= issued4 issued3))
(assert
 (<= issued4 8))
(assert
 (<= issued4 (+ consumed3 4)))
(assert
 (>= consumed4 consumed3))
(assert
 (<= consumed4 published3))
(assert
 (>= published4 published3))
(assert
 (<= published4 issued4))
(assert
 (let (($x679 (or (>= (- issued4 published3) 3) (>= (- issued4 published3) (- 8 consumed4)))))
 (=> (> consumed4 consumed3) $x679)))
(assert
 (>= issued5 issued4))
(assert
 (<= issued5 8))
(assert
 (<= issued5 (+ consumed4 4)))
(assert
 (>= consumed5 consumed4))
(assert
 (<= consumed5 published4))
(assert
 (>= published5 published4))
(assert
 (<= published5 issued5))
(assert
 (let (($x802 (or (>= (- issued5 published4) 3) (>= (- issued5 published4) (- 8 consumed5)))))
 (=> (> consumed5 consumed4) $x802)))
(assert
 (= consumed5 8))
(check-sat)
