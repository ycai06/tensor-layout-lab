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
(declare-fun issued6 () Int)
(declare-fun consumed6 () Int)
(declare-fun published6 () Int)
(declare-fun issued7 () Int)
(declare-fun consumed7 () Int)
(declare-fun published7 () Int)
(declare-fun issued8 () Int)
(declare-fun consumed8 () Int)
(declare-fun published8 () Int)
(declare-fun issued9 () Int)
(declare-fun consumed9 () Int)
(declare-fun published9 () Int)
(assert
 (>= issued0 0))
(assert
 (<= issued0 11))
(assert
 (<= issued0 3))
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
 (let (($x106 (>= ?x1155 (- 11 consumed0))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 (or (>= ?x1155 2) $x106))))))
(assert
 (>= issued1 issued0))
(assert
 (<= issued1 11))
(assert
 (<= issued1 (+ consumed0 3)))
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
 (let (($x562 (>= ?x691 (- 11 consumed1))))
 (let (($x764 (> consumed1 consumed0)))
 (=> $x764 (or (>= ?x691 2) $x562))))))
(assert
 (>= issued2 issued1))
(assert
 (<= issued2 11))
(assert
 (<= issued2 (+ consumed1 3)))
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
 (let (($x1255 (>= ?x765 (- 11 consumed2))))
 (let (($x877 (> consumed2 consumed1)))
 (=> $x877 (or (>= ?x765 2) $x1255))))))
(assert
 (>= issued3 issued2))
(assert
 (<= issued3 11))
(assert
 (<= issued3 (+ consumed2 3)))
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
 (let (($x666 (>= ?x1313 (- 11 consumed3))))
 (let (($x1295 (> consumed3 consumed2)))
 (=> $x1295 (or (>= ?x1313 2) $x666))))))
(assert
 (>= issued4 issued3))
(assert
 (<= issued4 11))
(assert
 (<= issued4 (+ consumed3 3)))
(assert
 (>= consumed4 consumed3))
(assert
 (<= consumed4 published3))
(assert
 (>= published4 published3))
(assert
 (<= published4 issued4))
(assert
 (let ((?x981 (- issued4 published3)))
 (let (($x200 (>= ?x981 (- 11 consumed4))))
 (let (($x430 (> consumed4 consumed3)))
 (=> $x430 (or (>= ?x981 2) $x200))))))
(assert
 (>= issued5 issued4))
(assert
 (<= issued5 11))
(assert
 (<= issued5 (+ consumed4 3)))
(assert
 (>= consumed5 consumed4))
(assert
 (<= consumed5 published4))
(assert
 (>= published5 published4))
(assert
 (<= published5 issued5))
(assert
 (let ((?x332 (- issued5 published4)))
 (let (($x242 (>= ?x332 (- 11 consumed5))))
 (let (($x226 (> consumed5 consumed4)))
 (=> $x226 (or (>= ?x332 2) $x242))))))
(assert
 (>= issued6 issued5))
(assert
 (<= issued6 11))
(assert
 (<= issued6 (+ consumed5 3)))
(assert
 (>= consumed6 consumed5))
(assert
 (<= consumed6 published5))
(assert
 (>= published6 published5))
(assert
 (<= published6 issued6))
(assert
 (let ((?x60 (- issued6 published5)))
 (let (($x674 (>= ?x60 (- 11 consumed6))))
 (let (($x546 (> consumed6 consumed5)))
 (=> $x546 (or (>= ?x60 2) $x674))))))
(assert
 (>= issued7 issued6))
(assert
 (<= issued7 11))
(assert
 (<= issued7 (+ consumed6 3)))
(assert
 (>= consumed7 consumed6))
(assert
 (<= consumed7 published6))
(assert
 (>= published7 published6))
(assert
 (<= published7 issued7))
(assert
 (let (($x862 (or (>= (- issued7 published6) 2) (>= (- issued7 published6) (- 11 consumed7)))))
 (=> (> consumed7 consumed6) $x862)))
(assert
 (>= issued8 issued7))
(assert
 (<= issued8 11))
(assert
 (<= issued8 (+ consumed7 3)))
(assert
 (>= consumed8 consumed7))
(assert
 (<= consumed8 published7))
(assert
 (>= published8 published7))
(assert
 (<= published8 issued8))
(assert
 (let (($x856 (or (>= (- issued8 published7) 2) (>= (- issued8 published7) (- 11 consumed8)))))
 (=> (> consumed8 consumed7) $x856)))
(assert
 (>= issued9 issued8))
(assert
 (<= issued9 11))
(assert
 (<= issued9 (+ consumed8 3)))
(assert
 (>= consumed9 consumed8))
(assert
 (<= consumed9 published8))
(assert
 (>= published9 published8))
(assert
 (<= published9 issued9))
(assert
 (let (($x1069 (or (>= (- issued9 published8) 2) (>= (- issued9 published8) (- 11 consumed9)))))
 (=> (> consumed9 consumed8) $x1069)))
(assert
 (= consumed9 11))
(check-sat)
