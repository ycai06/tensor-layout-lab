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
 (let (($x627 (or (>= (- issued0 0) 0) (>= (- issued0 0) (- 11 consumed0)))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 $x627))))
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
 (let (($x615 (or (>= (- issued1 published0) 0) (>= (- issued1 published0) (- 11 consumed1)))))
 (let (($x764 (> consumed1 consumed0)))
 (=> $x764 $x615))))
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
 (let (($x1000 (or (>= (- issued2 published1) 0) (>= (- issued2 published1) (- 11 consumed2)))))
 (let (($x877 (> consumed2 consumed1)))
 (=> $x877 $x1000))))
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
 (let (($x1312 (or (>= (- issued3 published2) 0) (>= (- issued3 published2) (- 11 consumed3)))))
 (let (($x1295 (> consumed3 consumed2)))
 (=> $x1295 $x1312))))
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
 (let (($x1298 (or (>= (- issued4 published3) 0) (>= (- issued4 published3) (- 11 consumed4)))))
 (let (($x430 (> consumed4 consumed3)))
 (=> $x430 $x1298))))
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
 (let (($x1208 (or (>= (- issued5 published4) 0) (>= (- issued5 published4) (- 11 consumed5)))))
 (let (($x226 (> consumed5 consumed4)))
 (=> $x226 $x1208))))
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
 (let (($x1157 (or (>= (- issued6 published5) 0) (>= (- issued6 published5) (- 11 consumed6)))))
 (let (($x546 (> consumed6 consumed5)))
 (=> $x546 $x1157))))
(assert
 (= consumed6 11))
(check-sat)
