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
 (<= issued0 16))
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
 (let (($x754 (or (>= (- issued0 0) 0) (>= (- issued0 0) (- 16 consumed0)))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 $x754))))
(assert
 (>= issued1 issued0))
(assert
 (<= issued1 16))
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
 (let (($x375 (or (>= (- issued1 published0) 0) (>= (- issued1 published0) (- 16 consumed1)))))
 (let (($x764 (> consumed1 consumed0)))
 (=> $x764 $x375))))
(assert
 (>= issued2 issued1))
(assert
 (<= issued2 16))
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
 (let (($x935 (or (>= (- issued2 published1) 0) (>= (- issued2 published1) (- 16 consumed2)))))
 (let (($x877 (> consumed2 consumed1)))
 (=> $x877 $x935))))
(assert
 (>= issued3 issued2))
(assert
 (<= issued3 16))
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
 (let (($x627 (or (>= (- issued3 published2) 0) (>= (- issued3 published2) (- 16 consumed3)))))
 (let (($x1295 (> consumed3 consumed2)))
 (=> $x1295 $x627))))
(assert
 (>= issued4 issued3))
(assert
 (<= issued4 16))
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
 (let (($x746 (or (>= (- issued4 published3) 0) (>= (- issued4 published3) (- 16 consumed4)))))
 (let (($x430 (> consumed4 consumed3)))
 (=> $x430 $x746))))
(assert
 (>= issued5 issued4))
(assert
 (<= issued5 16))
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
 (let (($x1165 (or (>= (- issued5 published4) 0) (>= (- issued5 published4) (- 16 consumed5)))))
 (let (($x226 (> consumed5 consumed4)))
 (=> $x226 $x1165))))
(assert
 (>= issued6 issued5))
(assert
 (<= issued6 16))
(assert
 (<= issued6 (+ consumed5 4)))
(assert
 (>= consumed6 consumed5))
(assert
 (<= consumed6 published5))
(assert
 (>= published6 published5))
(assert
 (<= published6 issued6))
(assert
 (let (($x838 (or (>= (- issued6 published5) 0) (>= (- issued6 published5) (- 16 consumed6)))))
 (let (($x546 (> consumed6 consumed5)))
 (=> $x546 $x838))))
(assert
 (= consumed6 16))
(check-sat)
