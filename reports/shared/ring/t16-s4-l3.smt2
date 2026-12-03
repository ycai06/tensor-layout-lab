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
(declare-fun issued10 () Int)
(declare-fun consumed10 () Int)
(declare-fun published10 () Int)
(declare-fun issued11 () Int)
(declare-fun consumed11 () Int)
(declare-fun published11 () Int)
(declare-fun issued12 () Int)
(declare-fun consumed12 () Int)
(declare-fun published12 () Int)
(declare-fun issued13 () Int)
(declare-fun consumed13 () Int)
(declare-fun published13 () Int)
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
 (let ((?x1155 (- issued0 0)))
 (let (($x683 (>= ?x1155 (- 16 consumed0))))
 (let (($x294 (> consumed0 0)))
 (=> $x294 (or (>= ?x1155 3) $x683))))))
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
 (let ((?x691 (- issued1 published0)))
 (let (($x614 (>= ?x691 (- 16 consumed1))))
 (let (($x764 (> consumed1 consumed0)))
 (=> $x764 (or (>= ?x691 3) $x614))))))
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
 (let ((?x765 (- issued2 published1)))
 (let (($x681 (>= ?x765 (- 16 consumed2))))
 (let (($x877 (> consumed2 consumed1)))
 (=> $x877 (or (>= ?x765 3) $x681))))))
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
 (let ((?x1313 (- issued3 published2)))
 (let (($x68 (>= ?x1313 (- 16 consumed3))))
 (let (($x1295 (> consumed3 consumed2)))
 (=> $x1295 (or (>= ?x1313 3) $x68))))))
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
 (let ((?x981 (- issued4 published3)))
 (let (($x516 (>= ?x981 (- 16 consumed4))))
 (let (($x430 (> consumed4 consumed3)))
 (=> $x430 (or (>= ?x981 3) $x516))))))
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
 (let ((?x332 (- issued5 published4)))
 (let (($x772 (>= ?x332 (- 16 consumed5))))
 (let (($x226 (> consumed5 consumed4)))
 (=> $x226 (or (>= ?x332 3) $x772))))))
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
 (let ((?x60 (- issued6 published5)))
 (let (($x1381 (>= ?x60 (- 16 consumed6))))
 (let (($x546 (> consumed6 consumed5)))
 (=> $x546 (or (>= ?x60 3) $x1381))))))
(assert
 (>= issued7 issued6))
(assert
 (<= issued7 16))
(assert
 (<= issued7 (+ consumed6 4)))
(assert
 (>= consumed7 consumed6))
(assert
 (<= consumed7 published6))
(assert
 (>= published7 published6))
(assert
 (<= published7 issued7))
(assert
 (let (($x1118 (or (>= (- issued7 published6) 3) (>= (- issued7 published6) (- 16 consumed7)))))
 (=> (> consumed7 consumed6) $x1118)))
(assert
 (>= issued8 issued7))
(assert
 (<= issued8 16))
(assert
 (<= issued8 (+ consumed7 4)))
(assert
 (>= consumed8 consumed7))
(assert
 (<= consumed8 published7))
(assert
 (>= published8 published7))
(assert
 (<= published8 issued8))
(assert
 (let (($x1080 (or (>= (- issued8 published7) 3) (>= (- issued8 published7) (- 16 consumed8)))))
 (=> (> consumed8 consumed7) $x1080)))
(assert
 (>= issued9 issued8))
(assert
 (<= issued9 16))
(assert
 (<= issued9 (+ consumed8 4)))
(assert
 (>= consumed9 consumed8))
(assert
 (<= consumed9 published8))
(assert
 (>= published9 published8))
(assert
 (<= published9 issued9))
(assert
 (let (($x645 (or (>= (- issued9 published8) 3) (>= (- issued9 published8) (- 16 consumed9)))))
 (=> (> consumed9 consumed8) $x645)))
(assert
 (>= issued10 issued9))
(assert
 (<= issued10 16))
(assert
 (<= issued10 (+ consumed9 4)))
(assert
 (>= consumed10 consumed9))
(assert
 (<= consumed10 published9))
(assert
 (>= published10 published9))
(assert
 (<= published10 issued10))
(assert
 (let (($x571 (or (>= (- issued10 published9) 3) (>= (- issued10 published9) (- 16 consumed10)))))
 (=> (> consumed10 consumed9) $x571)))
(assert
 (>= issued11 issued10))
(assert
 (<= issued11 16))
(assert
 (<= issued11 (+ consumed10 4)))
(assert
 (>= consumed11 consumed10))
(assert
 (<= consumed11 published10))
(assert
 (>= published11 published10))
(assert
 (<= published11 issued11))
(assert
 (let (($x1027 (or (>= (- issued11 published10) 3) (>= (- issued11 published10) (- 16 consumed11)))))
 (=> (> consumed11 consumed10) $x1027)))
(assert
 (>= issued12 issued11))
(assert
 (<= issued12 16))
(assert
 (<= issued12 (+ consumed11 4)))
(assert
 (>= consumed12 consumed11))
(assert
 (<= consumed12 published11))
(assert
 (>= published12 published11))
(assert
 (<= published12 issued12))
(assert
 (let (($x241 (or (>= (- issued12 published11) 3) (>= (- issued12 published11) (- 16 consumed12)))))
 (=> (> consumed12 consumed11) $x241)))
(assert
 (>= issued13 issued12))
(assert
 (<= issued13 16))
(assert
 (<= issued13 (+ consumed12 4)))
(assert
 (>= consumed13 consumed12))
(assert
 (<= consumed13 published12))
(assert
 (>= published13 published12))
(assert
 (<= published13 issued13))
(assert
 (let (($x1098 (or (>= (- issued13 published12) 3) (>= (- issued13 published12) (- 16 consumed13)))))
 (=> (> consumed13 consumed12) $x1098)))
(assert
 (= consumed13 16))
(check-sat)
