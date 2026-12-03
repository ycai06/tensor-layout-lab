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
(declare-fun issued14 () Int)
(declare-fun consumed14 () Int)
(declare-fun published14 () Int)
(declare-fun issued15 () Int)
(declare-fun consumed15 () Int)
(declare-fun published15 () Int)
(declare-fun issued16 () Int)
(declare-fun consumed16 () Int)
(declare-fun published16 () Int)
(declare-fun issued17 () Int)
(declare-fun consumed17 () Int)
(declare-fun published17 () Int)
(declare-fun issued18 () Int)
(declare-fun consumed18 () Int)
(declare-fun published18 () Int)
(declare-fun issued19 () Int)
(declare-fun consumed19 () Int)
(declare-fun published19 () Int)
(declare-fun issued20 () Int)
(declare-fun consumed20 () Int)
(declare-fun published20 () Int)
(declare-fun issued21 () Int)
(declare-fun consumed21 () Int)
(declare-fun published21 () Int)
(declare-fun issued22 () Int)
(declare-fun consumed22 () Int)
(declare-fun published22 () Int)
(declare-fun issued23 () Int)
(declare-fun consumed23 () Int)
(declare-fun published23 () Int)
(declare-fun issued24 () Int)
(declare-fun consumed24 () Int)
(declare-fun published24 () Int)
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
 (=> $x294 (or (>= ?x1155 4) $x197))))))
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
 (=> $x764 (or (>= ?x691 4) $x1015))))))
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
 (=> $x877 (or (>= ?x765 4) $x871))))))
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
 (=> $x1295 (or (>= ?x1313 4) $x340))))))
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
 (let ((?x981 (- issued4 published3)))
 (let (($x126 (>= ?x981 (- 8 consumed4))))
 (let (($x430 (> consumed4 consumed3)))
 (=> $x430 (or (>= ?x981 4) $x126))))))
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
 (let ((?x332 (- issued5 published4)))
 (let (($x611 (>= ?x332 (- 8 consumed5))))
 (let (($x226 (> consumed5 consumed4)))
 (=> $x226 (or (>= ?x332 4) $x611))))))
(assert
 (>= issued6 issued5))
(assert
 (<= issued6 8))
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
 (let (($x998 (or (>= (- issued6 published5) 4) (>= (- issued6 published5) (- 8 consumed6)))))
 (=> (> consumed6 consumed5) $x998)))
(assert
 (>= issued7 issued6))
(assert
 (<= issued7 8))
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
 (let (($x651 (or (>= (- issued7 published6) 4) (>= (- issued7 published6) (- 8 consumed7)))))
 (=> (> consumed7 consumed6) $x651)))
(assert
 (>= issued8 issued7))
(assert
 (<= issued8 8))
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
 (let (($x180 (or (>= (- issued8 published7) 4) (>= (- issued8 published7) (- 8 consumed8)))))
 (=> (> consumed8 consumed7) $x180)))
(assert
 (>= issued9 issued8))
(assert
 (<= issued9 8))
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
 (let (($x71 (or (>= (- issued9 published8) 4) (>= (- issued9 published8) (- 8 consumed9)))))
 (=> (> consumed9 consumed8) $x71)))
(assert
 (>= issued10 issued9))
(assert
 (<= issued10 8))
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
 (let (($x1117 (or (>= (- issued10 published9) 4) (>= (- issued10 published9) (- 8 consumed10)))))
 (=> (> consumed10 consumed9) $x1117)))
(assert
 (>= issued11 issued10))
(assert
 (<= issued11 8))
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
 (let (($x592 (or (>= (- issued11 published10) 4) (>= (- issued11 published10) (- 8 consumed11)))))
 (=> (> consumed11 consumed10) $x592)))
(assert
 (>= issued12 issued11))
(assert
 (<= issued12 8))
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
 (let (($x619 (or (>= (- issued12 published11) 4) (>= (- issued12 published11) (- 8 consumed12)))))
 (=> (> consumed12 consumed11) $x619)))
(assert
 (>= issued13 issued12))
(assert
 (<= issued13 8))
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
 (let (($x542 (or (>= (- issued13 published12) 4) (>= (- issued13 published12) (- 8 consumed13)))))
 (=> (> consumed13 consumed12) $x542)))
(assert
 (>= issued14 issued13))
(assert
 (<= issued14 8))
(assert
 (<= issued14 (+ consumed13 4)))
(assert
 (>= consumed14 consumed13))
(assert
 (<= consumed14 published13))
(assert
 (>= published14 published13))
(assert
 (<= published14 issued14))
(assert
 (let (($x1165 (or (>= (- issued14 published13) 4) (>= (- issued14 published13) (- 8 consumed14)))))
 (=> (> consumed14 consumed13) $x1165)))
(assert
 (>= issued15 issued14))
(assert
 (<= issued15 8))
(assert
 (<= issued15 (+ consumed14 4)))
(assert
 (>= consumed15 consumed14))
(assert
 (<= consumed15 published14))
(assert
 (>= published15 published14))
(assert
 (<= published15 issued15))
(assert
 (let (($x658 (or (>= (- issued15 published14) 4) (>= (- issued15 published14) (- 8 consumed15)))))
 (=> (> consumed15 consumed14) $x658)))
(assert
 (>= issued16 issued15))
(assert
 (<= issued16 8))
(assert
 (<= issued16 (+ consumed15 4)))
(assert
 (>= consumed16 consumed15))
(assert
 (<= consumed16 published15))
(assert
 (>= published16 published15))
(assert
 (<= published16 issued16))
(assert
 (let (($x577 (or (>= (- issued16 published15) 4) (>= (- issued16 published15) (- 8 consumed16)))))
 (=> (> consumed16 consumed15) $x577)))
(assert
 (>= issued17 issued16))
(assert
 (<= issued17 8))
(assert
 (<= issued17 (+ consumed16 4)))
(assert
 (>= consumed17 consumed16))
(assert
 (<= consumed17 published16))
(assert
 (>= published17 published16))
(assert
 (<= published17 issued17))
(assert
 (let (($x434 (or (>= (- issued17 published16) 4) (>= (- issued17 published16) (- 8 consumed17)))))
 (=> (> consumed17 consumed16) $x434)))
(assert
 (>= issued18 issued17))
(assert
 (<= issued18 8))
(assert
 (<= issued18 (+ consumed17 4)))
(assert
 (>= consumed18 consumed17))
(assert
 (<= consumed18 published17))
(assert
 (>= published18 published17))
(assert
 (<= published18 issued18))
(assert
 (let (($x139 (or (>= (- issued18 published17) 4) (>= (- issued18 published17) (- 8 consumed18)))))
 (=> (> consumed18 consumed17) $x139)))
(assert
 (>= issued19 issued18))
(assert
 (<= issued19 8))
(assert
 (<= issued19 (+ consumed18 4)))
(assert
 (>= consumed19 consumed18))
(assert
 (<= consumed19 published18))
(assert
 (>= published19 published18))
(assert
 (<= published19 issued19))
(assert
 (let (($x761 (or (>= (- issued19 published18) 4) (>= (- issued19 published18) (- 8 consumed19)))))
 (=> (> consumed19 consumed18) $x761)))
(assert
 (>= issued20 issued19))
(assert
 (<= issued20 8))
(assert
 (<= issued20 (+ consumed19 4)))
(assert
 (>= consumed20 consumed19))
(assert
 (<= consumed20 published19))
(assert
 (>= published20 published19))
(assert
 (<= published20 issued20))
(assert
 (let (($x199 (or (>= (- issued20 published19) 4) (>= (- issued20 published19) (- 8 consumed20)))))
 (=> (> consumed20 consumed19) $x199)))
(assert
 (>= issued21 issued20))
(assert
 (<= issued21 8))
(assert
 (<= issued21 (+ consumed20 4)))
(assert
 (>= consumed21 consumed20))
(assert
 (<= consumed21 published20))
(assert
 (>= published21 published20))
(assert
 (<= published21 issued21))
(assert
 (let (($x997 (or (>= (- issued21 published20) 4) (>= (- issued21 published20) (- 8 consumed21)))))
 (=> (> consumed21 consumed20) $x997)))
(assert
 (>= issued22 issued21))
(assert
 (<= issued22 8))
(assert
 (<= issued22 (+ consumed21 4)))
(assert
 (>= consumed22 consumed21))
(assert
 (<= consumed22 published21))
(assert
 (>= published22 published21))
(assert
 (<= published22 issued22))
(assert
 (let (($x56 (or (>= (- issued22 published21) 4) (>= (- issued22 published21) (- 8 consumed22)))))
 (=> (> consumed22 consumed21) $x56)))
(assert
 (>= issued23 issued22))
(assert
 (<= issued23 8))
(assert
 (<= issued23 (+ consumed22 4)))
(assert
 (>= consumed23 consumed22))
(assert
 (<= consumed23 published22))
(assert
 (>= published23 published22))
(assert
 (<= published23 issued23))
(assert
 (let (($x597 (or (>= (- issued23 published22) 4) (>= (- issued23 published22) (- 8 consumed23)))))
 (=> (> consumed23 consumed22) $x597)))
(assert
 (>= issued24 issued23))
(assert
 (<= issued24 8))
(assert
 (<= issued24 (+ consumed23 4)))
(assert
 (>= consumed24 consumed23))
(assert
 (<= consumed24 published23))
(assert
 (>= published24 published23))
(assert
 (<= published24 issued24))
(assert
 (let (($x1029 (or (>= (- issued24 published23) 4) (>= (- issued24 published23) (- 8 consumed24)))))
 (=> (> consumed24 consumed23) $x1029)))
(assert
 (= consumed24 8))
(check-sat)
