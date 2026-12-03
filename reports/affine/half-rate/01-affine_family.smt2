; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x71 (+ 0 (* (* 1 1) 0))))
(let ((?x513 (* 1 index_0)))
(let ((?x88 (* ?x513 0)))
(let (($x604 (or (and (distinct (+ ?x71 ?x88) (div index_0 2)) true) (and (distinct (+ (+ 0 (* (* 1 1) 1)) ?x88) 0) true) (and (distinct (+ ?x71 (* ?x513 1)) 0) true))))
(let ((?x149 (mod index_0 2)))
(let (($x354 (= 0 ?x149)))
(let (($x579 (and (and (>= index_0 0) (< index_0 (* 2 param_N))))))
(and $x579 $x354 $x604)))))))))
(check-sat)
