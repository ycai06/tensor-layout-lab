; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let ((?x28 (* (- 1) index_1)))
(let ((?x42 (* 8 index_0)))
(let ((?x55 (+ 7 ?x42 ?x28)))
(let ((?x41 (+ ?x42 index_1)))
(let (($x34 (not (<= param_N ?x55))))
(let (($x38 (not (<= param_N ?x41))))
(let (($x59 (or (and (distinct $x38 $x34) true) (and $x38 $x34 (or false (and (distinct ?x41 ?x55) true))))))
(let (($x52 (>= index_0 0)))
(let (($x48 (and (and $x52 (< index_0 (div (+ 7 param_N) 8))) (and (>= index_1 0) (> 8 index_1)))))
(and $x48 $x59)))))))))))
(check-sat)
