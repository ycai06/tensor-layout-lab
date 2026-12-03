; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_1 () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (let ((?x42 (* 256 index_0)))
(let ((?x37 (+ ?x42 index_1)))
(let ((?x62 (mod (+ (* 256 (mod index_0 16777216)) index_1) 4294967296)))
(let (($x39 (not (<= param_N ?x37))))
(let (($x198 (or (and (distinct true $x39) true) (and true $x39 (and (distinct ?x62 ?x37) true)))))
(let (($x26 (>= index_0 0)))
(let (($x19 (and (and $x26 (< index_0 (div (+ 255 param_N) 256))) (and (>= index_1 0) (> 256 index_1)))))
(and $x19 $x198)))))))))
(check-sat)
