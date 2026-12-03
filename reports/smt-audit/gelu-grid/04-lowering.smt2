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
 (let ((?x32 (* 256 index_0)))
(let ((?x33 (+ ?x32 index_1)))
(let ((?x46 (mod (+ (* 256 (mod index_0 16777216)) index_1) 4294967296)))
(let (($x35 (not (<= param_N ?x33))))
(let (($x62 (not (<= param_N ?x46))))
(let (($x136 (or (and (distinct $x62 $x35) true) (and $x62 $x35 (and (distinct ?x46 ?x33) true)))))
(let (($x15 (>= index_0 0)))
(let (($x24 (and (and $x15 (< index_0 (div (+ 255 param_N) 256))) (and (>= index_1 0) (> 256 index_1)))))
(and $x24 $x136))))))))))
(check-sat)
