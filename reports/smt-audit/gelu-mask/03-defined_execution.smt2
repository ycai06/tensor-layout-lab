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
 (let (($x35 (not true)))
(let (($x56 (and true true $x35)))
(let (($x55 (and true (or (< param_N (- 2147483648)) (> param_N 2147483647)))))
(let (($x50 (or (< (mod (+ (* 256 (mod index_0 16777216)) index_1) 4294967296) (- 2147483648)) (> (mod (+ (* 256 (mod index_0 16777216)) index_1) 4294967296) 2147483647))))
(let (($x51 (and true $x50)))
(let (($x47 (and true $x35)))
(let (($x34 (and true (or (< 256 0) (> 256 4294967295)))))
(let (($x60 (and true (or (< index_1 0) (> index_1 4294967295)))))
(let (($x46 (and true (or (< index_0 0) (> index_0 4294967295)))))
(let (($x26 (>= index_0 0)))
(let (($x19 (and (and $x26 (< index_0 (div (+ 255 param_N) 256))) (and (>= index_1 0) (> 256 index_1)))))
(and $x19 (or $x46 $x60 $x34 $x47 $x47 $x47 $x47 $x47 $x51 $x55 $x35 $x56))))))))))))))
(check-sat)
