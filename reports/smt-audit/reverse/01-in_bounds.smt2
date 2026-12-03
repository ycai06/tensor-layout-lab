; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(declare-fun index_0 () Int)
(assert
 (>= param_N 1))
(assert
 (let (($x205 (or (< (+ (- 1) param_N (* (- 1) index_0)) 0) (>= (+ (- 1) param_N (* (- 1) index_0)) param_N))))
(let (($x7 (and (and (>= index_0 0) (< index_0 param_N)))))
(and $x7 true $x205))))
(check-sat)
