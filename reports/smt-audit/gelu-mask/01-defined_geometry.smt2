; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (let (($x35 (not true)))
(let (($x204 (and true (and (= (+ 255 param_N) (- 2147483648)) (= 256 (- 1))))))
(let (($x173 (and true (= 256 0))))
(let (($x47 (and true $x35)))
(let (($x108 (and true (or (< (+ param_N 255) (- 2147483648)) (> (+ param_N 255) 2147483647)))))
(let (($x172 (and true (or (< 255 (- 2147483648)) (> 255 2147483647)))))
(let (($x93 (and true (or (< 256 (- 2147483648)) (> 256 2147483647)))))
(let (($x55 (and true (or (< param_N (- 2147483648)) (> param_N 2147483647)))))
(and true (or $x55 $x93 $x172 $x47 $x47 $x108 $x47 $x47 $x173 $x204 $x35 $x35)))))))))))
(check-sat)
