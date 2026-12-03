; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483392))
(assert
 (let (($x42 (not true)))
(let (($x82 (and true (and (= (+ 255 param_N) (- 2147483648)) (= 256 (- 1))))))
(let (($x77 (and true (= 256 0))))
(let (($x43 (and true $x42)))
(let (($x75 (and true (or (< (+ param_N 255) (- 2147483648)) (> (+ param_N 255) 2147483647)))))
(let (($x70 (and true (or (< 255 (- 2147483648)) (> 255 2147483647)))))
(let (($x66 (and true (or (< 256 (- 2147483648)) (> 256 2147483647)))))
(let (($x59 (and true (or (< param_N (- 2147483648)) (> param_N 2147483647)))))
(and true (or $x59 $x66 $x70 $x43 $x43 $x75 $x43 $x43 $x77 $x82 $x42 $x42)))))))))))
(check-sat)
