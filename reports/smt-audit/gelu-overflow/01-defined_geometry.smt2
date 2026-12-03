; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_N () Int)
(assert
 (>= param_N 1))
(assert
 (<= param_N 2147483647))
(assert
 (let (($x50 (not true)))
(let (($x63 (and true (and (= (+ 255 param_N) (- 2147483648)) (= 256 (- 1))))))
(let (($x109 (and true (= 256 0))))
(let (($x51 (and true $x50)))
(let (($x79 (and true (or (< (+ param_N 255) (- 2147483648)) (> (+ param_N 255) 2147483647)))))
(let (($x164 (and true (or (< 255 (- 2147483648)) (> 255 2147483647)))))
(let (($x159 (and true (or (< 256 (- 2147483648)) (> 256 2147483647)))))
(let (($x60 (and true (or (< param_N (- 2147483648)) (> param_N 2147483647)))))
(and true (or $x60 $x159 $x164 $x51 $x51 $x79 $x51 $x51 $x109 $x63 $x50 $x50)))))))))))
(check-sat)
