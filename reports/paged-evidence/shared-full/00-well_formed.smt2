; benchmark generated from python API
(set-info :status unknown)
(assert
 (let (($x18 (< 0 4)))
(let (($x17 (>= 0 0)))
(let (($x25 (and $x17 $x18 (>= 2 0) (<= 2 6))))
(let (($x21 (and $x17 $x18 (>= 1 0) (<= 1 5))))
(let (($x14 (and (>= 5 0) (> 4 0) (> 3 0) (> 8 0))))
(not (and $x14 $x21 $x25))))))))
(check-sat)
