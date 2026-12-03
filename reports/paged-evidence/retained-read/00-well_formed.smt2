; benchmark generated from python API
(set-info :status unknown)
(assert
 (let (($x46 (>= 0 0)))
(let (($x53 (< 0 4)))
(let (($x236 (and $x46 $x53 $x46 (<= 0 4))))
(let (($x163 (and $x46 $x53 (>= 1 0) (<= 1 3))))
(let (($x48 (and (>= 5 0) (> 4 0) (> 3 0) (> 8 0))))
(not (and $x48 $x163 $x236))))))))
(check-sat)
