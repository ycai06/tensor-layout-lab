; benchmark generated from python API
(set-info :status unknown)
(declare-fun param_B () Int)
(declare-fun param_T () Int)
(assert
 (>= param_B 0))
(assert
 (>= param_T 0))
(assert
 (let ((?x153 (* param_B param_T)))
(let ((?x119 (* ?x153 128)))
(let (($x224 (>= ?x119 0)))
(let (($x184 (>= 32 0)))
(let (($x131 (>= 4 0)))
(let (($x175 (>= param_T 0)))
(let (($x240 (>= param_B 0)))
(not (and $x240 $x175 $x131 $x184 $x224))))))))))
(check-sat)
