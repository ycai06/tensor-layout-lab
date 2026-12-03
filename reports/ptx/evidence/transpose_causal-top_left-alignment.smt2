; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(assert
 (let ((?x12 ((_ zero_extend 51) rows)))
 (bvuge ?x12 (_ bv1 64))))
(assert
 (let ((?x12 ((_ zero_extend 51) rows)))
 (bvule ?x12 (_ bv4096 64))))
(assert
 (let ((?x13 ((_ zero_extend 51) cols)))
 (bvuge ?x13 (_ bv1 64))))
(assert
 (let ((?x13 ((_ zero_extend 51) cols)))
 (bvule ?x13 (_ bv4096 64))))
(assert
 (let ((?x13 ((_ zero_extend 51) cols)))
 (let ((?x14 ((_ zero_extend 50) pitch)))
 (bvuge ?x14 ?x13))))
(assert
 (let ((?x14 ((_ zero_extend 50) pitch)))
 (bvule ?x14 (_ bv8192 64))))
(assert
 (let ((?x12 ((_ zero_extend 51) rows)))
 (bvult (bvmul ((_ zero_extend 54) by) (_ bv4 64)) ?x12)))
(assert
 (let ((?x13 ((_ zero_extend 51) cols)))
 (bvult (bvmul ((_ zero_extend 56) bx) (_ bv32 64)) ?x13)))
(assert
 false)
(check-sat)
