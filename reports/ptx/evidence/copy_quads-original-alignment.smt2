; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(assert
 (let ((?x144 ((_ zero_extend 51) rows)))
 (bvuge ?x144 (_ bv1 64))))
(assert
 (let ((?x144 ((_ zero_extend 51) rows)))
 (bvule ?x144 (_ bv4096 64))))
(assert
 (let ((?x106 ((_ zero_extend 51) cols)))
 (bvuge ?x106 (_ bv1 64))))
(assert
 (let ((?x106 ((_ zero_extend 51) cols)))
 (bvule ?x106 (_ bv4096 64))))
(assert
 (let ((?x106 ((_ zero_extend 51) cols)))
 (let ((?x100 ((_ zero_extend 50) pitch)))
 (bvuge ?x100 ?x106))))
(assert
 (let ((?x100 ((_ zero_extend 50) pitch)))
 (bvule ?x100 (_ bv8192 64))))
(assert
 (let ((?x144 ((_ zero_extend 51) rows)))
 (bvult (bvmul ((_ zero_extend 54) by) (_ bv4 64)) ?x144)))
(assert
 (let ((?x106 ((_ zero_extend 51) cols)))
 (let ((?x330 (bvlshr ?x106 (_ bv2 64))))
 (bvult (bvmul ((_ zero_extend 56) bx) (_ bv32 64)) ?x330))))
(assert
 (= (bvand ((_ zero_extend 50) pitch) (_ bv3 64)) (_ bv0 64)))
(assert
 (= (bvand ((_ zero_extend 51) cols) (_ bv3 64)) (_ bv0 64)))
(assert
 false)
(check-sat)
