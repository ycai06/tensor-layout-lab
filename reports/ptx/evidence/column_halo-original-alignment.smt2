; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(assert
 (let ((?x86 ((_ zero_extend 51) rows)))
 (bvuge ?x86 (_ bv1 64))))
(assert
 (let ((?x86 ((_ zero_extend 51) rows)))
 (bvule ?x86 (_ bv4096 64))))
(assert
 (let ((?x79 ((_ zero_extend 51) cols)))
 (bvuge ?x79 (_ bv1 64))))
(assert
 (let ((?x79 ((_ zero_extend 51) cols)))
 (bvule ?x79 (_ bv4096 64))))
(assert
 (let ((?x79 ((_ zero_extend 51) cols)))
 (let ((?x133 ((_ zero_extend 50) pitch)))
 (bvuge ?x133 ?x79))))
(assert
 (let ((?x133 ((_ zero_extend 50) pitch)))
 (bvule ?x133 (_ bv8192 64))))
(assert
 (let ((?x86 ((_ zero_extend 51) rows)))
 (bvult (bvmul ((_ zero_extend 54) by) (_ bv4 64)) ?x86)))
(assert
 (let ((?x79 ((_ zero_extend 51) cols)))
 (let ((?x11 (bvadd ?x79 (_ bv2 64))))
 (bvult (bvmul ((_ zero_extend 56) bx) (_ bv32 64)) ?x11))))
(assert
 false)
(check-sat)
