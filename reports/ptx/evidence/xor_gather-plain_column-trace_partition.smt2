; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(declare-fun tx () (_ BitVec 5))
(declare-fun ty () (_ BitVec 2))
(assert
 (let ((?x8 ((_ zero_extend 51) rows)))
 (bvuge ?x8 (_ bv1 64))))
(assert
 (let ((?x8 ((_ zero_extend 51) rows)))
 (bvule ?x8 (_ bv4096 64))))
(assert
 (let ((?x10 ((_ zero_extend 51) cols)))
 (bvuge ?x10 (_ bv1 64))))
(assert
 (let ((?x10 ((_ zero_extend 51) cols)))
 (bvule ?x10 (_ bv4096 64))))
(assert
 (let ((?x10 ((_ zero_extend 51) cols)))
 (let ((?x17 ((_ zero_extend 50) pitch)))
 (bvuge ?x17 ?x10))))
(assert
 (let ((?x17 ((_ zero_extend 50) pitch)))
 (bvule ?x17 (_ bv8192 64))))
(assert
 (let ((?x8 ((_ zero_extend 51) rows)))
 (bvult (bvmul ((_ zero_extend 54) by) (_ bv4 64)) ?x8)))
(assert
 (let ((?x10 ((_ zero_extend 51) cols)))
 (bvult (bvmul ((_ zero_extend 56) bx) (_ bv32 64)) ?x10)))
(assert
 (= (bvand ((_ zero_extend 50) pitch) (_ bv7 64)) (_ bv0 64)))
(assert
 (let (($x208 (bvule cols (bvadd (concat (_ bv0 8) tx) (bvmul (_ bv32 13) (concat (_ bv0 5) bx))))))
(let (($x128 (= ((_ extract 31 13) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) (_ bv0 19))))
(let (($x167 (not $x128)))
(let (($x162 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
(let (($x84 (= ((_ extract 31 13) (bvadd (concat (_ bv0 30) ty) (bvmul (_ bv4 32) (concat (_ bv0 22) by)))) (_ bv0 19))))
(let (($x144 (not $x84)))
(let (($x132 (or $x144 $x162 $x167 $x208)))
(let (($x129 (not $x132)))
(let (($x16188 (not (bvule cols (concat bx tx)))))
(let (($x9589 (and (= ((_ extract 12 12) rows) (_ bv0 1)) (bvule ((_ extract 11 0) rows) (concat by ty)))))
(let (($x16025 (not $x9589)))
(let (($x257 (and (not (and $x16025 $x16188)) $x16025 $x16188)))
(or $x257 (not (or $x129 $x144 $x162 $x167 $x208))))))))))))))))
(check-sat)
