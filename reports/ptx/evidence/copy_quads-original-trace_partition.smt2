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
 (let (($x16214 (or (not (= ((_ extract 7 6) bx) (_ bv0 2))) (bvule ((_ extract 12 2) cols) (concat ((_ extract 5 0) bx) tx)))))
(let (($x25 (not $x16214)))
(let (($x101 (and (= ((_ extract 12 12) rows) (_ bv0 1)) (bvule ((_ extract 11 0) rows) (concat by ty)))))
(let (($x36951 (not $x101)))
(let (($x22149 (and (not (and $x36951 $x25)) $x36951 $x25)))
(let (($x743 (= ((_ extract 31 11) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) (_ bv0 21))))
(let (($x32424 (not $x743)))
(let (($x19419 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
(let (($x95 (= ((_ extract 31 13) (bvadd (concat (_ bv0 30) ty) (bvmul (_ bv4 32) (concat (_ bv0 22) by)))) (_ bv0 19))))
(let (($x17298 (not $x95)))
(let ((?x190 ((_ extract 12 2) cols)))
(let (($x12541 (bvule ?x190 (bvadd (concat (_ bv0 6) tx) (bvmul (_ bv32 11) (concat (_ bv0 3) bx))))))
(let (($x33 (or $x12541 $x17298 $x19419 $x32424)))
(let (($x195 (not $x33)))
(or (not (or $x195 $x12541 $x17298 $x19419 $x32424)) $x22149))))))))))))))))
(check-sat)
