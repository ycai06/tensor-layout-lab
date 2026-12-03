; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(declare-fun ty () (_ BitVec 2))
(declare-fun tx () (_ BitVec 5))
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
 (let (($x303 (bvule (bvadd (concat (_ bv0 51) rows) (concat (_ bv0 51) bx tx)) (bvadd (concat (_ bv0 51) cols) (concat (_ bv0 52) by ty)))))
(let (($x287 (not (bvule cols (concat bx tx)))))
(let (($x251 (and (= ((_ extract 12 12) rows) (_ bv0 1)) (bvule ((_ extract 11 0) rows) (concat by ty)))))
(let (($x248 (not $x251)))
(let ((?x131 (bvmul (_ bv4294967295 32) (concat (_ bv0 19) rows))))
(let ((?x96 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
(let ((?x93 (concat (_ bv0 30) ty)))
(let ((?x81 (concat (_ bv0 19) cols)))
(let ((?x90 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
(let ((?x87 (concat (_ bv0 27) tx)))
(let ((?x91 (bvadd ?x87 ?x90)))
(let (($x128 (bvsle ?x91 (bvadd ?x81 ?x93 ?x96 ?x131))))
(let (($x136 (bvule cols (bvadd (concat (_ bv0 8) tx) (bvmul (_ bv32 13) (concat (_ bv0 5) bx))))))
(let (($x124 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
(let (($x95 (or $x124 (not (= ((_ extract 31 13) (bvadd ?x93 ?x96)) (_ bv0 19))) $x136 (not (= ((_ extract 31 13) ?x91) (_ bv0 19))))))
(let (($x94 (not $x95)))
(or (and $x95 $x248 $x287 $x303) (and $x94 (not $x128) $x248 $x287 $x303) (and $x94 $x128 (not (and $x248 $x287 $x303)))))))))))))))))))))
(check-sat)
