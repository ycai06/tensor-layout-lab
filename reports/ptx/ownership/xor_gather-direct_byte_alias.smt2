; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(declare-fun by_other () (_ BitVec 10))
(declare-fun bx_other () (_ BitVec 8))
(declare-fun ty_other () (_ BitVec 2))
(declare-fun ty () (_ BitVec 2))
(declare-fun tx_other () (_ BitVec 5))
(declare-fun tx () (_ BitVec 5))
(assert
 (let ((?x323 ((_ extract 0 0) rows)))
 (let (($x464 (= ?x323 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) rows) (_ bv0 12))) $x464))))
(assert
 (bvule rows (_ bv4096 13)))
(assert
 (let ((?x402 ((_ extract 0 0) cols)))
 (let (($x70 (= ?x402 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) cols) (_ bv0 12))) $x70))))
(assert
 (bvule cols (_ bv4096 13)))
(assert
 (or (not (= ((_ extract 13 13) pitch) (_ bv0 1))) (bvule cols ((_ extract 12 0) pitch))))
(assert
 (bvule pitch (_ bv8192 14)))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv4 64) (concat (_ bv0 54) by))) (_ bv0 51)))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv32 64) (concat (_ bv0 56) bx))) (_ bv0 51)))
(assert
 (let ((?x398 ((_ extract 2 0) pitch)))
 (= ?x398 (_ bv0 3))))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv4 64) (concat (_ bv0 54) by_other))) (_ bv0 51)))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv32 64) (concat (_ bv0 56) bx_other))) (_ bv0 51)))
(assert
 (let (($x2781 (not (= by by_other))))
 (let (($x505 (not (= bx bx_other))))
 (let (($x435 (not (= ty ty_other))))
 (let (($x153 (not (= tx tx_other))))
 (or $x153 $x435 $x505 $x2781))))))
(assert
 (let (($x124 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
 (not $x124)))
(assert
 (let ((?x121 (concat (_ bv0 3) by)))
 (let ((?x122 (bvmul (_ bv4 13) ?x121)))
 (let (($x453 (bvule rows ?x122)))
 (not $x453)))))
(assert
 (let ((?x133 (concat (_ bv0 5) bx)))
 (let ((?x134 (bvmul (_ bv32 13) ?x133)))
 (let (($x421 (bvule cols ?x134)))
 (not $x421)))))
(assert
 (let ((?x223 (concat (_ bv0 3) by_other)))
 (let ((?x224 (bvmul (_ bv4 13) ?x223)))
 (let (($x944 (bvule rows ?x224)))
 (not $x944)))))
(assert
 (let ((?x215 (concat (_ bv0 5) bx_other)))
 (let ((?x216 (bvmul (_ bv32 13) ?x215)))
 (let (($x331 (bvule cols ?x216)))
 (not $x331)))))
(assert
 (= ((_ extract 31 13) (bvadd (concat (_ bv0 30) ty) (bvmul (_ bv4 32) (concat (_ bv0 22) by)))) (_ bv0 19)))
(assert
 (let (($x136 (bvule cols (bvadd (concat (_ bv0 8) tx) (bvmul (_ bv32 13) (concat (_ bv0 5) bx))))))
 (not $x136)))
(assert
 (= ((_ extract 31 13) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) (_ bv0 19)))
(assert
 (let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
 (let ((?x198 (concat (_ bv0 27) tx_other)))
 (let ((?x199 (bvadd ?x198 ?x197)))
 (= ((_ extract 31 13) ?x199) (_ bv0 19))))))
(assert
 (let (($x219 (bvule cols (bvadd (concat (_ bv0 8) tx_other) (bvmul (_ bv32 13) (concat (_ bv0 5) bx_other))))))
 (not $x219)))
(assert
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
 (let ((?x204 (concat (_ bv0 30) ty_other)))
 (let ((?x205 (bvadd ?x204 ?x203)))
 (= ((_ extract 31 13) ?x205) (_ bv0 19))))))
(assert
 (let (($x227 (bvule rows (bvadd (concat (_ bv0 11) ty_other) (bvmul (_ bv4 13) (concat (_ bv0 3) by_other))))))
 (not $x227)))
(assert
 (let ((?x96 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
 (let ((?x93 (concat (_ bv0 30) ty)))
 (let ((?x97 (bvadd ?x93 ?x96)))
 (let ((?x1865 (concat (_ bv0 49) cols)))
 (let ((?x90 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
 (let ((?x87 (concat (_ bv0 27) tx)))
 (let ((?x91 (bvadd ?x87 ?x90)))
 (let ((?x3292 (bvadd (concat (_ bv0 30) ?x91) (bvmul ?x1865 (concat (_ bv0 30) ?x97)))))
 (let ((?x3483 (concat ?x3292 (_ bv0 2))))
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
 (let ((?x204 (concat (_ bv0 30) ty_other)))
 (let ((?x205 (bvadd ?x204 ?x203)))
 (let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
 (let ((?x198 (concat (_ bv0 27) tx_other)))
 (let ((?x199 (bvadd ?x198 ?x197)))
 (let ((?x2402 (bvadd (concat (_ bv0 30) ?x199) (bvmul ?x1865 (concat (_ bv0 30) ?x205)))))
 (let ((?x251 (concat ?x2402 (_ bv0 2))))
 (or (not (= ((_ extract 64 64) (bvadd (_ bv4 65) (concat (_ bv0 1) ?x2402 (_ bv0 2)))) (_ bv0 1))) (not (bvule (bvadd (_ bv4 64) ?x251) ?x3483)))))))))))))))))))))
(assert
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
(let ((?x204 (concat (_ bv0 30) ty_other)))
(let ((?x205 (bvadd ?x204 ?x203)))
(let ((?x1865 (concat (_ bv0 49) cols)))
(let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
(let ((?x198 (concat (_ bv0 27) tx_other)))
(let ((?x199 (bvadd ?x198 ?x197)))
(let ((?x2402 (bvadd (concat (_ bv0 30) ?x199) (bvmul ?x1865 (concat (_ bv0 30) ?x205)))))
(let ((?x251 (concat ?x2402 (_ bv0 2))))
(let ((?x96 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
(let ((?x93 (concat (_ bv0 30) ty)))
(let ((?x97 (bvadd ?x93 ?x96)))
(let ((?x90 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
(let ((?x87 (concat (_ bv0 27) tx)))
(let ((?x91 (bvadd ?x87 ?x90)))
(let ((?x3292 (bvadd (concat (_ bv0 30) ?x91) (bvmul ?x1865 (concat (_ bv0 30) ?x97)))))
(let ((?x3483 (concat ?x3292 (_ bv0 2))))
(or (not (= ((_ extract 64 64) (bvadd (_ bv4 65) (concat (_ bv0 1) ?x3292 (_ bv0 2)))) (_ bv0 1))) (not (bvule (bvadd (_ bv4 64) ?x3483) ?x251)))))))))))))))))))))
(check-sat)
