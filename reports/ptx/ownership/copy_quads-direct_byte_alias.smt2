; benchmark generated from python API
(set-info :status unknown)
(declare-fun rows () (_ BitVec 13))
(declare-fun cols () (_ BitVec 13))
(declare-fun pitch () (_ BitVec 14))
(declare-fun by () (_ BitVec 10))
(declare-fun bx () (_ BitVec 8))
(declare-fun by_other () (_ BitVec 10))
(declare-fun bx_other () (_ BitVec 8))
(declare-fun tx_other () (_ BitVec 5))
(declare-fun tx () (_ BitVec 5))
(declare-fun ty_other () (_ BitVec 2))
(declare-fun ty () (_ BitVec 2))
(assert
 (let ((?x4134 ((_ extract 0 0) rows)))
 (let (($x41 (= ?x4134 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) rows) (_ bv0 12))) $x41))))
(assert
 (bvule rows (_ bv4096 13)))
(assert
 (let ((?x539 ((_ extract 0 0) cols)))
 (let (($x153 (= ?x539 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) cols) (_ bv0 12))) $x153))))
(assert
 (bvule cols (_ bv4096 13)))
(assert
 (or (not (= ((_ extract 13 13) pitch) (_ bv0 1))) (bvule cols ((_ extract 12 0) pitch))))
(assert
 (bvule pitch (_ bv8192 14)))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv4 64) (concat (_ bv0 54) by))) (_ bv0 51)))
(assert
 (= ((_ extract 63 11) (bvmul (_ bv32 64) (concat (_ bv0 56) bx))) (_ bv0 53)))
(assert
 (let ((?x7670 ((_ extract 1 0) pitch)))
 (= ?x7670 (_ bv0 2))))
(assert
 (let ((?x498 ((_ extract 1 0) cols)))
 (= ?x498 (_ bv0 2))))
(assert
 (= ((_ extract 63 13) (bvmul (_ bv4 64) (concat (_ bv0 54) by_other))) (_ bv0 51)))
(assert
 (= ((_ extract 63 11) (bvmul (_ bv32 64) (concat (_ bv0 56) bx_other))) (_ bv0 53)))
(assert
 (let (($x3717 (not (= tx tx_other))))
 (let (($x1316 (not (= by by_other))))
 (let (($x396 (not (= bx bx_other))))
 (let (($x108 (not (= ty ty_other))))
 (or $x108 $x396 $x1316 $x3717))))))
(assert
 (let (($x124 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
 (not $x124)))
(assert
 (let ((?x121 (concat (_ bv0 3) by)))
 (let ((?x122 (bvmul (_ bv4 13) ?x121)))
 (let (($x739 (bvule rows ?x122)))
 (not $x739)))))
(assert
 (let ((?x5094 (concat (_ bv0 3) bx)))
 (let ((?x5095 (bvmul (_ bv32 11) ?x5094)))
 (let ((?x14119 ((_ extract 12 2) cols)))
 (let (($x13990 (bvule ?x14119 ?x5095)))
 (not $x13990))))))
(assert
 (let ((?x223 (concat (_ bv0 3) by_other)))
 (let ((?x224 (bvmul (_ bv4 13) ?x223)))
 (let (($x1054 (bvule rows ?x224)))
 (not $x1054)))))
(assert
 (let ((?x2635 (concat (_ bv0 3) bx_other)))
 (let ((?x2495 (bvmul (_ bv32 11) ?x2635)))
 (let ((?x14119 ((_ extract 12 2) cols)))
 (let (($x2402 (bvule ?x14119 ?x2495)))
 (not $x2402))))))
(assert
 (= ((_ extract 31 13) (bvadd (concat (_ bv0 30) ty) (bvmul (_ bv4 32) (concat (_ bv0 22) by)))) (_ bv0 19)))
(assert
 (let ((?x14119 ((_ extract 12 2) cols)))
 (let (($x7916 (bvule ?x14119 (bvadd (concat (_ bv0 6) tx) (bvmul (_ bv32 11) (concat (_ bv0 3) bx))))))
 (not $x7916))))
(assert
 (= ((_ extract 31 11) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) (_ bv0 21)))
(assert
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
 (let ((?x204 (concat (_ bv0 30) ty_other)))
 (let ((?x205 (bvadd ?x204 ?x203)))
 (= ((_ extract 31 13) ?x205) (_ bv0 19))))))
(assert
 (let (($x227 (bvule rows (bvadd (concat (_ bv0 11) ty_other) (bvmul (_ bv4 13) (concat (_ bv0 3) by_other))))))
 (not $x227)))
(assert
 (let ((?x14119 ((_ extract 12 2) cols)))
 (let (($x2175 (bvule ?x14119 (bvadd (concat (_ bv0 6) tx_other) (bvmul (_ bv32 11) (concat (_ bv0 3) bx_other))))))
 (not $x2175))))
(assert
 (let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
 (let ((?x198 (concat (_ bv0 27) tx_other)))
 (let ((?x199 (bvadd ?x198 ?x197)))
 (= ((_ extract 31 11) ?x199) (_ bv0 21))))))
(assert
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
 (let ((?x204 (concat (_ bv0 30) ty_other)))
 (let ((?x205 (bvadd ?x204 ?x203)))
 (let ((?x14119 ((_ extract 12 2) cols)))
 (let ((?x5609 (concat (_ bv0 49) ?x14119)))
 (let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
 (let ((?x198 (concat (_ bv0 27) tx_other)))
 (let ((?x199 (bvadd ?x198 ?x197)))
 (let ((?x704 (bvadd (concat (_ bv0 28) ?x199) (bvmul ?x5609 (concat (_ bv0 28) ?x205)))))
 (let ((?x96 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
 (let ((?x93 (concat (_ bv0 30) ty)))
 (let ((?x97 (bvadd ?x93 ?x96)))
 (let ((?x90 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
 (let ((?x87 (concat (_ bv0 27) tx)))
 (let ((?x91 (bvadd ?x87 ?x90)))
 (let ((?x1958 (bvadd (concat (_ bv0 28) ?x91) (bvmul ?x5609 (concat (_ bv0 28) ?x97)))))
 (let ((?x10716 (concat ?x1958 (_ bv0 4))))
 (or (not (bvule (bvadd (_ bv16 64) (concat ?x704 (_ bv0 4))) ?x10716)) (not (= ((_ extract 64 64) (bvadd (_ bv16 65) (concat (_ bv0 1) ?x704 (_ bv0 4)))) (_ bv0 1))))))))))))))))))))))
(assert
 (let ((?x203 (bvmul (_ bv4 32) (concat (_ bv0 22) by_other))))
(let ((?x204 (concat (_ bv0 30) ty_other)))
(let ((?x205 (bvadd ?x204 ?x203)))
(let ((?x14119 ((_ extract 12 2) cols)))
(let ((?x5609 (concat (_ bv0 49) ?x14119)))
(let ((?x197 (bvmul (_ bv32 32) (concat (_ bv0 24) bx_other))))
(let ((?x198 (concat (_ bv0 27) tx_other)))
(let ((?x199 (bvadd ?x198 ?x197)))
(let ((?x704 (bvadd (concat (_ bv0 28) ?x199) (bvmul ?x5609 (concat (_ bv0 28) ?x205)))))
(let ((?x8186 (concat ?x704 (_ bv0 4))))
(let ((?x96 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
(let ((?x93 (concat (_ bv0 30) ty)))
(let ((?x97 (bvadd ?x93 ?x96)))
(let ((?x90 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
(let ((?x87 (concat (_ bv0 27) tx)))
(let ((?x91 (bvadd ?x87 ?x90)))
(let ((?x1958 (bvadd (concat (_ bv0 28) ?x91) (bvmul ?x5609 (concat (_ bv0 28) ?x97)))))
(let ((?x10716 (concat ?x1958 (_ bv0 4))))
(or (not (= ((_ extract 64 64) (bvadd (_ bv16 65) (concat (_ bv0 1) ?x1958 (_ bv0 4)))) (_ bv0 1))) (not (bvule (bvadd (_ bv16 64) ?x10716) ?x8186))))))))))))))))))))))
(check-sat)
