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
 (let ((?x32942 ((_ extract 0 0) rows)))
 (let (($x36728 (= ?x32942 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) rows) (_ bv0 12))) $x36728))))
(assert
 (bvule rows (_ bv4096 13)))
(assert
 (let ((?x32189 ((_ extract 0 0) cols)))
 (let (($x15958 (= ?x32189 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) cols) (_ bv0 12))) $x15958))))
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
 (let ((?x140 ((_ extract 1 0) pitch)))
 (= ?x140 (_ bv0 2))))
(assert
 (let ((?x17815 ((_ extract 1 0) cols)))
 (= ?x17815 (_ bv0 2))))
(assert
 (let ((?x32815 (bvmul (_ bv4 64) (bvmul (concat (_ bv0 51) cols) (concat (_ bv0 51) rows)))))
 (let ((?x39049 (bvadd (_ bv18446744073709551600 64) ?x32815)))
 (let ((?x30 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
 (let ((?x21433 (concat (_ bv0 30) ty)))
 (let ((?x107 (bvadd ?x21433 ?x30)))
 (let ((?x18899 (concat (_ bv0 28) ?x107)))
 (let ((?x190 ((_ extract 12 2) cols)))
 (let ((?x32210 (concat (_ bv0 49) ?x190)))
 (let ((?x20593 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
 (let ((?x15923 (concat (_ bv0 27) tx)))
 (let ((?x15769 (bvadd ?x15923 ?x20593)))
 (let ((?x348 (concat (_ bv0 28) ?x15769)))
 (let ((?x18578 (concat (bvadd ?x348 (bvmul ?x32210 ?x18899)) (_ bv0 4))))
 (let (($x18996 (or (not (= ((_ extract 63 5) ?x32815) (_ bv0 59))) (bvule (_ bv16 5) (bvmul (_ bv4 5) (bvmul ((_ extract 4 0) cols) ((_ extract 4 0) rows)))))))
 (let (($x17284 (not $x18996)))
 (let (($x25043 (or $x17284 (not (bvule ?x18578 ?x39049)))))
 (let (($x19419 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
 (let (($x12541 (bvule ?x190 (bvadd (concat (_ bv0 6) tx) (bvmul (_ bv32 11) (concat (_ bv0 3) bx))))))
 (let (($x33 (or $x12541 (not (= ((_ extract 31 13) ?x107) (_ bv0 19))) $x19419 (not (= ((_ extract 31 11) ?x15769) (_ bv0 21))))))
 (let ((?x21290 (bvmul (_ bv4 64) (bvmul (concat (_ bv0 50) pitch) (concat (_ bv0 51) rows)))))
 (let ((?x39162 (bvadd ?x348 (bvmul (concat (_ bv0 48) ((_ extract 13 2) pitch)) ?x18899))))
 (let ((?x21332 (concat ?x39162 (_ bv0 4))))
 (let (($x39634 (or (not (= ((_ extract 63 5) ?x21290) (_ bv0 59))) (bvule (_ bv16 5) (bvmul (_ bv4 5) (bvmul ((_ extract 4 0) rows) ((_ extract 4 0) pitch)))))))
 (let (($x33808 (or (not $x39634) (not (bvule ?x21332 (bvadd (_ bv18446744073709551600 64) ?x21290))))))
 (or (not (or $x33 (not $x33808))) (not (or $x33 (not $x25043)))))))))))))))))))))))))))))
(assert
 (let ((?x136 (concat (_ bv0 3) by)))
 (let ((?x147 (bvmul (_ bv4 13) ?x136)))
 (let (($x4590 (bvule rows ?x147)))
 (not $x4590)))))
(assert
 (let ((?x17966 (concat (_ bv0 3) bx)))
(let ((?x22547 (bvmul (_ bv32 11) ?x17966)))
(let ((?x190 ((_ extract 12 2) cols)))
(let (($x38506 (bvule ?x190 ?x22547)))
(not $x38506))))))
(check-sat)
