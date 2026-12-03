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
 (let ((?x19814 ((_ extract 0 0) rows)))
 (let (($x15822 (= ?x19814 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) rows) (_ bv0 12))) $x15822))))
(assert
 (bvule rows (_ bv4096 13)))
(assert
 (let ((?x69 ((_ extract 0 0) cols)))
 (let (($x15972 (= ?x69 (_ bv1 1))))
 (or (not (= ((_ extract 12 1) cols) (_ bv0 12))) $x15972))))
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
 (let ((?x16091 ((_ extract 2 0) pitch)))
 (= ?x16091 (_ bv0 3))))
(assert
 (let ((?x2930 (bvmul (_ bv4 64) (bvmul (concat (_ bv0 50) pitch) (concat (_ bv0 51) rows)))))
 (let ((?x110 (bvadd (_ bv18446744073709551612 64) ?x2930)))
 (let ((?x252 (bvxor ((_ extract 2 0) tx) (bvadd (concat (_ bv0 1) ty) (bvmul (_ bv4 3) ((_ extract 2 0) by))))))
 (let ((?x348 (concat (_ bv0 30) ((_ extract 31 3) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) ?x252)))
 (let ((?x133 (bvmul (_ bv4 32) (concat (_ bv0 22) by))))
 (let ((?x106 (concat (_ bv0 30) ty)))
 (let ((?x134 (bvadd ?x106 ?x133)))
 (let ((?x339 (concat (_ bv0 30) ?x134)))
 (let ((?x147 (concat (_ bv0 48) pitch)))
 (let ((?x15804 (bvadd (bvmul ?x147 ?x339) ?x348)))
 (let ((?x15784 (concat ?x15804 (_ bv0 2))))
 (let (($x16002 (not (bvule ?x15784 ?x110))))
 (let (($x13347 (= ((_ extract 63 3) ?x2930) (_ bv0 61))))
 (let (($x208 (bvule cols (bvadd (concat (_ bv0 8) tx) (bvmul (_ bv32 13) (concat (_ bv0 5) bx))))))
 (let (($x128 (= ((_ extract 31 13) (bvadd (concat (_ bv0 27) tx) (bvmul (_ bv32 32) (concat (_ bv0 24) bx)))) (_ bv0 19))))
 (let (($x162 (bvule rows (bvadd (concat (_ bv0 11) ty) (bvmul (_ bv4 13) (concat (_ bv0 3) by))))))
 (let (($x132 (or (not (= ((_ extract 31 13) ?x134) (_ bv0 19))) $x162 (not $x128) $x208)))
 (let ((?x330 (bvmul (_ bv4 64) (bvmul (concat (_ bv0 51) cols) (concat (_ bv0 51) rows)))))
 (let ((?x102 (bvmul (_ bv32 32) (concat (_ bv0 24) bx))))
 (let ((?x97 (concat (_ bv0 27) tx)))
 (let ((?x125 (bvadd ?x97 ?x102)))
 (let ((?x15852 (concat (bvadd (concat (_ bv0 30) ?x125) (bvmul (concat (_ bv0 49) cols) ?x339)) (_ bv0 2))))
 (let (($x176 (bvule (_ bv4 3) (bvmul (_ bv4 3) (bvmul ((_ extract 2 0) cols) ((_ extract 2 0) rows))))))
 (let (($x142 (or (not (or (not (= ((_ extract 63 3) ?x330) (_ bv0 61))) $x176)) (not (bvule ?x15852 (bvadd (_ bv18446744073709551612 64) ?x330))))))
 (or (not (or $x132 (not $x142))) (not (or $x132 (not (or $x13347 $x16002))))))))))))))))))))))))))))))
(assert
 (let ((?x158 (concat (_ bv0 3) by)))
 (let ((?x160 (bvmul (_ bv4 13) ?x158)))
 (let (($x359 (bvule rows ?x160)))
 (not $x359)))))
(assert
 (let ((?x71 (concat (_ bv0 5) bx)))
(let ((?x72 (bvmul (_ bv32 13) ?x71)))
(let (($x19355 (bvule cols ?x72)))
(not $x19355)))))
(check-sat)
