; benchmark generated from python API
(set-info :status unknown)
(declare-fun offer_0_0_1 () Bool)
(declare-fun offer_0_0_0 () Bool)
(declare-fun offer_0_1_3 () Bool)
(declare-fun offer_0_1_2 () Bool)
(declare-fun read_0_0_3 () Bool)
(declare-fun read_0_2_0 () Bool)
(declare-fun read_0_2_2 () Bool)
(declare-fun read_0_3_1 () Bool)
(declare-fun read_0_3_2 () Bool)
(declare-fun offer_1_0_1 () Bool)
(declare-fun offer_1_0_0 () Bool)
(declare-fun offer_1_1_3 () Bool)
(declare-fun offer_1_1_2 () Bool)
(declare-fun read_1_0_3 () Bool)
(declare-fun read_1_2_0 () Bool)
(declare-fun read_1_2_2 () Bool)
(declare-fun read_1_3_1 () Bool)
(declare-fun read_1_3_2 () Bool)
(assert
 (or (not offer_0_0_0) (not offer_0_0_1)))
(assert
 (or (not offer_0_1_2) (not offer_0_1_3)))
(assert
 (=> read_0_0_3 (or offer_0_1_3)))
(assert
 (=> read_0_2_0 (or offer_0_0_0)))
(assert
 (let (($x43 (or offer_0_1_2)))
 (=> read_0_2_2 $x43)))
(assert
 (let (($x45 (not read_0_2_2)))
 (let (($x40 (not read_0_2_0)))
 (or $x40 $x45))))
(assert
 (=> read_0_3_1 (or offer_0_0_1)))
(assert
 (let (($x43 (or offer_0_1_2)))
 (=> read_0_3_2 $x43)))
(assert
 (let (($x55 (not read_0_3_2)))
 (let (($x51 (not read_0_3_1)))
 (or $x51 $x55))))
(assert
 (or (not offer_1_0_0) (not offer_1_0_1)))
(assert
 (or (not offer_1_1_2) (not offer_1_1_3)))
(assert
 (=> read_1_0_3 (or offer_1_1_3)))
(assert
 (=> read_1_2_0 (or offer_1_0_0)))
(assert
 (let (($x79 (or offer_1_1_2)))
 (=> read_1_2_2 $x79)))
(assert
 (let (($x81 (not read_1_2_2)))
 (let (($x76 (not read_1_2_0)))
 (or $x76 $x81))))
(assert
 (=> read_1_3_1 (or offer_1_0_1)))
(assert
 (let (($x79 (or offer_1_1_2)))
 (=> read_1_3_2 $x79)))
(assert
 (let (($x91 (not read_1_3_2)))
 (let (($x87 (not read_1_3_1)))
 (or $x87 $x91))))
(assert
 (or read_0_0_3 read_1_0_3))
(assert
 (or read_0_2_0 read_1_2_0))
(assert
 (or read_0_2_2 read_1_2_2))
(assert
 (or read_0_3_1 read_1_3_1))
(assert
 (or read_0_3_2 read_1_3_2))
(check-sat)
