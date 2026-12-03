; benchmark generated from python API
(set-info :status unknown)
(declare-fun offer_0_0_3 () Bool)
(declare-fun offer_0_0_2 () Bool)
(declare-fun offer_0_2_2 () Bool)
(declare-fun read_0_1_2 () Bool)
(declare-fun read_0_2_3 () Bool)
(assert
 (or (not offer_0_0_2) (not offer_0_0_3)))
(assert
 (=> read_0_1_2 (or offer_0_0_2 offer_0_2_2)))
(assert
 (=> read_0_2_3 (or offer_0_0_3)))
(assert
 (or read_0_1_2))
(assert
 (or read_0_2_3))
(check-sat)
