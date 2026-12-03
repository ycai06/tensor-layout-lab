; benchmark generated from python API
(set-info :status unknown)
(declare-fun offer_0_0_0 () Bool)
(declare-fun offer_0_0_1 () Bool)
(declare-fun offer_0_0_2 () Bool)
(declare-fun offer_0_0_3 () Bool)
(declare-fun read_0_0_1 () Bool)
(declare-fun read_0_0_0 () Bool)
(declare-fun read_0_0_2 () Bool)
(declare-fun read_0_0_3 () Bool)
(declare-fun offer_0_1_0 () Bool)
(declare-fun offer_0_1_1 () Bool)
(declare-fun offer_0_1_2 () Bool)
(declare-fun offer_0_1_3 () Bool)
(declare-fun read_0_1_1 () Bool)
(declare-fun read_0_1_0 () Bool)
(declare-fun read_0_1_2 () Bool)
(declare-fun read_0_1_3 () Bool)
(declare-fun offer_0_2_0 () Bool)
(declare-fun offer_0_2_1 () Bool)
(declare-fun offer_0_2_2 () Bool)
(declare-fun offer_0_2_3 () Bool)
(declare-fun read_0_2_1 () Bool)
(declare-fun read_0_2_0 () Bool)
(declare-fun read_0_2_2 () Bool)
(declare-fun read_0_2_3 () Bool)
(declare-fun offer_0_3_0 () Bool)
(declare-fun offer_0_3_1 () Bool)
(declare-fun offer_0_3_2 () Bool)
(declare-fun offer_0_3_3 () Bool)
(declare-fun read_0_3_1 () Bool)
(declare-fun read_0_3_0 () Bool)
(declare-fun read_0_3_2 () Bool)
(declare-fun read_0_3_3 () Bool)
(declare-fun held_1_0_0 () Bool)
(declare-fun held_1_1_0 () Bool)
(declare-fun held_1_2_0 () Bool)
(declare-fun held_1_3_0 () Bool)
(declare-fun held_1_0_1 () Bool)
(declare-fun held_1_1_1 () Bool)
(declare-fun held_1_2_1 () Bool)
(declare-fun held_1_3_1 () Bool)
(declare-fun held_1_0_2 () Bool)
(declare-fun held_1_1_2 () Bool)
(declare-fun held_1_2_2 () Bool)
(declare-fun held_1_3_2 () Bool)
(declare-fun held_1_0_3 () Bool)
(declare-fun held_1_1_3 () Bool)
(declare-fun held_1_2_3 () Bool)
(declare-fun held_1_3_3 () Bool)
(declare-fun offer_1_0_0 () Bool)
(declare-fun offer_1_0_1 () Bool)
(declare-fun offer_1_0_2 () Bool)
(declare-fun offer_1_0_3 () Bool)
(declare-fun read_1_0_1 () Bool)
(declare-fun read_1_0_0 () Bool)
(declare-fun read_1_0_2 () Bool)
(declare-fun read_1_0_3 () Bool)
(declare-fun offer_1_1_0 () Bool)
(declare-fun offer_1_1_1 () Bool)
(declare-fun offer_1_1_2 () Bool)
(declare-fun offer_1_1_3 () Bool)
(declare-fun read_1_1_1 () Bool)
(declare-fun read_1_1_0 () Bool)
(declare-fun read_1_1_2 () Bool)
(declare-fun read_1_1_3 () Bool)
(declare-fun offer_1_2_0 () Bool)
(declare-fun offer_1_2_1 () Bool)
(declare-fun offer_1_2_2 () Bool)
(declare-fun offer_1_2_3 () Bool)
(declare-fun read_1_2_1 () Bool)
(declare-fun read_1_2_0 () Bool)
(declare-fun read_1_2_2 () Bool)
(declare-fun read_1_2_3 () Bool)
(declare-fun offer_1_3_0 () Bool)
(declare-fun offer_1_3_1 () Bool)
(declare-fun offer_1_3_2 () Bool)
(declare-fun offer_1_3_3 () Bool)
(declare-fun read_1_3_1 () Bool)
(declare-fun read_1_3_0 () Bool)
(declare-fun read_1_3_2 () Bool)
(declare-fun read_1_3_3 () Bool)
(declare-fun held_2_0_0 () Bool)
(declare-fun held_2_1_0 () Bool)
(declare-fun held_2_2_0 () Bool)
(declare-fun held_2_3_0 () Bool)
(declare-fun held_2_0_1 () Bool)
(declare-fun held_2_1_1 () Bool)
(declare-fun held_2_2_1 () Bool)
(declare-fun held_2_3_1 () Bool)
(declare-fun held_2_0_2 () Bool)
(declare-fun held_2_1_2 () Bool)
(declare-fun held_2_2_2 () Bool)
(declare-fun held_2_3_2 () Bool)
(declare-fun held_2_0_3 () Bool)
(declare-fun held_2_1_3 () Bool)
(declare-fun held_2_2_3 () Bool)
(declare-fun held_2_3_3 () Bool)
(assert
 (=> offer_0_0_0 true))
(assert
 (=> offer_0_0_1 true))
(assert
 (=> offer_0_0_2 false))
(assert
 (=> offer_0_0_3 false))
(assert
 (let (($x37 (not offer_0_0_1)))
 (let (($x36 (not offer_0_0_0)))
 (or $x36 $x37))))
(assert
 (let (($x40 (not read_0_0_1)))
 (let (($x39 (not read_0_0_0)))
 (or $x39 $x40))))
(assert
 (let (($x30 (not offer_0_0_2)))
 (let (($x36 (not offer_0_0_0)))
 (or $x36 $x30))))
(assert
 (let (($x43 (not read_0_0_2)))
 (let (($x39 (not read_0_0_0)))
 (or $x39 $x43))))
(assert
 (let (($x34 (not offer_0_0_3)))
 (let (($x36 (not offer_0_0_0)))
 (or $x36 $x34))))
(assert
 (let (($x46 (not read_0_0_3)))
 (let (($x39 (not read_0_0_0)))
 (or $x39 $x46))))
(assert
 (let (($x30 (not offer_0_0_2)))
 (let (($x37 (not offer_0_0_1)))
 (or $x37 $x30))))
(assert
 (let (($x43 (not read_0_0_2)))
 (let (($x40 (not read_0_0_1)))
 (or $x40 $x43))))
(assert
 (let (($x34 (not offer_0_0_3)))
 (let (($x37 (not offer_0_0_1)))
 (or $x37 $x34))))
(assert
 (let (($x46 (not read_0_0_3)))
 (let (($x40 (not read_0_0_1)))
 (or $x40 $x46))))
(assert
 (let (($x34 (not offer_0_0_3)))
 (let (($x30 (not offer_0_0_2)))
 (or $x30 $x34))))
(assert
 (let (($x46 (not read_0_0_3)))
 (let (($x43 (not read_0_0_2)))
 (or $x43 $x46))))
(assert
 (=> offer_0_1_0 false))
(assert
 (=> offer_0_1_1 false))
(assert
 (=> offer_0_1_2 true))
(assert
 (=> offer_0_1_3 true))
(assert
 (let (($x60 (not offer_0_1_1)))
 (let (($x56 (not offer_0_1_0)))
 (or $x56 $x60))))
(assert
 (let (($x70 (not read_0_1_1)))
 (let (($x69 (not read_0_1_0)))
 (or $x69 $x70))))
(assert
 (let (($x72 (not offer_0_1_2)))
 (let (($x56 (not offer_0_1_0)))
 (or $x56 $x72))))
(assert
 (let (($x74 (not read_0_1_2)))
 (let (($x69 (not read_0_1_0)))
 (or $x69 $x74))))
(assert
 (let (($x76 (not offer_0_1_3)))
 (let (($x56 (not offer_0_1_0)))
 (or $x56 $x76))))
(assert
 (let (($x78 (not read_0_1_3)))
 (let (($x69 (not read_0_1_0)))
 (or $x69 $x78))))
(assert
 (let (($x72 (not offer_0_1_2)))
 (let (($x60 (not offer_0_1_1)))
 (or $x60 $x72))))
(assert
 (let (($x74 (not read_0_1_2)))
 (let (($x70 (not read_0_1_1)))
 (or $x70 $x74))))
(assert
 (let (($x76 (not offer_0_1_3)))
 (let (($x60 (not offer_0_1_1)))
 (or $x60 $x76))))
(assert
 (let (($x78 (not read_0_1_3)))
 (let (($x70 (not read_0_1_1)))
 (or $x70 $x78))))
(assert
 (let (($x76 (not offer_0_1_3)))
 (let (($x72 (not offer_0_1_2)))
 (or $x72 $x76))))
(assert
 (let (($x78 (not read_0_1_3)))
 (let (($x74 (not read_0_1_2)))
 (or $x74 $x78))))
(assert
 (=> offer_0_2_0 false))
(assert
 (=> offer_0_2_1 false))
(assert
 (=> offer_0_2_2 false))
(assert
 (=> offer_0_2_3 false))
(assert
 (let (($x92 (not offer_0_2_1)))
 (let (($x88 (not offer_0_2_0)))
 (or $x88 $x92))))
(assert
 (let (($x104 (not read_0_2_1)))
 (let (($x103 (not read_0_2_0)))
 (or $x103 $x104))))
(assert
 (let (($x96 (not offer_0_2_2)))
 (let (($x88 (not offer_0_2_0)))
 (or $x88 $x96))))
(assert
 (let (($x107 (not read_0_2_2)))
 (let (($x103 (not read_0_2_0)))
 (or $x103 $x107))))
(assert
 (let (($x100 (not offer_0_2_3)))
 (let (($x88 (not offer_0_2_0)))
 (or $x88 $x100))))
(assert
 (let (($x110 (not read_0_2_3)))
 (let (($x103 (not read_0_2_0)))
 (or $x103 $x110))))
(assert
 (let (($x96 (not offer_0_2_2)))
 (let (($x92 (not offer_0_2_1)))
 (or $x92 $x96))))
(assert
 (let (($x107 (not read_0_2_2)))
 (let (($x104 (not read_0_2_1)))
 (or $x104 $x107))))
(assert
 (let (($x100 (not offer_0_2_3)))
 (let (($x92 (not offer_0_2_1)))
 (or $x92 $x100))))
(assert
 (let (($x110 (not read_0_2_3)))
 (let (($x104 (not read_0_2_1)))
 (or $x104 $x110))))
(assert
 (let (($x100 (not offer_0_2_3)))
 (let (($x96 (not offer_0_2_2)))
 (or $x96 $x100))))
(assert
 (let (($x110 (not read_0_2_3)))
 (let (($x107 (not read_0_2_2)))
 (or $x107 $x110))))
(assert
 (=> offer_0_3_0 false))
(assert
 (=> offer_0_3_1 false))
(assert
 (=> offer_0_3_2 false))
(assert
 (=> offer_0_3_3 false))
(assert
 (let (($x124 (not offer_0_3_1)))
 (let (($x120 (not offer_0_3_0)))
 (or $x120 $x124))))
(assert
 (let (($x136 (not read_0_3_1)))
 (let (($x135 (not read_0_3_0)))
 (or $x135 $x136))))
(assert
 (let (($x128 (not offer_0_3_2)))
 (let (($x120 (not offer_0_3_0)))
 (or $x120 $x128))))
(assert
 (let (($x139 (not read_0_3_2)))
 (let (($x135 (not read_0_3_0)))
 (or $x135 $x139))))
(assert
 (let (($x132 (not offer_0_3_3)))
 (let (($x120 (not offer_0_3_0)))
 (or $x120 $x132))))
(assert
 (let (($x142 (not read_0_3_3)))
 (let (($x135 (not read_0_3_0)))
 (or $x135 $x142))))
(assert
 (let (($x128 (not offer_0_3_2)))
 (let (($x124 (not offer_0_3_1)))
 (or $x124 $x128))))
(assert
 (let (($x139 (not read_0_3_2)))
 (let (($x136 (not read_0_3_1)))
 (or $x136 $x139))))
(assert
 (let (($x132 (not offer_0_3_3)))
 (let (($x124 (not offer_0_3_1)))
 (or $x124 $x132))))
(assert
 (let (($x142 (not read_0_3_3)))
 (let (($x136 (not read_0_3_1)))
 (or $x136 $x142))))
(assert
 (let (($x132 (not offer_0_3_3)))
 (let (($x128 (not offer_0_3_2)))
 (or $x128 $x132))))
(assert
 (let (($x142 (not read_0_3_3)))
 (let (($x139 (not read_0_3_2)))
 (or $x139 $x142))))
(assert
 (let (($x150 (or offer_0_0_0 offer_0_1_0 offer_0_2_0 offer_0_3_0)))
 (=> read_0_0_0 $x150)))
(assert
 (= held_1_0_0 (or true read_0_0_0)))
(assert
 (let (($x150 (or offer_0_0_0 offer_0_1_0 offer_0_2_0 offer_0_3_0)))
 (=> read_0_1_0 $x150)))
(assert
 (= held_1_1_0 (or false read_0_1_0)))
(assert
 (let (($x150 (or offer_0_0_0 offer_0_1_0 offer_0_2_0 offer_0_3_0)))
 (=> read_0_2_0 $x150)))
(assert
 (= held_1_2_0 (or false read_0_2_0)))
(assert
 (let (($x150 (or offer_0_0_0 offer_0_1_0 offer_0_2_0 offer_0_3_0)))
 (=> read_0_3_0 $x150)))
(assert
 (= held_1_3_0 (or false read_0_3_0)))
(assert
 (let (($x174 (or offer_0_0_1 offer_0_1_1 offer_0_2_1 offer_0_3_1)))
 (=> read_0_0_1 $x174)))
(assert
 (= held_1_0_1 (or true read_0_0_1)))
(assert
 (let (($x174 (or offer_0_0_1 offer_0_1_1 offer_0_2_1 offer_0_3_1)))
 (=> read_0_1_1 $x174)))
(assert
 (= held_1_1_1 (or false read_0_1_1)))
(assert
 (let (($x174 (or offer_0_0_1 offer_0_1_1 offer_0_2_1 offer_0_3_1)))
 (=> read_0_2_1 $x174)))
(assert
 (= held_1_2_1 (or false read_0_2_1)))
(assert
 (let (($x174 (or offer_0_0_1 offer_0_1_1 offer_0_2_1 offer_0_3_1)))
 (=> read_0_3_1 $x174)))
(assert
 (= held_1_3_1 (or false read_0_3_1)))
(assert
 (let (($x198 (or offer_0_0_2 offer_0_1_2 offer_0_2_2 offer_0_3_2)))
 (=> read_0_0_2 $x198)))
(assert
 (= held_1_0_2 (or false read_0_0_2)))
(assert
 (let (($x198 (or offer_0_0_2 offer_0_1_2 offer_0_2_2 offer_0_3_2)))
 (=> read_0_1_2 $x198)))
(assert
 (= held_1_1_2 (or true read_0_1_2)))
(assert
 (let (($x198 (or offer_0_0_2 offer_0_1_2 offer_0_2_2 offer_0_3_2)))
 (=> read_0_2_2 $x198)))
(assert
 (= held_1_2_2 (or false read_0_2_2)))
(assert
 (let (($x198 (or offer_0_0_2 offer_0_1_2 offer_0_2_2 offer_0_3_2)))
 (=> read_0_3_2 $x198)))
(assert
 (= held_1_3_2 (or false read_0_3_2)))
(assert
 (let (($x222 (or offer_0_0_3 offer_0_1_3 offer_0_2_3 offer_0_3_3)))
 (=> read_0_0_3 $x222)))
(assert
 (= held_1_0_3 (or false read_0_0_3)))
(assert
 (let (($x222 (or offer_0_0_3 offer_0_1_3 offer_0_2_3 offer_0_3_3)))
 (=> read_0_1_3 $x222)))
(assert
 (= held_1_1_3 (or true read_0_1_3)))
(assert
 (let (($x222 (or offer_0_0_3 offer_0_1_3 offer_0_2_3 offer_0_3_3)))
 (=> read_0_2_3 $x222)))
(assert
 (= held_1_2_3 (or false read_0_2_3)))
(assert
 (let (($x222 (or offer_0_0_3 offer_0_1_3 offer_0_2_3 offer_0_3_3)))
 (=> read_0_3_3 $x222)))
(assert
 (= held_1_3_3 (or false read_0_3_3)))
(assert
 (=> offer_1_0_0 held_1_0_0))
(assert
 (=> offer_1_0_1 held_1_0_1))
(assert
 (=> offer_1_0_2 held_1_0_2))
(assert
 (=> offer_1_0_3 held_1_0_3))
(assert
 (let (($x253 (not offer_1_0_1)))
 (let (($x248 (not offer_1_0_0)))
 (or $x248 $x253))))
(assert
 (let (($x268 (not read_1_0_1)))
 (let (($x267 (not read_1_0_0)))
 (or $x267 $x268))))
(assert
 (let (($x258 (not offer_1_0_2)))
 (let (($x248 (not offer_1_0_0)))
 (or $x248 $x258))))
(assert
 (let (($x271 (not read_1_0_2)))
 (let (($x267 (not read_1_0_0)))
 (or $x267 $x271))))
(assert
 (let (($x263 (not offer_1_0_3)))
 (let (($x248 (not offer_1_0_0)))
 (or $x248 $x263))))
(assert
 (let (($x274 (not read_1_0_3)))
 (let (($x267 (not read_1_0_0)))
 (or $x267 $x274))))
(assert
 (let (($x258 (not offer_1_0_2)))
 (let (($x253 (not offer_1_0_1)))
 (or $x253 $x258))))
(assert
 (let (($x271 (not read_1_0_2)))
 (let (($x268 (not read_1_0_1)))
 (or $x268 $x271))))
(assert
 (let (($x263 (not offer_1_0_3)))
 (let (($x253 (not offer_1_0_1)))
 (or $x253 $x263))))
(assert
 (let (($x274 (not read_1_0_3)))
 (let (($x268 (not read_1_0_1)))
 (or $x268 $x274))))
(assert
 (let (($x263 (not offer_1_0_3)))
 (let (($x258 (not offer_1_0_2)))
 (or $x258 $x263))))
(assert
 (let (($x274 (not read_1_0_3)))
 (let (($x271 (not read_1_0_2)))
 (or $x271 $x274))))
(assert
 (=> offer_1_1_0 held_1_1_0))
(assert
 (=> offer_1_1_1 held_1_1_1))
(assert
 (=> offer_1_1_2 held_1_1_2))
(assert
 (=> offer_1_1_3 held_1_1_3))
(assert
 (let (($x289 (not offer_1_1_1)))
 (let (($x284 (not offer_1_1_0)))
 (or $x284 $x289))))
(assert
 (let (($x304 (not read_1_1_1)))
 (let (($x303 (not read_1_1_0)))
 (or $x303 $x304))))
(assert
 (let (($x294 (not offer_1_1_2)))
 (let (($x284 (not offer_1_1_0)))
 (or $x284 $x294))))
(assert
 (let (($x307 (not read_1_1_2)))
 (let (($x303 (not read_1_1_0)))
 (or $x303 $x307))))
(assert
 (let (($x299 (not offer_1_1_3)))
 (let (($x284 (not offer_1_1_0)))
 (or $x284 $x299))))
(assert
 (let (($x310 (not read_1_1_3)))
 (let (($x303 (not read_1_1_0)))
 (or $x303 $x310))))
(assert
 (let (($x294 (not offer_1_1_2)))
 (let (($x289 (not offer_1_1_1)))
 (or $x289 $x294))))
(assert
 (let (($x307 (not read_1_1_2)))
 (let (($x304 (not read_1_1_1)))
 (or $x304 $x307))))
(assert
 (let (($x299 (not offer_1_1_3)))
 (let (($x289 (not offer_1_1_1)))
 (or $x289 $x299))))
(assert
 (let (($x310 (not read_1_1_3)))
 (let (($x304 (not read_1_1_1)))
 (or $x304 $x310))))
(assert
 (let (($x299 (not offer_1_1_3)))
 (let (($x294 (not offer_1_1_2)))
 (or $x294 $x299))))
(assert
 (let (($x310 (not read_1_1_3)))
 (let (($x307 (not read_1_1_2)))
 (or $x307 $x310))))
(assert
 (=> offer_1_2_0 held_1_2_0))
(assert
 (=> offer_1_2_1 held_1_2_1))
(assert
 (=> offer_1_2_2 held_1_2_2))
(assert
 (=> offer_1_2_3 held_1_2_3))
(assert
 (let (($x325 (not offer_1_2_1)))
 (let (($x320 (not offer_1_2_0)))
 (or $x320 $x325))))
(assert
 (let (($x340 (not read_1_2_1)))
 (let (($x339 (not read_1_2_0)))
 (or $x339 $x340))))
(assert
 (let (($x330 (not offer_1_2_2)))
 (let (($x320 (not offer_1_2_0)))
 (or $x320 $x330))))
(assert
 (let (($x343 (not read_1_2_2)))
 (let (($x339 (not read_1_2_0)))
 (or $x339 $x343))))
(assert
 (let (($x335 (not offer_1_2_3)))
 (let (($x320 (not offer_1_2_0)))
 (or $x320 $x335))))
(assert
 (let (($x346 (not read_1_2_3)))
 (let (($x339 (not read_1_2_0)))
 (or $x339 $x346))))
(assert
 (let (($x330 (not offer_1_2_2)))
 (let (($x325 (not offer_1_2_1)))
 (or $x325 $x330))))
(assert
 (let (($x343 (not read_1_2_2)))
 (let (($x340 (not read_1_2_1)))
 (or $x340 $x343))))
(assert
 (let (($x335 (not offer_1_2_3)))
 (let (($x325 (not offer_1_2_1)))
 (or $x325 $x335))))
(assert
 (let (($x346 (not read_1_2_3)))
 (let (($x340 (not read_1_2_1)))
 (or $x340 $x346))))
(assert
 (let (($x335 (not offer_1_2_3)))
 (let (($x330 (not offer_1_2_2)))
 (or $x330 $x335))))
(assert
 (let (($x346 (not read_1_2_3)))
 (let (($x343 (not read_1_2_2)))
 (or $x343 $x346))))
(assert
 (=> offer_1_3_0 held_1_3_0))
(assert
 (=> offer_1_3_1 held_1_3_1))
(assert
 (=> offer_1_3_2 held_1_3_2))
(assert
 (=> offer_1_3_3 held_1_3_3))
(assert
 (let (($x361 (not offer_1_3_1)))
 (let (($x356 (not offer_1_3_0)))
 (or $x356 $x361))))
(assert
 (let (($x376 (not read_1_3_1)))
 (let (($x375 (not read_1_3_0)))
 (or $x375 $x376))))
(assert
 (let (($x366 (not offer_1_3_2)))
 (let (($x356 (not offer_1_3_0)))
 (or $x356 $x366))))
(assert
 (let (($x379 (not read_1_3_2)))
 (let (($x375 (not read_1_3_0)))
 (or $x375 $x379))))
(assert
 (let (($x371 (not offer_1_3_3)))
 (let (($x356 (not offer_1_3_0)))
 (or $x356 $x371))))
(assert
 (let (($x382 (not read_1_3_3)))
 (let (($x375 (not read_1_3_0)))
 (or $x375 $x382))))
(assert
 (let (($x366 (not offer_1_3_2)))
 (let (($x361 (not offer_1_3_1)))
 (or $x361 $x366))))
(assert
 (let (($x379 (not read_1_3_2)))
 (let (($x376 (not read_1_3_1)))
 (or $x376 $x379))))
(assert
 (let (($x371 (not offer_1_3_3)))
 (let (($x361 (not offer_1_3_1)))
 (or $x361 $x371))))
(assert
 (let (($x382 (not read_1_3_3)))
 (let (($x376 (not read_1_3_1)))
 (or $x376 $x382))))
(assert
 (let (($x371 (not offer_1_3_3)))
 (let (($x366 (not offer_1_3_2)))
 (or $x366 $x371))))
(assert
 (let (($x382 (not read_1_3_3)))
 (let (($x379 (not read_1_3_2)))
 (or $x379 $x382))))
(assert
 (let (($x390 (or offer_1_0_0 offer_1_1_0 offer_1_2_0 offer_1_3_0)))
 (=> read_1_0_0 $x390)))
(assert
 (= held_2_0_0 (or held_1_0_0 read_1_0_0)))
(assert
 (let (($x390 (or offer_1_0_0 offer_1_1_0 offer_1_2_0 offer_1_3_0)))
 (=> read_1_1_0 $x390)))
(assert
 (= held_2_1_0 (or held_1_1_0 read_1_1_0)))
(assert
 (let (($x390 (or offer_1_0_0 offer_1_1_0 offer_1_2_0 offer_1_3_0)))
 (=> read_1_2_0 $x390)))
(assert
 (= held_2_2_0 (or held_1_2_0 read_1_2_0)))
(assert
 (let (($x390 (or offer_1_0_0 offer_1_1_0 offer_1_2_0 offer_1_3_0)))
 (=> read_1_3_0 $x390)))
(assert
 (= held_2_3_0 (or held_1_3_0 read_1_3_0)))
(assert
 (let (($x411 (or offer_1_0_1 offer_1_1_1 offer_1_2_1 offer_1_3_1)))
 (=> read_1_0_1 $x411)))
(assert
 (= held_2_0_1 (or held_1_0_1 read_1_0_1)))
(assert
 (let (($x411 (or offer_1_0_1 offer_1_1_1 offer_1_2_1 offer_1_3_1)))
 (=> read_1_1_1 $x411)))
(assert
 (= held_2_1_1 (or held_1_1_1 read_1_1_1)))
(assert
 (let (($x411 (or offer_1_0_1 offer_1_1_1 offer_1_2_1 offer_1_3_1)))
 (=> read_1_2_1 $x411)))
(assert
 (= held_2_2_1 (or held_1_2_1 read_1_2_1)))
(assert
 (let (($x411 (or offer_1_0_1 offer_1_1_1 offer_1_2_1 offer_1_3_1)))
 (=> read_1_3_1 $x411)))
(assert
 (= held_2_3_1 (or held_1_3_1 read_1_3_1)))
(assert
 (let (($x432 (or offer_1_0_2 offer_1_1_2 offer_1_2_2 offer_1_3_2)))
 (=> read_1_0_2 $x432)))
(assert
 (= held_2_0_2 (or held_1_0_2 read_1_0_2)))
(assert
 (let (($x432 (or offer_1_0_2 offer_1_1_2 offer_1_2_2 offer_1_3_2)))
 (=> read_1_1_2 $x432)))
(assert
 (= held_2_1_2 (or held_1_1_2 read_1_1_2)))
(assert
 (let (($x432 (or offer_1_0_2 offer_1_1_2 offer_1_2_2 offer_1_3_2)))
 (=> read_1_2_2 $x432)))
(assert
 (= held_2_2_2 (or held_1_2_2 read_1_2_2)))
(assert
 (let (($x432 (or offer_1_0_2 offer_1_1_2 offer_1_2_2 offer_1_3_2)))
 (=> read_1_3_2 $x432)))
(assert
 (= held_2_3_2 (or held_1_3_2 read_1_3_2)))
(assert
 (let (($x453 (or offer_1_0_3 offer_1_1_3 offer_1_2_3 offer_1_3_3)))
 (=> read_1_0_3 $x453)))
(assert
 (= held_2_0_3 (or held_1_0_3 read_1_0_3)))
(assert
 (let (($x453 (or offer_1_0_3 offer_1_1_3 offer_1_2_3 offer_1_3_3)))
 (=> read_1_1_3 $x453)))
(assert
 (= held_2_1_3 (or held_1_1_3 read_1_1_3)))
(assert
 (let (($x453 (or offer_1_0_3 offer_1_1_3 offer_1_2_3 offer_1_3_3)))
 (=> read_1_2_3 $x453)))
(assert
 (= held_2_2_3 (or held_1_2_3 read_1_2_3)))
(assert
 (let (($x453 (or offer_1_0_3 offer_1_1_3 offer_1_2_3 offer_1_3_3)))
 (=> read_1_3_3 $x453)))
(assert
 (= held_2_3_3 (or held_1_3_3 read_1_3_3)))
(assert
 held_2_0_3)
(assert
 held_2_2_0)
(assert
 held_2_2_2)
(assert
 held_2_3_1)
(assert
 held_2_3_2)
(check-sat)
