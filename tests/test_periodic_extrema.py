import unittest
from layoutlab.periodic_extrema import extrema


class PeriodicExtremaTests(unittest.TestCase):
    def test_partial_residue_with_negative_and_zero_strides(self):
        v={"shape":[5,7],"strides":[-9,0],"offset":11,
           "ops":[{"op":"mask","predicate":["=",["mod",["idx",1],4],2]},
                  {"op":"permute","order":[1,0]}]}
        r,_=extrema(v,{},[4,1])
        self.assertEqual(r["minimum"],{"index":[2,4],"address":-25})
        self.assertEqual(r["maximum"]["address"],11)
        self.assertIn(r["maximum"]["index"],([2,0],[6,0]))
        self.assertEqual(r["live_cells"],10)

    def test_bad_period_has_a_mask_witness_and_limit_is_explicit(self):
        v={"shape":[100,100],"ops":[{"op":"mask","predicate":["=",["mod",["idx",0],3],2]}]}
        r,q=extrema(v,{},[1,1])
        self.assertEqual(r["status"],"period_mismatch")
        self.assertEqual(r["index"][0]%3,2)
        self.assertEqual(r["representative"],[0,0])
        self.assertIn("check-sat",q)
        r,q=extrema(v,{},[100,100])
        self.assertEqual(r["status"],"unknown")
        self.assertIsNone(q)
