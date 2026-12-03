import importlib.util
import json
from pathlib import Path
import unittest
from layoutlab.oracle import replay_refutation
from layoutlab.rectangle import at,collision


class RectangleTests(unittest.TestCase):
    def test_degenerate_strides(self):
        self.assertIsNone(collision(1,1,0,0))
        for h,w,a,b in [(1,2,0,0),(2,1,0,7),(1,2,3,0),(7,3,-2,-6)]:
            left,right=collision(h,w,a,b)
            self.assertNotEqual(left,right)
            self.assertEqual(left[0]*a+left[1]*b,right[0]*a+right[1]*b)

    def test_permuted_symbolic_witness(self):
        s={"check":"injective","parameters":{"N":[1,None]},
           "layout":{"shape":[2,"N"],"strides":[2,1],"offset":-4,
                     "ops":[{"op":"permute","order":[1,0]}]}}
        self.assertTrue(replay_refutation(s,at(s,{"N":3})["witness"]))
        self.assertEqual(at(s,{"N":2})["status"],"proved")

    @unittest.skipUnless(importlib.util.find_spec("islpy"),"optional ISL backend")
    def test_modular_separation(self):
        from layoutlab.polyhedral import verify_polyhedral
        s=json.loads(Path("examples/residue-pitch.json").read_text())
        result=verify_polyhedral(s)
        self.assertEqual(result["pieces"]["residues mod 4"],1)
        s["layout"]["strides"][0]=["*","N","N"]
        self.assertTrue(replay_refutation(s,verify_polyhedral(s)["witness"]))
