import importlib.util
import json
from pathlib import Path
import unittest

from layoutlab.oracle import replay_refutation


@unittest.skipUnless(importlib.util.find_spec("islpy"), "optional islpy backend")
class PolyhedralTests(unittest.TestCase):
    def check(self, spec, **kwargs):
        from layoutlab.polyhedral import verify_polyhedral
        return verify_polyhedral(spec,**kwargs)

    def test_unbounded_common_dense_root(self):
        spec = json.loads(Path("examples/causal-tiled.json").read_text())
        self.assertEqual(self.check(spec)["status"],"proved")
        wrong = json.loads(Path("examples/causal-top-left.json").read_text())
        self.assertTrue(replay_refutation(wrong,self.check(wrong)["witness"]))

    def test_mask_only_and_observable_shape(self):
        l = dict(shape=["N"],offset=1)
        r = dict(shape=["N"],offset=2,storage="B")
        s = dict(check="equivalent",parameters={"N":[1,None]},left=l,right=r)
        self.assertEqual(self.check(s,masks_only=True)["status"],"proved")
        self.assertTrue(replay_refutation(s,self.check(s)["witness"]))
        for layout in (l,r): layout["ops"] = [{"op":"mask","predicate":False}]
        self.assertEqual(self.check(s)["status"],"proved")
        r["shape"] = [["+",1,"N"]]
        self.assertTrue(replay_refutation(s,self.check(s)["witness"]))

    def test_nonvacuity_and_invalid_slice(self):
        s = dict(check="injective",parameters={"N":[1,None]},
                 layout=dict(shape=["N"],ops=[dict(op="slice",axis=0,start=0,step=1,count=2)]))
        self.assertEqual(self.check(s)["witness"],{"N":1})
        s["where"] = [["<","N",1]]
        self.assertEqual(self.check(s)["status"],"invalid")

    def test_operation_budget_and_nonlinearity(self):
        s = json.loads(Path("examples/qkv-correct.json").read_text())
        self.assertEqual(self.check(s)["status"],"proved")
        self.assertEqual(self.check(s,masks_only=True)["status"],"proved")
        self.assertEqual(self.check(s,max_operations=1)["status"],"unknown")

    def test_negative_slice_and_replicated_alias(self):
        s = dict(check="injective",parameters={"N":[1,None]},layout=dict(shape=["N",1],ops=[
            dict(op="slice",axis=0,start=["-","N",1],step=-1,count="N"),
            dict(op="broadcast",axis=1,size=3)]))
        result = self.check(s)
        self.assertTrue(replay_refutation(s,result["witness"]))


    def test_integral_face_split_for_guarded_polynomial_bounds(self):
        s = json.loads(Path("examples/modular-guard-bounds.json").read_text())
        self.assertEqual(self.check(s)["status"], "proved")
        for remove_mask in (False, True):
            changed = json.loads(json.dumps(s))
            if remove_mask:
                changed["layout"]["ops"].pop(0)
            else:
                changed["layout"]["offset"] -= 4
            answer = self.check(changed)
            self.assertEqual(answer["status"], "refuted")
            self.assertTrue(replay_refutation(changed, answer["witness"]))
