from pathlib import Path
import tempfile
import unittest

from layoutlab.evidence import save
from layoutlab.layout import SpecError
from layoutlab.oracle import check_point,replay_refutation
from layoutlab.replay import replay
from layoutlab.verify import verify
from research.causal_masks import check,views
from research.vector_partition import models


def masked(root,predicate):
    return dict(root,ops=[{"op":"mask","predicate":predicate}])


class MaskChecks(unittest.TestCase):
    def test_mask_numeric_grammar_and_stage_coordinates(self):
        root={"shape":[8]}
        a=masked(root,["=",["mod",["-",["idx",0],3],4],2])
        b=masked(root,["or",["=",["idx",0],1],["=",["idx",0],5]])
        result=verify({"check":"equivalent","left":a,"right":b})
        self.assertEqual(result.status,"proved")
        for bad in (["idx",0],["<",["idx",2],0],["<",["div",1,0],1],
                    ["and",True,1],["<",["idx",True],1],["<",True,1]):
            with self.assertRaises(SpecError):
                verify({"check":"injective","layout":masked(root,bad)})

    def test_causal_move_across_non_square_tiles(self):
        for pair in (views(),views(window=2)):
            self.assertEqual(verify(check(*pair)).status,"proved")
        spec=check(*views(False))
        result=verify(spec)
        self.assertTrue(replay_refutation(spec,result.witness))
        self.assertEqual(verify(dict(spec,where=[["=","Q","K"]])).status,"proved")

    def test_zero_owners_is_allowed_for_all_masked_target(self):
        root={"shape":[7]}
        spec={"check":"partition","target":masked(root,False),"pieces":[]}
        self.assertEqual(verify(spec).status,"proved")
        self.assertTrue(check_point(spec,{}))

    def test_all_partition_failure_modes(self):
        root={"shape":[2]}
        off=masked(root,False)
        for target,pieces,why in [(root,[],"target read has no owner"),
                                  (root,[root,root],"target read has multiple owners"),
                                  (off,[root],"read outside target mask"),
                                  (root,[dict(root,offset=1)],"owner reads a different element"),
                                  (root,[{"shape":[2,1]}],"piece shape mismatch")]:
            spec={"check":"partition","target":target,"pieces":pieces}
            result=verify(spec)
            self.assertEqual(result.reason,why)
            self.assertTrue(replay_refutation(spec,result.witness))
            self.assertFalse(check_point(spec,{}))
            with tempfile.TemporaryDirectory() as tmp:
                path=Path(tmp)/"case"
                save(path,spec,result,3000)
                self.assertEqual(replay(path)["replay"],"verified")

    def test_vector_ownership_for_unbounded_sizes(self):
        cases=models()
        self.assertEqual(verify(cases["exact"]).status,"proved")
        result=verify(cases["overlapping-peels"])
        self.assertEqual(result.reason,"target read has multiple owners")
        self.assertTrue(replay_refutation(cases["overlapping-peels"],result.witness))
