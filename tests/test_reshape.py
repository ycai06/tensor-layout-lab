import copy
import unittest
from layoutlab.reshape import synthesize,replay_reshape
from layoutlab.reshape_oracle import enumerate_reshape
from layoutlab.verify import verify
from research.reshape_cases import symbolic


class ReshapeTests(unittest.TestCase):
    def test_empty_scalar_and_signed_stride(self):
        for source,target,expected in [({"shape":[3,0,1],"strides":[9,-5,2]},[0,8],[0,0]),
                                      ({"shape":[]},[1,1],[0,0]),
                                      ({"shape":[2,3],"strides":[-3,-1]},[6],[-1])]:
            spec={"check":"reshape_view","source":source,"target_shape":target}
            self.assertEqual(synthesize(spec,{})["strides"],expected)
            self.assertTrue(enumerate_reshape(spec,{})["possible"])

    def test_missing_boundary_refutation_is_independent_of_tensor_size(self):
        n=10**30+7
        spec={"check":"reshape_view","source":{"shape":[2,n],"strides":[n+1,1]},"target_shape":[2*n]}
        w=synthesize(spec,{})["witness"]
        self.assertEqual(w["flat"],n)
        self.assertTrue(replay_reshape(spec,w))
        altered=copy.deepcopy(w)
        altered["unit_probes"][0]["address"]+=1
        self.assertFalse(replay_reshape(spec,altered))

    def test_symbolic_disappearing_boundary(self):
        specs=symbolic()
        for k in ("symbolic-singleton","size-one-conditional","product-condition"):
            self.assertEqual(verify(specs[k]).status,"proved")
        result=verify(specs["one-gap"])
        self.assertEqual(result.status,"refuted")
        self.assertTrue(replay_reshape(specs["one-gap"],result.witness))
