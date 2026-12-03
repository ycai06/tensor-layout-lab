import copy
import unittest

from layoutlab.layout import SpecError
from layoutlab.oracle import replay_refutation
from layoutlab.point import PointView
from layoutlab.verify import verify
from research.kernel_launch import gelu,norm_gradient


class LaunchChecks(unittest.TestCase):
    def test_grid_and_tail_at_the_abi_boundary(self):
        for spec in (gelu(2**31-256),gelu(2**31-1,"wide"),norm_gradient()):
            result=verify(spec,10000)
            self.assertEqual(result.status,"proved",result.reason)
            self.assertIn("iteration_shape",[q["name"] for q in result.queries])
        spec=gelu(2**31-1)
        spec["parameters"]["N"]=[2**31-255,2**31-255]
        result=verify(spec)
        self.assertEqual(result.witness["phase"],"geometry")
        self.assertTrue(replay_refutation(spec,result.witness))

    def test_missing_threads_and_added_reads(self):
        for spec in (gelu(300,"floor"),gelu(2**31-256,omit_tail=True)):
            result=verify(spec)
            self.assertEqual(result.status,"refuted")
            self.assertTrue(replay_refutation(spec,result.witness))

    def test_geometry_is_parameter_only_and_must_produce_each_axis(self):
        spec=gelu(300)
        spec["geometry"]["instructions"][0]={"id":"n","op":"coord","type":"i32","axis":0}
        with self.assertRaises(SpecError): verify(spec)
        spec=gelu(300)
        spec["geometry"]["shape"].pop()
        result=verify(spec)
        self.assertEqual(result.reason,"iteration shape mismatch")
        self.assertTrue(replay_refutation(spec,result.witness))

    def test_large_pointwise_replay_and_partial_preimages(self):
        n=10**18+7
        v={"shape":[n],"ops":[{"op":"slice","axis":0,"start":n-1,"step":-2,"count":(n+1)//2},
                              {"op":"tile","axis":0,"size":32},
                              {"op":"pad","axis":0,"left":5,"right":1}]}
        t=PointView(v,{})
        self.assertEqual(t.read((5,1)),("tensor",n-3))
        self.assertIsNone(t.read((4,31)))
        self.assertIsNone(t.read((t.shape[0]-1,0)))
        last=(n-1)//2
        self.assertEqual(t.read((5+last//32,last%32)),("tensor",0))
        self.assertIsNone(t.read((5+last//32,last%32+1)))
        with self.assertRaises(ValueError): t.read((t.shape[0],0))

    def test_intermediate_shape_bigger_than_oracle_limit(self):
        view={"shape":[1],"ops":[{"op":"broadcast","axis":0,"size":10**12},
                                 {"op":"slice","axis":0,"start":10**12-2,"step":1,"count":2}]}
        spec={"check":"injective","layout":view}
        result=verify(spec)
        self.assertEqual(result.status,"refuted")
        self.assertTrue(replay_refutation(spec,result.witness))
        altered=copy.deepcopy(result.witness)
        altered["first"]["read"]["element"]+=1
        with self.assertRaises(ValueError):
            replay_refutation(spec,altered)
