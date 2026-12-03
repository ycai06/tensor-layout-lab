from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from layoutlab.evidence import save
from layoutlab.oracle import check_point,replay_refutation
from layoutlab.replay import replay
from layoutlab.verify import verify
from research.vector_access import qkv_bytes,vectors


def read(offset,scale=1,width=1,storage="s"):
    return {"view":{"shape":[1],"storage":storage,"offset":offset},
            "element_bytes":scale,"access_bytes":width}


class FootprintChecks(unittest.TestCase):
    def check(self,spec,expected):
        result=verify(spec)
        self.assertEqual(result.status,expected,result.reason)
        if expected=="refuted":
            self.assertTrue(replay_refutation(spec,result.witness))
        return result

    def test_half_open_boundaries_and_mixed_element_sizes(self):
        left=read(1,4,4)
        spec={"check":"byte_disjoint","left":left,"right":read(4,2,2)}
        self.check(spec,"proved")
        self.assertTrue(check_point(spec,{}))
        spec["right"]["origin_bytes"]=-1
        result=self.check(spec,"refuted")
        self.assertEqual(result.witness["intersection"],[7,8])
        spec["right"]["view"]["storage"]="separate"
        self.check(spec,"proved")

    def test_vector_body_and_alignment_are_distinct(self):
        for full,padded,outcomes in [(False,False,("refuted","refuted","refuted")),
                                     (True,False,("proved","proved","refuted")),
                                     (True,True,("proved","proved","proved"))]:
            for spec,status in zip(vectors(full,padded).values(),outcomes,strict=True):
                self.check(spec,status)

    def test_negative_stride_offset_and_all_masked_views(self):
        desc={"view":{"shape":[3],"strides":[-1],"offset":2},"element_bytes":8,"access_bytes":8}
        self.check({"check":"byte_bounds","access":desc,"capacity_bytes":24},"proved")
        self.check({"check":"byte_unique","access":desc},"proved")
        desc["view"]["ops"]=[{"op":"pad","axis":0,"left":1,"right":0},
                            {"op":"slice","axis":0,"start":0,"step":1,"count":1}]
        self.check({"check":"byte_bounds","access":desc,"capacity_bytes":0},"proved")

    def test_alignment_residue_and_symbolic_invalid_instance(self):
        self.check({"check":"byte_aligned","access":read(1,4,4),"alignment":16,"base_residue":12},"proved")
        spec={"check":"byte_aligned","access":read(1,4,4),"parameters":{"A":[0,16]},"alignment":"A"}
        result=self.check(spec,"invalid")
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"bundle"
            save(path,spec,result,3000)
            self.assertEqual(replay(path)["replay"],"verified")

    def test_overlapping_packed_projection_mutation(self):
        self.check(qkv_bytes(False),"proved")
        spec=qkv_bytes(True)
        result=self.check(spec,"refuted")
        wrong=deepcopy(result.witness)
        wrong["intersection"][1]+=1
        self.assertFalse(replay_refutation(spec,wrong))
