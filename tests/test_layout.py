import unittest
from layoutlab.verify import verify
from layoutlab.oracle import replay_refutation,check_point


def eq(left,right,params=None):
    return {"check":"equivalent","parameters":params or {},"left":left,"right":right}


class LayoutProperties(unittest.TestCase):
    def check(self,spec,status):
        r=verify(spec)
        self.assertEqual(r.status,status,r)
        if status=="refuted":
            self.assertTrue(replay_refutation(spec,r.witness))

    def test_all_masked_buffers_and_offsets_unobservable(self):
        pad={"op":"pad","axis":0,"left":2,"right":0}
        take={"op":"slice","axis":0,"start":0,"step":1,"count":2}
        v={"shape":[4],"ops":[pad,take]}
        self.check(eq(v,dict(v,storage="other",offset=999)), "proved")
        self.check({"check":"in_bounds","layout":v,"capacity":0},"proved")

    def test_swizzle_twice(self):
        op={"op":"swizzle","axis":1,"source":0,"bits":3}
        view={"shape":[5,16]}
        self.check(eq(view,dict(view,ops=[op,op])), "proved")
        self.check(eq(view,dict(view,ops=[op])), "refuted")

    def test_split_tail_differs_from_live_padding(self):
        v={"shape":[9],"ops":[{"op":"tile","axis":0,"size":8}]}
        self.check(eq(v,{"shape":[2,8]}),"refuted")

    def test_symbolic_negative_stride(self):
        params={"N":[1,None]}
        left={"shape":["N"],"ops":[{"op":"slice","axis":0,"start":["-","N",1],"step":-1,"count":"N"}]}
        right={"shape":["N"],"offset":["-","N",1],"strides":[-1]}
        self.check(eq(left,right,params),"proved")
        self.check({"check":"in_bounds","parameters":params,"layout":left,"capacity":"N"},"proved")

    def test_symbolic_invalid_instance_is_not_assumed_away(self):
        view={"shape":["N"],"ops":[{"op":"swizzle","axis":1,"source":0,"bits":2}]}
        view["shape"]=["N","N"]
        self.check(eq(view,view,{"N":[1,16]}),"invalid")

    def test_source_offsets_and_aliases(self):
        self.check({"check":"injective","layout":{"shape":[4,5],"strides":[4,1]}}, "refuted")
        self.check({"check":"in_bounds","layout":{"shape":[7],"strides":[-1]},"capacity":7},"refuted")
        self.check({"check":"injective","layout":{"shape":[3,5],"strides":[7,-1]}}, "proved")

    def test_empty_interval_rejected(self):
        with self.assertRaises(ValueError):
            verify(eq({"shape":[1]},{"shape":[1]},{"N":[2,1]}))

    def test_symbolic_shape_diff(self):
        self.check(eq({"shape":["N",4]},{"shape":[4,"N"]},{"N":[3,5]}),"refuted")

    def test_merge_and_permute(self):
        v={"shape":[7,9],"ops":[{"op":"permute","order":[1,0]},{"op":"merge","axis":0}]}
        w={"shape":[63]}
        self.assertFalse(check_point(eq(v,w),{}))
        self.check(eq(v,w),"refuted")

    def test_broadcast_writes_collide(self):
        v={"shape":[1,3],"ops":[{"op":"broadcast","axis":0,"size":4}]}
        self.check({"check":"injective","layout":v},"refuted")
