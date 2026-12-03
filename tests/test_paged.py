from copy import deepcopy
import unittest
from layoutlab.oracle import replay_refutation
from layoutlab.paged_csr import from_csr,dispatch,MetadataError
from layoutlab.paged_intervals import inspect
from layoutlab.verify import verify
from research.paged_cases import cases


class PagedTests(unittest.TestCase):
    def test_shared_prefix_and_append_boundaries(self):
        fixtures=cases()
        for encoding in ("interval","token"):
            for key in ("shared-full","unused-suffix","cropped-disjoint","unused-sentinel","symbolic-shared"):
                s=dict(fixtures[key],encoding=encoding)
                self.assertEqual(verify(s).status,"proved")
            for key in ("retained-read","two-appends","cropped-overlap","symbolic-two-appends","same-request-reuse"):
                s=dict(fixtures[key],encoding=encoding);r=verify(s)
                self.assertTrue(replay_refutation(s,r.witness))
                bad=deepcopy(r.witness);bad["first"]["key_element"]+=1
                self.assertFalse(replay_refutation(s,bad))

    def test_missing_pages_and_unused_entries(self):
        for key,error in (("missing-page","missing live page entry"),("live-sentinel","live frame outside allocation")):
            spec=cases()[key]
            self.assertEqual(verify(spec).reason,error)
            self.assertTrue(replay_refutation(spec,inspect(spec,{})["witness"]))

    def test_csr_and_dispatch(self):
        pool=cases()["shared-full"]["pool"]
        s=from_csr(pool,[0,0,2],[3,1],[0,2],[0,2])
        self.assertEqual(s["requests"][1]["length"],6)
        self.assertEqual(dispatch(s,[1,1],[5,4])["status"],"proved")
        self.assertEqual(dispatch(s,[1,1],[4,4])["issue"],"duplicate token")
        self.assertEqual(dispatch(s,[1],[5])["token"],4)
        self.assertEqual(dispatch(s,[1],[3])["issue"],"outside append suffix")
        for ptr,tail in (([0,3,2],[1,1]),([0,0,2],[1,1]),([0,0,2],[0,0])):
            with self.assertRaises(MetadataError): from_csr(pool,ptr,[3,1],tail,[0,0])
