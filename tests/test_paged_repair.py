from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from layoutlab.paged_repair import optimize
from layoutlab.paged_repair_cert import save,replay
from layoutlab.paged_transition import verify_transition
from layoutlab.paged_transition_oracle import exhaustive_cost,reference_transition
from layoutlab.replay import ReplayError
from research.paged_repair_cases import inputs


class RepairTests(unittest.TestCase):
    def test_minimal_copy_can_move_two_readers(self):
        q=inputs()["share-one-copy"]
        args=(q["snapshot"],{},q["fresh"])
        result=optimize(*args)
        self.assertEqual(result["costs"],[1,1,2])
        self.assertEqual(result["plan"]["copies"],[[0,6,3,4]])
        self.assertTrue(reference_transition(*args,result["plan"]))
        plan=dict(result["plan"],copies=[])
        self.assertFalse(reference_transition(*args,plan))
        self.assertEqual(verify_transition(*args,plan)["reason"],"retained token changed")

    def test_disjoint_destinations_share_one_lease(self):
        q=inputs()["pack-independent-appends"]
        args=(q["snapshot"],{},q["fresh"])
        result=optimize(*args)
        self.assertEqual(result["costs"],[1,0,2])
        self.assertEqual(exhaustive_cost(*args)[0],tuple(result["costs"]))
        self.assertTrue(reference_transition(*args,result["plan"]))

    def test_reject_duplicate_copy(self):
        q=inputs()["share-one-copy"]
        args=(q["snapshot"],{},q["fresh"])
        p=deepcopy(optimize(*args)["plan"])
        p["copies"]*=2
        self.assertEqual(verify_transition(*args,p)["reason"],"overlapping copy writes")

    def test_unrestricted_lower_bound_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)/"evidence";save(inputs()["three-writers-one-lease"],d,2000)
            self.assertTrue(replay(d)["verified"])
            path=d/"placement.smt2"
            path.write_text(path.read_text().replace("(check-sat)","(assert false)\n(check-sat)"))
            with self.assertRaises(ReplayError): replay(d)
