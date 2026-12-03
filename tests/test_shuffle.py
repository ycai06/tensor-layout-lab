from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from layoutlab.shuffle import Warp,assignment_cut,bound_value,optimize,replay_schedule
from layoutlab.shufflecert import save,replay
from research.warp_cases import warp_cases,transpose,xor_rounds


class WarpTests(unittest.TestCase):
    def test_multicast_and_prior_round_forwarding(self):
        w=warp_cases()["receiver-contention"]
        direct,relayed=optimize(w),optimize(w,relay=True)
        self.assertEqual((direct["lower"],direct["upper"]),(3,3))
        self.assertEqual((relayed["lower"],relayed["upper"]),(2,2))
        self.assertTrue(replay_schedule(w,relayed["schedule"],True))
        self.assertFalse(replay_schedule(w,relayed["schedule"]))

    def test_cannot_relay_inside_a_single_round(self):
        w=Warp(((9,),(),()),((),(),(9,)))
        step={"offers":[9,9,None],"reads":[None,0,1]}
        self.assertFalse(replay_schedule(w,[step],True))

    def test_hall_and_xor_schedules(self):
        w=warp_cases()["sender-deficit"]
        cut=assignment_cut(w,1)
        self.assertEqual(bound_value(w,cut),2)
        bad=deepcopy(cut)
        bad["sender_set"]=[0]
        with self.assertRaises(ValueError): bound_value(w,bad)
        for n in (1,2,4,8,16):
            w=transpose(n)
            self.assertTrue(replay_schedule(w,xor_rounds(n)))
            self.assertEqual(optimize(w)["lower"],n-1)

    def test_unreachable_and_zero_rounds(self):
        for w,status in [(Warp(((),()),((),(3,))),"impossible"),
                         (Warp(((),()),((),())),"optimal")]:
            with tempfile.TemporaryDirectory() as tmp:
                d=Path(tmp)/"case"
                save({"source":w.source,"destination":w.destination},d,2000)
                self.assertEqual(replay(d)["status"],status)

    def test_unknown_or_failed_solver_is_not_confirmation(self):
        w=warp_cases()["receiver-contention"]
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)/"case"
            save({"source":w.source,"destination":w.destination},d,2000)
            self.assertFalse(replay(d,cvc5="/bin/false")["verified"])
