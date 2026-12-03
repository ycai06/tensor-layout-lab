import copy
import unittest

from layoutlab.shared import verify_shared,replay
from layoutlab.shared_oracle import enumerate_program
from layoutlab.ring_schedule import construct,check,minimum_barriers,expand
from research.shared_audit import exchange
from research.shared_schedules import Tile


class SharedTests(unittest.TestCase):
    def test_barrier_does_not_wait_for_async_engines(self):
        s=exchange()
        self.assertEqual(verify_shared(s)["status"],"proved")
        for thread in s["threads"]:
            thread.pop(2)
            thread.append(["wait",0])
        result=verify_shared(s)
        self.assertEqual(result["status"],enumerate_program(s)["status"])
        self.assertEqual(result["status"],"race")
        self.assertTrue(replay(s,result))
        corrupted=copy.deepcopy(result)
        corrupted["schedules"][1]=corrupted["schedules"][0]
        self.assertFalse(replay(s,corrupted))

    def test_deadlock_and_missing_membership(self):
        s={"capacity_words":1,"threads":[[["barrier","x"],["barrier","y"]],[["barrier","y"],["barrier","x"]]],
           "barriers":{"x":[0,1],"y":[0,1]}}
        r=verify_shared(s)
        self.assertEqual(r["status"],"deadlock")
        self.assertTrue(replay(s,r))
        s["threads"][1].pop()
        self.assertEqual(verify_shared(s)["status"],"invalid")

    def test_same_values_still_conflict_and_misalignment_is_rejected(self):
        s={"capacity_words":4,"threads":[[["write",0,[7]]],[["write",0,[7]]]],"barriers":{}}
        self.assertEqual(verify_shared(s)["status"],"race")
        s["threads"][1][0]=["write",1,[7,9]]
        self.assertEqual(verify_shared(s)["status"],"invalid")

    def test_barrier_optimum_edges_and_witness(self):
        self.assertEqual([minimum_barriers(8,4,l) for l in range(5)],[3,4,4,6,None])
        self.assertEqual(minimum_barriers(1,1,8),1)
        self.assertEqual(minimum_barriers(10**30,1,0),2*10**30-1)
        phases=construct(8,4,3)
        self.assertTrue(check(8,4,3,phases))
        self.assertFalse(check(8,4,3,phases[:-1]))
        self.assertEqual(verify_shared(expand(Tile(2,4),8,4,3,phases))["status"],"proved")
