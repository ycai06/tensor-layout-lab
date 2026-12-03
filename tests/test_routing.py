from copy import deepcopy
import unittest

from layoutlab.bitlinear import BitMap
from layoutlab.routing import Distribution,find_route,verify_route
from research.routing_audit import minimum_by_enumeration


class ScopeTests(unittest.TestCase):
    def test_affine_offset_requires_a_remote_owner(self):
        a=Distribution((2,),(0,1,0,0),BitMap(1,(1,)))
        b=Distribution((2,),(0,1,0,0),BitMap(1,(1,),1))
        p=find_route(a,b)
        self.assertEqual(p["minimum_scope"],"warp")
        self.assertTrue(verify_route(a,b,p))
        for key in ("annihilator","destination","offset","scope"):
            bad=deepcopy(p)
            if key=="annihilator": bad["attempts"][0][key]=0
            if key=="destination": bad["attempts"][0][key]=2
            if key=="offset": bad["attempts"][1]["route"][key]=0
            if key=="scope": bad["attempts"].pop(0)
            self.assertFalse(verify_route(a,b,bad),key)

    def test_replica_selection_and_different_register_counts(self):
        src=Distribution((2,),(1,2,0,0),BitMap(1,(1,0,0)))
        dst=Distribution((2,),(0,2,0,0),BitMap(1,(1,0)))
        p=find_route(src,dst)
        self.assertEqual(p["minimum_scope"],"thread")
        self.assertTrue(verify_route(src,dst,p))
        self.assertEqual(minimum_by_enumeration(src,dst),"thread")

    def test_impossible_for_any_routing(self):
        a=Distribution((4,),(0,1,0,0),BitMap(2,(1,)))
        b=Distribution((4,),(0,1,0,0),BitMap(2,(1,),2))
        p=find_route(a,b)
        self.assertIsNone(p["minimum_scope"])
        self.assertTrue(verify_route(a,b,p))

    def test_equal_bit_counts_do_not_identify_different_logical_shapes(self):
        a=Distribution((2,2),(0,2,0,0),BitMap(2,(1,2)))
        b=Distribution((4,),(0,2,0,0),a.logical)
        with self.assertRaises(ValueError): find_route(a,b)
