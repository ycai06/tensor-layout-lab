from copy import deepcopy
import unittest

from layoutlab.bitlinear import BitMap,certificate,verify_certificate,warp_read_degree,swizzle_map


class BitMapTests(unittest.TestCase):
    def test_affine_composition_and_rectangular_maps(self):
        for t in [BitMap(0,()),BitMap(0,(0,0)),BitMap(3,(),5),
                  BitMap(4,(9,3),11),BitMap(2,(1,3,2,0),2)]:
            p=certificate(t)
            self.assertTrue(verify_certificate(t,p))
            self.assertEqual(1<<p["rank"],len({t.apply(i) for i in range(1<<t.input_bits)}))
        t=BitMap(3,(3,6),5)
        u=BitMap(2,(3,0,1),2)
        for x in range(4):
            self.assertEqual(t.then(u).apply(x),u.apply(t.apply(x)))

    def test_nontrivial_kernel_and_annihilator(self):
        t=BitMap(4,(3,5,6),7)
        p=certificate(t)
        for key in ("independent","coordinates","collision","annihilator","missing"):
            bad=deepcopy(p)
            if key=="independent": bad[key]=[0,0]
            if key=="coordinates": bad[key][0]=0
            if key=="collision": bad["injectivity"][key]=[0,0]
            if key=="annihilator": bad["surjectivity"][key]=0
            if key=="missing": bad["surjectivity"][key]=t.offset
            self.assertFalse(verify_certificate(t,bad),key)

    def test_composed_swizzle_directions_and_broadcast(self):
        cols=tuple(1<<(i+5) for i in range(5))
        lanes=BitMap(10,cols,31)
        for s,expected in [(5,1),(-5,32)]:
            sw=swizzle_map(10,5,0,s)
            self.assertEqual(warp_read_degree(lanes.then(sw))["distinct_words_per_active_bank"],expected)
            self.assertEqual(sw.then(sw).columns,tuple(1<<i for i in range(10)))
        bcast=warp_read_degree(BitMap(10,(0,)*5,31))
        self.assertEqual((bcast["active_banks"],bcast["distinct_words_per_active_bank"]),(1,1))
