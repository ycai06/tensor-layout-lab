import importlib.util
import json
from pathlib import Path
import unittest

from layoutlab.polynomial import Poly, PolynomialLimit, reduce_equalities


class ArithmeticTests(unittest.TestCase):
    def test_rational_elimination_preserves_inputs(self):
        a,b,c = (Poly.variable(i) for i in range(3))
        equation = b.scale(2)-c.scale(3)
        original = dict(equation)
        residual = reduce_equalities(a*c,[equation])
        self.assertEqual(residual.evaluate([7,-6,-4]),-28)
        self.assertEqual(equation,original)


@unittest.skipUnless(importlib.util.find_spec("islpy"),"optional islpy backend")
class IdentityTests(unittest.TestCase):
    def test_recession_grid_and_budget(self):
        import islpy as isl
        from layoutlab.poly_identity import violation_set,point_values
        x,y = map(Poly.variable,(0,1))
        p = (x-y-Poly.constant(2))*(x-y-Poly.constant(3))
        band = isl.Set("{[x,y] : 2 <= x-y <= 3 and y mod 3 = 1}")
        self.assertIsNone(violation_set(band,p))
        with self.assertRaises(PolynomialLimit): violation_set(band,p,max_fibers=1)
        larger = isl.Set("{[x,y] : 2 <= x-y <= 4 and y mod 3 = 1}")
        sample = point_values(violation_set(larger,p).sample_point())
        self.assertEqual(sample[0]-sample[1],4)
        self.assertEqual(sample[1]%3,1)

    def test_actual_stride_mismatch_replays(self):
        from layoutlab.polyhedral import verify_polyhedral
        from layoutlab.oracle import replay_refutation
        spec = json.loads(Path("examples/qkv-missing-three.json").read_text())
        self.assertTrue(replay_refutation(spec,verify_polyhedral(spec)["witness"]))

    def test_unexpanded_coq_obligation(self):
        from layoutlab.polycert import source_address
        spec = {"shape":["B","T",4]}
        self.assertEqual(source_address(spec,["b","t","c"]),"((0) + ((((b * p_T) + t) * (4)) + c))")

    def test_bounds_with_affine_residual_and_global_capacity(self):
        from layoutlab.polyhedral import verify_polyhedral
        s = dict(check="in_bounds",parameters={"N":[1,5]},
                 layout=dict(shape=[1],strides=["N"],offset=1),capacity=["*","N","N"])
        result = verify_polyhedral(s)
        self.assertEqual(result["status"],"refuted")
        self.assertTrue(replay_refutation_for(s,result))
        s["layout"]["ops"] = [{"op":"mask","predicate":False}]
        self.assertEqual(verify_polyhedral(s)["status"],"proved")
        s["capacity"]=["-",2,["*","N","N"]]
        self.assertEqual(verify_polyhedral(s)["status"],"invalid")

    def test_fractional_weight_and_explicit_equalities(self):
        from fractions import Fraction
        from layoutlab.poly_positive import weights
        from layoutlab.polynomial import equality_multipliers
        a,b,c = (Poly.variable(i) for i in range(3))
        self.assertEqual(weights(a,[a.scale(2)]),[Fraction(1,2)])
        eqs=[a.scale(2)-b.scale(3),b+c-Poly.constant(4)]
        p=a*c*eqs[0]+b*b*eqs[1]+Poly.constant(11)
        residual,coeffs=equality_multipliers(p,eqs)
        self.assertEqual(residual,Poly.constant(11))
        self.assertEqual(residual+coeffs[0]*eqs[0]+coeffs[1]*eqs[1],p)


def replay_refutation_for(spec,result):
    from layoutlab.oracle import replay_refutation
    return replay_refutation(spec,result["witness"])
