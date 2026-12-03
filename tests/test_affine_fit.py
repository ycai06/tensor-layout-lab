import copy
import json
from pathlib import Path
import unittest

from layoutlab.affine_cert import render
from layoutlab.affine_fit import observations, solve
from layoutlab.integer_fit import IntegralFit, check_certificate, dot
from research.affine_cases import cases


class AffineTests(unittest.TestCase):
    def test_primitive_equation_preserves_all_integer_solutions(self):
        fit = IntegralFit(2)
        self.assertEqual(fit.restrict([6, 10], 14), "restricted")
        base, (step,) = fit.family()
        self.assertEqual(dot([6, 10], base), 14)
        self.assertIn(step, ([-5, 3], [5, -3]))
        self.assertTrue(check_certificate([[6, 10]], [14], fit.certificate(), 2))
        self.assertEqual(fit.restrict([3, 5], 7), "redundant")
        self.assertEqual(fit.restrict([6, 10], 15), "inconsistent")

    def test_nonintegral_obstruction_and_changed_coordinates(self):
        fit = IntegralFit(2)
        self.assertEqual(fit.restrict([6, 10], 3), "nonintegral")
        self.assertTrue(check_certificate([[6, 10]], [3], fit.certificate(), 2))
        for key in ("V", "W", "obstruction"):
            cert = copy.deepcopy(fit.certificate())
            if key == "obstruction":
                cert[key]["required"] += 1
            else:
                cert[key][0][0] += 1
            self.assertFalse(check_certificate([[6, 10]], [3], cert, 2))

    def test_zero_features_on_one_cell(self):
        for offset, expected in [(0, "proved"), (1, "impossible")]:
            spec = {"check": "affine_fit", "layout": {"shape": [1], "offset": offset}, "features": []}
            result, _ = solve(spec)
            self.assertEqual(result["status"], expected)
            self.assertEqual(len(result["samples"]), int(bool(offset)))

    def test_singleton_stride_is_arbitrary(self):
        result, _ = solve(cases()["singleton"])
        self.assertEqual(result["base"][::2], [17, -2])
        (step,) = result["free_directions"]
        self.assertIn(step, ([0, 1, 0], [0, -1, 0]))

    def test_witness_replay_and_certificate_generation_reject_mutations(self):
        archive = Path("reports/affine/diagonal")
        spec = json.loads((archive / "spec.json").read_text())
        result = json.loads((archive / "result.json").read_text())
        for key in ("address", "feature_values", "storage", "index"):
            row = copy.deepcopy(result["samples"][0])
            if key == "address":
                row[key] += 1
            elif key == "storage":
                row[key] += "_other"
            else:
                row[key][0] += 1
            with self.assertRaises(ValueError):
                observations(spec, row, result["features"])
        for key in ("base", "free_directions"):
            changed = copy.deepcopy(result)
            if key == "base":
                changed[key][0] += 1
            else:
                changed[key][0][0] += 1
            with self.assertRaises(ValueError):
                render(spec, changed)
