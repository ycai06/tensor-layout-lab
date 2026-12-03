import copy
import json
from pathlib import Path
import unittest

from layoutlab.conditional_cert import render as conditional_source
from layoutlab.piecewise import Unresolved, synthesize, verify_certificate
from layoutlab.plane_oracle import check as geometric
from research.conditional_packing import check as conditional_check
from research.piecewise_cases import cases, swizzle
from research.plane_moments import check as moment_check


def archived(name):
    d = Path("reports/piecewise") / name
    return tuple(json.loads((d / f).read_text()) for f in ("spec.json", "certificate.json"))


class PiecewiseTests(unittest.TestCase):
    def test_three_samples_are_pairwise_compatible_and_jointly_incompatible(self):
        spec, cert = archived("three-way-obstruction")
        self.assertEqual(geometric(spec, {})["minimum"], 2)
        for removed in (0, 1, 2):
            view = copy.deepcopy(spec)
            view["layout"]["ops"].append({"op": "mask", "predicate": ["not", ["=", ["idx", 0], removed]]})
            self.assertEqual(geometric(view, {})["minimum"], 1)
        self.assertEqual(verify_certificate(spec, cert)[-1]["name"], "fewer_formulas")

    def test_unrestricted_and_residue_dispatch_can_have_different_minima(self):
        s = swizzle(8, 2)
        self.assertEqual(geometric(s, {}, arbitrary=True)["minimum"], 5)
        self.assertEqual(geometric(s, {})["minimum"], 7)

    def test_corrupted_optimum_and_noncanonical_evidence(self):
        spec, cert = archived("two-bit")
        for field in ("samples", "formulas", "assignment", "required"):
            fake = copy.deepcopy(cert)
            if field == "samples":
                fake[field][0]["address"] = float(fake[field][0]["address"])
            if field == "formulas":
                fake[field].append(fake[field][0])
            if field == "assignment":
                fake[field][0] = (fake[field][0] + 1) % len(fake["formulas"])
            if field == "required":
                fake[field].append(fake[field][0])
            with self.assertRaises(ValueError):
                verify_certificate(spec, fake)

    def test_all_masked_zero_features_and_residue_limit(self):
        for name, minimum in [("empty", 0), ("zero-features", 1)]:
            spec = cases()[name]
            cert = synthesize(spec)
            self.assertEqual(len(cert["formulas"]), minimum)
            self.assertTrue(verify_certificate(spec, cert))
        with self.assertRaises(Unresolved):
            synthesize(swizzle("N", 2, periods=[129, 1]))

    def test_impossible_within_one_residue(self):
        spec, cert = archived("too-coarse")
        self.assertEqual(cert["status"], "impossible")
        self.assertEqual(verify_certificate(spec, cert)[-1]["name"], "no_formula")
        cert["bucket"] = (cert["bucket"] + 1) % 4
        with self.assertRaises(ValueError):
            verify_certificate(spec, cert)

    def test_exact_arithmetic_threshold_controls(self):
        r = json.loads(Path("reports/conditional-coq-square/spec.json").read_text())
        self.assertEqual(conditional_check(r)["verified_anchor_planes"], 81)
        bad = copy.deepcopy(r)
        bad["packs"] = []
        with self.assertRaises(ValueError):
            conditional_check(bad)
        bad = copy.deepcopy(r)
        bad["smaller_square_formulas"] = []
        with self.assertRaises(ValueError):
            conditional_source(bad)
        m = json.loads(Path("reports/moments-coq-thirteen/spec.json").read_text())
        self.assertEqual(moment_check(m)["lower"], 7)
        m["samples"][0][-1] += 1
        with self.assertRaises(ValueError):
            moment_check(m)
