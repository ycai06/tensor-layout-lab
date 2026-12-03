import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from layoutlab.certificate import ROOT, kernel_artifact
from layoutlab.guardcert import check_case, render
from layoutlab.guardpair import render_pair


class GuardedTests(unittest.TestCase):
    def test_sample_requires_declared_assignment(self):
        spec = {"parameters":{"N":[2,4]}, "view":{"shape":["N"]}}
        with self.assertRaisesRegex(ValueError,"outside parameter domain"):
            render(spec,"view",[{"N":1}])
        with self.assertRaisesRegex(ValueError,"no instance"):
            render(dict(spec,where=[["<","N",0]]),"view")

    def test_archive_rejects_changed_coq_or_sample(self):
        src = ROOT/"reports/guarded-chain-sampled"
        spec = json.loads((src/"spec.json").read_text())
        with TemporaryDirectory() as tmp:
            dest = Path(tmp)/"evidence"
            shutil.copytree(src, dest)
            with self.assertRaisesRegex(ValueError,"selection.json"):
                check_case(spec,"view",dest,True,[{"N":2}])
            with (dest/"Instance.v").open("a") as f:
                f.write("(* changed after verification *)\n")
            with self.assertRaisesRegex(ValueError,"regenerated source"):
                check_case(spec,"view",dest,True)

    @unittest.skipUnless(shutil.which("coqc") or (ROOT/".tools/coq").exists(), "optional Coq")
    def test_kernel_rejects_wrong_address_and_top_left_mask(self):
        spec = {"parameters":{"Unused":[1,None]}, "view":{"shape":[1],"offset":-9}}
        source = render(spec,"view",[{"Unused":3}])
        broken = source.replace(":= (-9)+",":= (-8)+")
        self.assertNotEqual(source,broken)
        wrong = json.loads((ROOT/"examples/causal-top-left.json").read_text())
        with TemporaryDirectory() as tmp:
            for i, (input_spec, text) in enumerate([(spec,broken),(wrong,render_pair(wrong))]):
                dest = Path(tmp)/str(i)
                with self.assertRaisesRegex(RuntimeError,"Unable to unify|incomplete proof"):
                    kernel_artifact(input_spec,text,dest)
                self.assertFalse(dest.exists())


class GuardedCapacityControls(unittest.TestCase):
    @unittest.skipUnless(shutil.which("coqc") or (ROOT / ".tools/coq").exists(), "optional Coq")
    def test_false_capacity_and_wrong_attainment_coordinate_fail_in_kernel(self):
        from layoutlab.guard_bounds import render as bounds_source
        from layoutlab.certificate import kernel_check
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            positive = {"check":"in_bounds", "layout":{"shape":[4]}, "capacity":4}
            self.assertIn("coqchk", kernel_check(bounds_source(positive, [3]), work))
            for cap, coordinate in [(3, None), (4, [2])]:
                spec = {"check":"in_bounds", "layout":{"shape":[4]}, "capacity":cap}
                with self.assertRaises(RuntimeError):
                    kernel_check(bounds_source(spec, coordinate), work)
