from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from layoutlab.certificate import ROOT, Unsupported, render, kernel_check

has_coq = shutil.which("coqc") is not None or (ROOT/".tools/coq/usr/bin/coqc").exists()


class CertificateChecks(unittest.TestCase):
    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_concrete_two_permutations_and_offset(self):
        spec = {"check":"injective","parameters":{"N":[1,None]},
                "layout":{"shape":[3,"N",["+",1,"N"]],"offset":-37,"ops":[
                    {"op":"permute","order":[1,0,2]},{"op":"permute","order":[0,2,1]}]}}
        with tempfile.TemporaryDirectory() as tmp:
            log=kernel_check(render(spec),Path(tmp))
        self.assertIn("coqchk",log)
        self.assertNotIn("Axioms:",log)

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_kernel_rejects_false_statement_even_with_matching_shape(self):
        spec={"check":"injective","layout":{"shape":[2,4]}}
        src=render(spec)
        # Replace BOTH high-axis strides by zero. Different rows would now
        # alias. Modify the actual proposition but leave the intended proof.
        head,tail=src.split("Theorem layout_injective",1)
        statement,proof=tail.split("Proof.",1)
        for axis in ("x0","y0"):
            self.assertIn(axis+" * ((4))",statement)
            statement=statement.replace(axis+" * ((4))",axis+" * 0")
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
            kernel_check(head+"Theorem layout_injective"+statement+"Proof."+proof,Path(tmp))

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_invalid_symbolic_extent_cannot_pass_vacuously(self):
        spec={"check":"injective","parameters":{"N":[0,10]},"layout":{"shape":["N",4]}}
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
            kernel_check(render(spec),Path(tmp))

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_signed_strides_and_singleton_generate_replayable_proof(self):
        import json
        spec=json.loads((ROOT/"examples/padded-flipped.json").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            log=kernel_check(render(spec),Path(tmp))
        self.assertIn("Strided.v",log)

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_overlapping_rows_fail_stride_separation(self):
        spec={"check":"injective","layout":{"shape":[4,5],"strides":[4,-1]}}
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
            kernel_check(render(spec),Path(tmp))

    def test_reject_unhandled_aliasing_constructions(self):
        for layout in [{"shape":[3],"strides":[]},
                       {"shape":[1],"ops":[{"op":"broadcast","axis":0,"size":8}]},
                       {"shape":[3,4],"ops":[{"op":"permute","order":[1,1]}]}]:
            with self.assertRaises(Unsupported):
                render({"check":"injective","layout":layout})

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_replay_rejects_theorem_replacement(self):
        case=ROOT/"reports/dense-six-coq"
        with tempfile.TemporaryDirectory() as tmp:
            dest=Path(tmp)/"artifact"
            shutil.copytree(case,dest)
            (dest/"Instance.v").write_text("Theorem fake : True. Proof. trivial. Qed.")
            proc=subprocess.run([__import__("sys").executable,"-m","layoutlab.certificate",
                                 str(case/"spec.json"),str(dest),"--replay"],capture_output=True,text=True)
            self.assertEqual(proc.returncode,2)
            self.assertIn("differs",proc.stderr)
