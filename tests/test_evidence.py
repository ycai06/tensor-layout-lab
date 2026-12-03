import copy
import json
from pathlib import Path
import tempfile
import unittest

from layoutlab.evidence import save
from layoutlab.replay import ReplayError,query_signature,replay
from layoutlab.verify import verify


class EvidenceChecks(unittest.TestCase):
    def package(self,root):
        spec={"check":"injective","layout":{"shape":[3,4],"strides":[2,1]}}
        d=Path(root)/"bundle"
        save(d,spec,verify(spec),3000)
        return d

    def test_mutated_smt_and_orphan_queries_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=self.package(tmp)
            self.assertEqual(replay(d)["replay"],"verified")
            path=d/"01-injective.smt2"
            src=path.read_text()
            path.write_text(src.replace("(check-sat)","(assert false)\n(check-sat)"))
            with self.assertRaises(ReplayError): replay(d)
            path.write_text(src)
            (d/"99-extra.smt2").write_text(src)
            with self.assertRaises(ReplayError): replay(d)

    def test_corrupted_model_status_and_reason_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=self.package(tmp)
            manifest=d/"result.json"
            original=json.loads(manifest.read_text())
            for mutation in ("index","unknown","reason","no_witness"):
                changed=copy.deepcopy(original)
                if mutation=="index": changed["witness"]["first"]["index"][0]=100
                elif mutation=="unknown": changed["queries"][-1]["expected"]="unknown"
                elif mutation=="reason": changed["reason"]="valid"
                else: changed["witness"]=None
                manifest.write_text(json.dumps(changed))
                with self.assertRaises(ValueError): replay(d)

    def test_archived_indeterminate_answer_remains_inconclusive(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=self.package(tmp)
            manifest=d/"result.json"
            record=json.loads(manifest.read_text())
            record.update(status="unknown",witness=None,reason="injective: timeout")
            record["queries"][-1]["expected"]="unknown"
            manifest.write_text(json.dumps(record))
            result=replay(d)
            self.assertEqual(result["replay"],"inconclusive")
            self.assertEqual(result["current_status"],"refuted")

    def test_let_sharing_and_binding_scopes(self):
        def sig(term):
            return query_signature(f"(set-info :status unknown) (declare-fun x () Int) (assert {term}) (check-sat)")
        self.assertEqual(sig("(let ((foo (+ x 1))) (= foo 2))"),sig("(= 2 (+ 1 x))"))
        self.assertNotEqual(sig("(let ((x 1) (y x)) (= y 1))"),sig("(= 1 1)"))
        with self.assertRaises(ReplayError):
            sig("true) (check-sat) (assert true")

    def test_existing_bundle_preserved(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=self.package(tmp)
            manifest=(d/"result.json").read_bytes()
            with self.assertRaises(FileExistsError):
                self.package(tmp)
            self.assertEqual((d/"result.json").read_bytes(),manifest)
