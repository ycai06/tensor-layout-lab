from itertools import permutations
from pathlib import Path
import tempfile
import unittest

from layoutlab.certificate import kernel_check,render
from layoutlab.lattice import elimination_order
from test_certificate import has_coq


class LatticeChecks(unittest.TestCase):
    def test_strict_gain_and_unresolved_case(self):
        self.assertIsNone(elimination_order([2,2,2],[2,3,4],"interval"))
        self.assertIsNotNone(elimination_order([2,2,2],[2,3,4]))
        self.assertIsNone(elimination_order([2,2,3],[1,7,5]))
        self.assertIsNone(elimination_order([2,2],[1,1]))

    def test_axis_permutations_reflections_and_singletons(self):
        pairs=[(2,-2),(2,3),(2,-4),(1,0)]
        for perm in permutations(pairs):
            shape,strides=zip(*perm)
            self.assertIsNotNone(elimination_order(shape,strides))

    @unittest.skipUnless(has_coq,"Coq toolchain unavailable")
    def test_kernel_checks_joint_interval_and_residue_proof(self):
        spec={"check":"injective","layout":{"shape":[2,2,3],"strides":[-2,4,5],
              "ops":[{"op":"permute","order":[2,0,1]}]}}
        source=render(spec)
        self.assertIn("lattice_address_injective",source)
        with tempfile.TemporaryDirectory() as tmp:
            self.assertIn("coqchk",kernel_check(source,Path(tmp)))
