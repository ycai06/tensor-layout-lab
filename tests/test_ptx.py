import copy
import json
from pathlib import Path
import unittest
import z3

from layoutlab.ptx import parse,bits,Executor,Pointer,UnsupportedPTX
from layoutlab.ptx_coq import read_programs
from layoutlab.ptx_verify import replay_witness

PTX=Path("reports/ptx/layout.ptx")


class PtxTests(unittest.TestCase):
    def test_frontends_decode_same_entry_and_instruction_counts(self):
        text=PTX.read_text()
        ast=read_programs(text)
        symbolic=parse(text)
        self.assertEqual({k:len(ops) for k,ops in ast.items()},
                         {k:len(prog.code) for k,prog in symbolic.items()})
        for changed in (text.replace("sm_120","sm_90"), text.replace("mul.wide.u32","mul.hi.u32"),
                        text.replace("ret;","bra $undefined;")):
            with self.assertRaises(ValueError):
                read_programs(changed)
            with self.assertRaises(UnsupportedPTX):
                parse(changed)

    def test_concrete_witness_rejects_changed_vector_lane(self):
        record=next(e for e in json.loads(Path("reports/ptx/evidence/controls.json").read_text())
                    if e["variant"]=="reversed_words")
        k=parse(PTX.read_text())[record["entry"]]
        w=record["witness"]
        self.assertTrue(replay_witness(k,record["variant"],record["check"],w))
        w=copy.deepcopy(w)
        w["ptx"][0][-1]["words"][0]^=128
        self.assertFalse(replay_witness(k,record["variant"],record["check"],w))

    def test_memory_after_store_and_negated_predication(self):
        source=""".version 9.2
.target sm_120
.address_size 64
.visible .entry small(
.param .u64 .ptr .align 1 allocation,
.param .u32 lane
)
{
.reg .b64 %rd<3>;
.reg .b32 %r<4>;
.reg .pred %p<2>;
ld.param.b64 %rd1, [allocation];
cvta.to.global.u64 %rd2, %rd1;
ld.param.b32 %r1, [lane];
setp.eq.u32 %p1, %r1, 0;
@!%p1 bra done;
st.global.b32 [%rd2], 287454020;
ld.global.b32 %r2, [%rd2];
st.global.b32 [%rd2+4], %r2;
done:
ret;
}
"""
        k=parse(source)["small"]
        for lane in (0,1):
            traces=Executor(k,[Pointer("buf",bits(0,64)),bits(lane,32)],{}).paths()
            path,=[p for p in traces if z3.is_true(z3.simplify(p.condition))]
            if lane:
                self.assertEqual(path.events,())
            else:
                self.assertEqual([e.kind for e in path.events],["write","read","write"])
                self.assertEqual(z3.simplify(path.events[2].words[0]).as_long(),0x11223344)
