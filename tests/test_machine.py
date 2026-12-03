import copy
import unittest

from layoutlab.layout import SpecError
from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify
from research.index_width import masked, row_major


def literal(name, dtype, value):
    return {"id":name,"op":"const","type":dtype,"value":value}


def program(instructions, ideal=0, element="result", live="yes"):
    return {"check":"lowering","layout":{"shape":[1],"offset":ideal},
            "program":{"instructions":[literal("yes","bool",True),*instructions],
                       "live":live,"element":element}}


def calc(op, a, b, dtype, expected):
    return program([literal("a",dtype,a),literal("b",dtype,b),
                   {"id":"result","op":op,"a":"a","b":"b"}],expected)


class MachineChecks(unittest.TestCase):
    def check(self,spec,status,reason=None):
        result=verify(spec)
        self.assertEqual(result.status,status,result.reason)
        if reason: self.assertEqual(result.reason,reason)
        if result.status=="refuted":
            self.assertTrue(replay_refutation(spec,result.witness),result.witness)
        return result

    def test_products_and_host_contract(self):
        self.check(row_major(True),"proved")
        self.check(row_major(False),"refuted","signed arithmetic overflow")
        self.check(row_major(False,"i64"),"proved")

    def test_eager_vs_guarded_masked_arithmetic(self):
        self.check(masked(False),"refuted","signed arithmetic overflow")
        self.check(masked(True),"proved")

    def test_signed_intermediate_cannot_be_cancelled(self):
        spec=calc("add",2**31-1,1,"i32",2**31-1)
        spec["program"]["instructions"].append({"id":"back","op":"sub","a":"result","b":"b"})
        spec["program"]["element"]="back"
        self.check(spec,"refuted","signed arithmetic overflow")

    def test_defined_unsigned_wrap_observable_only_at_output(self):
        self.check(calc("add",2**32-1,1,"u32",0),"proved")
        self.check(calc("add",2**32-1,1,"u32",2**32),"refuted","lowered read mismatch")

    def test_truncation_and_remainders(self):
        for a,b,q,r in [(-7,3,-2,-1),(7,-3,-2,1),(-7,-3,2,-1),
                        (-(2**63),3,-3074457345618258602,-2)]:
            self.check(calc("div",a,b,"i64",q),"proved")
            self.check(calc("rem",a,b,"i64",r),"proved")
        for op in ["div","rem"]:
            self.check(calc(op,-2**31,-1,"i32",0),"refuted","unrepresentable quotient")
            self.check(calc(op,-3,0,"i32",0),"refuted","zero divisor")

    def test_casts_and_typed_inputs(self):
        self.check(program([literal("a","i32",-2),
                    {"id":"result","op":"cast","arg":"a","type":"u32"}],2**32-2),"proved")
        self.check(program([literal("a","u32",2**32-1),
                    {"id":"result","op":"cast","arg":"a","type":"i32"}]),
                    "refuted","unrepresentable signed conversion")
        self.check(program([literal("result","u32",-1)]),"refuted","unrepresentable input")

    def test_unavailable_registers_and_lazy_select(self):
        false=literal("no","bool",False)
        absent={**literal("missing","i32",1),"when":"no"}
        yes=literal("present","i32",42)
        choose={"id":"result","op":"select","cond":"yes","yes":"present","no":"missing"}
        self.check(program([false,absent,yes,choose],42),"proved")
        self.check(program([false,absent,yes,dict(choose,cond="no")]),"refuted","selected operand unavailable")
        self.check(program([false,absent],element="missing"),"refuted","unavailable output")
        spec=program([false,absent,{"id":"result","op":"add","a":"missing","b":"missing"}])
        self.check(spec,"refuted","operand a unavailable")
        unavailable_predicate={**literal("pred","bool",True),"when":"no"}
        self.check(program([false,unavailable_predicate,{**yes,"when":"pred"}],element="present"),
                   "refuted","guard unavailable")

    def test_invalid_programs_rejected_even_in_unreached_code(self):
        for bad in [
            [literal("a","i32",1),literal("b","u32",2),{"id":"result","op":"add","a":"a","b":"b"}],
            [literal("yes","bool",True)],
            [{"id":"result","op":"not","arg":"omitted"}],
            [{"id":"result","op":"coord","axis":4,"type":"i32"}]]:
            with self.assertRaises(SpecError):
                verify(program(bad))

    def test_refutations_cannot_move_outside_domain(self):
        spec=masked(False)
        result=self.check(spec,"refuted")
        bad=copy.deepcopy(result.witness)
        bad["index"]=[2]
        with self.assertRaises(ValueError):
            replay_refutation(spec,bad)
        bad=copy.deepcopy(result.witness)
        bad["details"]["a"]+=1
        self.assertFalse(replay_refutation(spec,bad))

    def test_parameter_relations_and_rank_witnesses(self):
        spec={"check":"equivalent","parameters":{"N":[1,5]},"where":[["<",2,"N"]],
              "left":{"shape":["N"]},"right":{"shape":["N",1]}}
        result=self.check(spec,"refuted")
        self.assertGreater(result.witness["parameters"]["N"],2)
        self.check(dict(spec,where=[["<",5,"N"]]),"invalid","parameter constraints admit no instance")
