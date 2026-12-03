"""Typed symbolic execution of a bounded, acyclic integer PTX subset.

The interpreter tracks generic/global pointer provenance, little-endian memory,
instruction-width register arithmetic, and complete ordered per-thread events.
Input PTX must have the same simple declaration form as the checked nvcc output.
"""
from dataclasses import dataclass
import re
import z3


class UnsupportedPTX(ValueError):
    pass


@dataclass(frozen=True)
class Parameter:
    name: str
    bits: int
    pointer: bool


@dataclass(frozen=True)
class Instruction:
    op: str
    args: tuple
    predicate: str | None = None


@dataclass
class Kernel:
    name: str
    parameters: tuple
    reg_types: dict
    code: tuple
    labels: dict


@dataclass(frozen=True)
class Pointer:
    base: str
    offset: object
    global_space: bool = False


@dataclass
class Event:
    kind: str
    address: Pointer
    words: tuple

    @property
    def width(self):
        return len(self.words) * 4


@dataclass
class Trace:
    condition: object
    events: tuple


def parse_args(text):
    if not text:
        return ()
    # Vector operands have braces and can contain component commas.
    pieces = re.findall(r"\{[^{}]+\}|\[[^][,]+\]|[^,{}\[\]]+", text)
    args = tuple(p.strip() for p in pieces if p.strip())
    if re.sub(r"\s+", "", ",".join(args)) != re.sub(r"\s+", "", text):
        raise UnsupportedPTX(f"Malformed operands {text!r}")
    return args


def parse(text):
    text = re.sub(r"//[^\n]*", "", text)
    prefix = re.match(r"\s*\.version (\d+\.\d+)\s+\.target (sm_\d+)\s+\.address_size 64\s*", text)
    if prefix is None or prefix.groups() != ("9.2","sm_120"):
        raise UnsupportedPTX("Expected PTX 9.2 for sm_120 with 64-bit addressing")
    text = text[prefix.end():].strip()
    kernels = {}
    while text:
        head = re.match(r"\.visible\s+\.entry\s+(\w+)\s*\(([^()]*)\)\s*\{\s*\n", text)
        if head is None:
            raise UnsupportedPTX("Unexpected top-level PTX declaration")
        name, declarations = head.groups()
        end = re.search(r"^\s*\}\s*$", text[head.end():], re.M)
        if end is None or name in kernels:
            raise UnsupportedPTX("Unterminated or duplicate kernel")
        body = text[head.end():head.end()+end.start()]
        text = text[head.end()+end.end():].strip()
        params, regs, code, labels = [], {}, [], {}
        for decl in declarations.split(","):
            m = re.fullmatch(r"\.param\s+\.u(32|64)(\s+\.ptr\s+\.align\s+1)?\s+(\w+)",decl.strip())
            if not m:
                raise UnsupportedPTX(f"Unsupported parameter {decl}")
            bits, ptr, key = m.groups()
            if any(p.name == key for p in params) or (ptr and bits != "64"):
                raise UnsupportedPTX("Ambiguous or non-64-bit pointer parameter")
            params.append(Parameter(key,int(bits),bool(ptr)))
        for line in map(str.strip,body.splitlines()):
            if not line:
                continue
            decl = re.fullmatch(r"\.reg\s+\.(pred|b32|b64)\s+(%\w+)<(\d+)>;",line)
            if decl:
                t, reg, count = decl.groups()
                if int(count)>2048:
                    raise UnsupportedPTX("Register declaration limit exceeded")
                for i in range(int(count)):
                    key = f"{reg}{i}"
                    if key in regs:
                        raise UnsupportedPTX("Duplicate register")
                    regs[key] = t
                continue
            label = re.fullmatch(r"([\w$]+):", line)
            if label:
                key = label.group(1)
                if key in labels:
                    raise UnsupportedPTX("Duplicate label")
                labels[key] = len(code)
                continue
            instr = re.fullmatch(r"(?:@(!?%\w+)\s+)?([\w.]+)(?:\s+(.+?))?;",line)
            if not instr:
                raise UnsupportedPTX(f"Unsupported PTX line {line}")
            pred, op, args = instr.groups()
            families = (r"ret|bra|cvta[.]to[.]global[.]u64|(?:or|and)[.]pred",
                        r"(?:ld|st)[.]global(?:[.]v4)?[.]b32|ld[.]param[.]b(?:32|64)",
                        r"mov[.][bu](?:32|64)|cvt[.][su](?:32|64)[.][su](?:32|64)",
                        r"setp[.](?:lt|le|gt|ge|eq|ne)[.][su](?:32|64)",
                        r"(?:mul[.]wide|mad[.]lo|add|sub|mul[.]lo)[.][su](?:32|64)",
                        r"(?:and|or|xor|shl)[.]b(?:32|64)|shr[.][su](?:32|64)")
            if not any(re.fullmatch(family,op) for family in families) or op.endswith(("wide.u64","wide.s64")):
                raise UnsupportedPTX(f"Unsupported instruction {op}")
            code.append(Instruction(op,parse_args(args or ""),pred))
        if len(code)>512:
            raise UnsupportedPTX("Instruction limit exceeded")
        for pc, inst in enumerate(code):
            if inst.op == "bra":
                if len(inst.args)!=1 or not pc < labels.get(inst.args[0],-1) < len(code):
                    raise UnsupportedPTX("Only forward branches to defined instructions are supported")
        kernels[name] = Kernel(name,tuple(params),regs,tuple(code),labels)
    if not kernels:
        raise UnsupportedPTX("No kernels")
    return kernels


def bits(value, width):
    return z3.BitVecVal(value,width)


def resize(value, width, signed=False):
    old = value.size()
    if old == width:
        return value
    if old > width:
        return z3.Extract(width-1,0,value)
    return (z3.SignExt if signed else z3.ZeroExt)(width-old,value)


def word_at(memory, offset):
    return z3.Concat(*(z3.Select(memory,offset+i) for i in (3,2,1,0)))


def source_memory(base):
    return z3.Array("initial_"+base,z3.BitVecSort(64),z3.BitVecSort(8))


class Executor:
    def __init__(self, kernel, arguments, special):
        self.kernel = kernel
        if len(arguments)!=len(kernel.parameters):
            raise UnsupportedPTX("Kernel ABI arity mismatch")
        self.parameters = {}
        self.memory = {}
        for p,v in zip(kernel.parameters,arguments,strict=True):
            if p.pointer:
                if not isinstance(v,Pointer) or v.global_space or v.offset.size()!=64:
                    raise UnsupportedPTX("Expected a generic 64-bit pointer")
                self.memory[v.base] = source_memory(v.base)
            elif not z3.is_bv(v) or v.size()!=p.bits:
                raise UnsupportedPTX("Kernel argument width mismatch")
            self.parameters[p.name] = v
        self.special = special

    @staticmethod
    def value(reg, token, width):
        if re.fullmatch(r"-?(?:0[xX][0-9A-Fa-f]+|\d+)",token):
            return bits(int(token,0),width)
        v = reg.get(token)
        if isinstance(v, Pointer) and width==64:
            return v
        if not z3.is_bv(v) or v.size()!=width:
            raise UnsupportedPTX(f"Undefined or wrong-width input {token}")
        return v

    def write(self, reg, name, v):
        ty = self.kernel.reg_types.get(name)
        expected = "b64" if isinstance(v,Pointer) else ("pred" if z3.is_bool(v) else f"b{v.size()}")
        if ty!=expected:
            raise UnsupportedPTX(f"Wrong output type for {name}, expected {expected}")
        reg[name] = v if isinstance(v,Pointer) else z3.simplify(v)

    @staticmethod
    def condition(reg, name):
        v = reg.get(name.lstrip("!"))
        if not z3.is_bool(v):
            raise UnsupportedPTX("Undefined predicate")
        return z3.Not(v) if name.startswith("!") else v

    def data_address(self,reg,operand):
        m = re.fullmatch(r"\[(%\w+)([+-]\d+)?\]",operand)
        if not m:
            raise UnsupportedPTX("Unsupported global addressing operand")
        ptr = reg.get(m[1])
        if not isinstance(ptr, Pointer) or not ptr.global_space:
            raise UnsupportedPTX("Global access requires a derived global pointer")
        return Pointer(ptr.base,z3.simplify(ptr.offset+int(m[2] or 0)),True)

    def data(self,reg,mem,events,op,args):
        m = re.fullmatch(r"(ld|st)\.global(\.v4)?\.b32",op)
        if not m or len(args)!=2:
            raise UnsupportedPTX(f"Unsupported memory operation {op}")
        load = m[1]=="ld"
        value,operand = args if load else args[::-1]
        ptr = self.data_address(reg,operand)
        if m[2]:
            v = re.fullmatch(r"\{\s*(%\w+(?:\s*,\s*%\w+){3})\s*\}",value)
            if not v:
                raise UnsupportedPTX("Expected four vector components")
            names = tuple(map(str.strip,v[1].split(",")))
            if load and len(set(names))!=len(names):
                raise UnsupportedPTX("Overlapping vector load destinations")
        else:
            names = (value,)
        words = []
        for i,name in enumerate(names):
            offset = ptr.offset+4*i
            if load:
                word = word_at(mem[ptr.base],offset)
                self.write(reg,name,word)
            else:
                word = self.value(reg,name,32)
                for b in range(4):
                    mem[ptr.base] = z3.Store(mem[ptr.base],offset+b,z3.Extract(8*b+7,8*b,word))
            words.append(word)
        events.append(Event("read" if load else "write",ptr,tuple(words)))

    def step(self,reg,mem,events,inst):
        op, args = inst.op, inst.args
        if op.startswith(("ld.global.","st.global.")):
            self.data(reg,mem,events,op,args)
            return
        if not args:
            raise UnsupportedPTX(f"Missing operands for {op}")
        dst, *src = args
        val = lambda token,w: self.value(reg,token,w)
        if re.fullmatch(r"ld\.param\.b(32|64)",op) and len(src)==1:
            name = re.fullmatch(r"\[(\w+)\]",src[0])
            if not name or name[1] not in self.parameters:
                raise UnsupportedPTX("Unknown kernel parameter")
            out = self.parameters[name[1]]
            width = 64 if isinstance(out,Pointer) else out.size()
            if op!=f"ld.param.b{width}":
                raise UnsupportedPTX("Partial parameter loads unsupported")
        elif op=="cvta.to.global.u64" and len(src)==1:
            p = val(src[0],64)
            if not isinstance(p,Pointer) or p.global_space:
                raise UnsupportedPTX("Unsupported pointer conversion")
            out = Pointer(p.base,p.offset,True)
        elif re.fullmatch(r"mov\.[bu](32|64)",op) and len(src)==1:
            width = int(op[-2:])
            if src[0] in self.special:
                out = self.special[src[0]]
                if out.size()!=width:
                    raise UnsupportedPTX("Special register width mismatch")
            else:
                out = val(src[0],width)
        elif op in ("or.pred","and.pred") and len(src)==2:
            a,b = (self.condition(reg,s) for s in src)
            out = z3.Or(a,b) if op=="or.pred" else z3.And(a,b)
        elif (m:=re.fullmatch(r"setp\.(lt|le|gt|ge|eq|ne)\.([su])(32|64)",op)) and len(src)==2:
            a,b = (val(s,int(m[3])) for s in src)
            if isinstance(a,Pointer) or isinstance(b,Pointer):
                raise UnsupportedPTX("Pointer comparisons unsupported")
            if m[2]=="s":
                cmp = {"lt":a<b,"le":a<=b,"gt":a>b,"ge":a>=b}
            else:
                cmp = {"lt":z3.ULT(a,b),"le":z3.ULE(a,b),"gt":z3.UGT(a,b),"ge":z3.UGE(a,b)}
            out = (cmp|{"eq":a==b,"ne":a!=b})[m[1]]
        elif (m:=re.fullmatch(r"cvt\.[su](32|64)\.([su])(32|64)",op)) and len(src)==1:
            a = val(src[0],int(m[3]))
            if isinstance(a,Pointer):
                raise UnsupportedPTX("Integer conversion of pointer")
            out = resize(a,int(m[1]),m[2]=="s")
        elif (m:=re.fullmatch(r"(mul\.wide|mad\.lo|add|sub|mul\.lo|and|or|xor|shl|shr)\.([sub])(32|64)",op)):
            kind, sign, width = m[1],m[2],int(m[3])
            valid = {"mul.wide":"su","mad.lo":"su","add":"su","sub":"su","mul.lo":"su",
                     "and":"b","or":"b","xor":"b","shl":"b","shr":"su"}
            if sign not in valid[kind] or len(src)!=(3 if kind=="mad.lo" else 2):
                raise UnsupportedPTX(f"Invalid operation {op}")
            a = val(src[0],width)
            b = val(src[1],32 if kind in ("shl","shr") else width)
            if isinstance(a,Pointer) or isinstance(b,Pointer):
                if kind!="add" or isinstance(a,Pointer)==isinstance(b,Pointer):
                    raise UnsupportedPTX("Unsupported pointer arithmetic")
                ptr,delta = (a,b) if isinstance(a,Pointer) else (b,a)
                out = Pointer(ptr.base,z3.simplify(ptr.offset+delta),ptr.global_space)
            elif kind=="mul.wide":
                if width!=32:
                    raise UnsupportedPTX("Unsupported wide multiply")
                out = resize(a,64,sign=="s")*resize(b,64,sign=="s")
            elif kind=="mad.lo":
                c = val(src[2],width)
                if isinstance(c,Pointer):
                    raise UnsupportedPTX("Unsupported pointer multiply-add")
                out = a*b+c
            elif kind in ("shl","shr"):
                count = resize(b,width)
                out = a<<count if kind=="shl" else (a>>count if sign=="s" else z3.LShR(a,count))
            else:
                out = {"add":lambda:a+b,"sub":lambda:a-b,"mul.lo":lambda:a*b,
                       "and":lambda:a&b,"or":lambda:a|b,"xor":lambda:a^b}[kind]()
        else:
            raise UnsupportedPTX(f"Unsupported instruction {op}")
        self.write(reg,dst,out)

    def paths(self):
        todo = [(0,{},self.memory.copy(),[],z3.BoolVal(True))]
        completed = []
        forks = 0
        while todo:
            pc, reg, mem, events, cond = todo.pop()
            while pc < len(self.kernel.code):
                inst = self.kernel.code[pc]
                pc += 1
                if inst.predicate:
                    guard = self.condition(reg,inst.predicate)
                    # Keep the skip path independent of all writes on the taken path.
                    todo.append((pc,reg.copy(),mem.copy(),events.copy(),z3.And(cond,z3.Not(guard))))
                    cond = z3.And(cond,guard)
                    forks += 1
                    if forks>1024:
                        raise UnsupportedPTX("Path enumeration limit exceeded")
                if inst.op=="ret" and not inst.args:
                    completed.append(Trace(z3.simplify(cond),tuple(events)))
                    break
                if inst.op=="bra":
                    pc = self.kernel.labels[inst.args[0]]
                    continue
                self.step(reg,mem,events,inst)
            else:
                raise UnsupportedPTX("Execution fell off end of entry")
        return completed
