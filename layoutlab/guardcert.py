"""Generate a kernel-checkable correspondence between forward view relations and inverse reads."""
import argparse
from dataclasses import dataclass
import json
from itertools import product
from pathlib import Path
from .certificate import coq_expr, kernel_artifact
from .layout import compile_layout
from .oracle import check_domain, enumerate_view
from .verify import Investigation


def nested(items,empty,op):
    result=empty
    for item in reversed(list(items)): result=op(item,result)
    return result


def typ(n): return nested(["Z"]*n,"unit",lambda a,b:f"({a} * {b})%type")
def tup(items): return nested(items,"tt",lambda a,b:f"({a},{b})")
def pattern(n): return nested([f"u{i}" for i in range(n)],"[]",lambda a,b:f"[{a} {b}]")
def conj(items): return nested(items,"True",lambda a,b:f"({a} /\\ {b})")
def dims(shape): return f"(fun v : {typ(len(shape))} => {conj([f'within {d} {x}' for d,x in zip(shape,coordinates('v',len(shape)),strict=True)])})"


def coordinates(v,n):
    result=[]
    for _ in range(n):
        result.append(f"(fst {v})")
        v=f"(snd {v})"
    return result


def predicate(expr,params,axes):
    if type(expr) is bool: return "true" if expr else "false"
    if type(expr) is int or isinstance(expr,str): return coq_expr(expr,params)
    op=expr[0]
    if op=="idx": return axes[expr[1]]
    a=predicate(expr[1],params,axes)
    if op=="not": return f"(negb {a})"
    b=predicate(expr[2],params,axes)
    if op in ("+","-","*","div","mod"): return f"({a} { {'div':'/'}.get(op,op) } {b})"
    function={"and":"andb","or":"orb","=":"Z.eqb","<":"Z.ltb","<=":"Z.leb"}[op]
    return f"({function} {a} {b})"


@dataclass
class Local:
    after:list
    before_axes:list
    after_axes:list
    source:str
    target:str
    forward:str
    backward:str
    lemma:str


def local_op(op,shape,symbols):
    def val(k): return coq_expr(op[k],symbols)
    a=op["axis"];n=shape[a];kind=op["op"]
    after=shape.copy();src=[a];dst=[a]
    if kind=="tile":
        k=val("size");after[a:a+1]=[f"(tiles {n} {k})",k];dst=[a,a+1]
        f,b,lemma=f"(tiled {k})",f"(untile {n} {k})","tile_correct"
    elif kind=="merge":
        k=shape[a+1];after[a:a+2]=[f"({n}*{k})"];src=[a,a+1]
        f,b,lemma=f"(merged {k})",f"(split_index {k})","merge_correct"
    elif kind=="pad":
        l,r=val("left"),val("right");after[a]=f"({l}+{n}+{r})"
        f,b,lemma=f"(padded {l})",f"(unpad {n} {l})","pad_correct"
    elif kind=="slice":
        start,step,count=(val(s) for s in ("start","step","count"));after[a]=count
        f,b,lemma=f"(sliced {start} {step})",f"(unslice {start} {step})","slice_correct"
    elif kind=="broadcast":
        after[a]=val("size")
        f,b,lemma="(fun x (_:Z)=>x=0)","(fun _:Z=>Some 0)","broadcast_correct"
    elif kind=="swizzle":
        src=dst=[a,op["source"]];bits=val("bits")
        f=f"(fun x y : Z*Z => snd y=snd x /\\ fst y=xor_forward {bits} (fst x) (snd x))"
        b=f"(fun y : Z*Z => Some (xor_backward {bits} (fst y) (snd y),snd y))"
        lemma="swizzle_correct"
    else: raise ValueError("unknown local stage")
    def dom(ds,ids):
        ds=[f"(within {ds[j]})" for j in ids]
        return ds[0] if len(ids)==1 else f"(both {ds[0]} {ds[1]})"
    return Local(after,src,dst,dom(shape,src),dom(after,dst),f,b,lemma)


def split_tuple(rank,chosen):
    axes=coordinates("v",rank)
    context=tup([v for i,v in enumerate(axes) if i not in chosen])
    x=[axes[i] for i in chosen]
    local=x[0] if len(x)==1 else "("+",".join(x)+")"
    return f"(fun v : {typ(rank)} => ({context},{local}))"


def join_tuple(rank,chosen):
    ctx=iter(coordinates("(fst v)",rank-len(chosen)))
    local=["(snd v)"] if len(chosen)==1 else ["(fst (snd v))","(snd (snd v))"]
    terms=[local[chosen.index(i)] if i in chosen else next(ctx) for i in range(rank)]
    local_type="Z" if len(chosen)==1 else "(Z*Z)%type"
    return f"(fun v : ({typ(rank-len(chosen))} * {local_type})%type => {tup(terms)})"


def permute(order):
    axes=coordinates("v",len(order))
    return f"(fun v : {typ(len(order))} => {tup([axes[j] for j in order])})"


def compile_steps(spec,symbols):
    shape=[coq_expr(d,symbols) for d in spec["shape"]]
    lines=[f"Definition box0 := {dims(shape)}.",
           f"Definition forwards0 (x y:{typ(len(shape))}) := x=y.",
           f"Definition pull0 (y:{typ(len(shape))}) := Some y.",
           "Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed."]
    for i,op in enumerate(spec.get("ops",[]),1):
        kind=op["op"];prev=i-1;pattern_in=pattern(len(shape))
        if kind=="mask":
            pred=predicate(op["predicate"],symbols,coordinates("v",len(shape)))
            definitions=[f"Definition guard{i} (v:{typ(len(shape))}) := {pred}."]
            f=f"(fun x y=>x=y /\\ guard{i} x=true)"
            b=f"(fun y=>if guard{i} y then Some y else None)"
            after=shape
            proof="apply mask_correct."
        elif kind=="permute":
            order=op["order"];after=[shape[j] for j in order]
            definitions=[f"Definition to{i} := {permute(order)}.",
                         f"Definition inv{i} := {permute([order.index(j) for j in range(len(order))])}."]
            f=f"(fun x y=>to{i} x=y)";b=f"(fun y=>Some (inv{i} y))"
            proof=(f"apply bijection_correct.\n  - intros {pattern_in}; cbv beta iota zeta delta [box{prev} box{i} to{i} inv{i} fst snd]; intuition.\n"
                   f"  - intros {pattern_in} _; reflexivity.")
        else:
            l=local_op(op,shape,symbols);after=l.after
            context=[d for j,d in enumerate(shape) if j not in l.before_axes]
            split,join,dest=f"separate{i}",f"restore{i}",f"destination{i}"
            definitions=[f"Definition {split} := {split_tuple(len(shape),l.before_axes)}.",
                         f"Definition {join} := {join_tuple(len(shape),l.before_axes)}.",
                         f"Definition {dest} := {split_tuple(len(after),l.after_axes)}."]
            f=f"(axis_forward {split} {dest} {l.forward})";b=f"(axis_backward {join} {dest} {l.backward})"
            restpat="[a b]" if len(l.before_axes)==2 else "a"
            proof=(f"eapply correct_axis with (context:={dims(context)}) (sx:={l.source}) (ty:={l.target}).\n"
                   f"  - intros {pattern_in}; reflexivity.\n"
                   f"  - intros [{pattern(len(context))} {restpat}]; reflexivity.\n"
                   f"  - intros {pattern_in}; cbv beta iota zeta delta [box{prev} both {split} fst snd]; tauto.\n"
                   f"  - intros {pattern(len(after))}; cbv beta iota zeta delta [box{i} both {dest} fst snd]; tauto.\n")
            if kind=="broadcast":
                proof+=f"  - replace {shape[op['axis']]} with 1 by (unfold tiles in *; nia). apply broadcast_correct."
            else:
                proof+=f"  - apply {l.lemma}; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]]."
        lines.extend([f"Definition box{i} := {dims(after)}.",*definitions,
                      f"Definition step{i} : {typ(len(shape))} -> {typ(len(after))} -> Prop := {f}.",
                      f"Definition back{i} : {typ(len(after))} -> option {typ(len(shape))} := {b}.",
                      f"Lemma stage{i}_correct : correct box{prev} box{i} step{i} back{i}.\nProof. unfold step{i},back{i}. {proof}\nQed.",
                      f"Definition forwards{i} := compose box{prev} forwards{prev} step{i}.",
                      f"Definition pull{i} := bind back{i} pull{prev}.",
                      f"Lemma correct{i} : correct box0 box{i} forwards{i} pull{i}.\nProof. apply correct_compose; [exact correct{prev}|exact stage{i}_correct]. Qed."])
        shape=after
    return lines,shape


def wellformed(view,symbols):
    shape=[coq_expr(x,symbols) for x in view["shape"]]
    requirements=[f"0<{d}" for d in shape]
    for op in view.get("ops",[]):
        kind=op["op"]
        if kind=="mask": continue
        if kind=="permute":
            shape=[shape[j] for j in op["order"]]
            continue
        n=shape[op["axis"]]
        def term(k): return coq_expr(op[k],symbols)
        if kind=="slice":
            s,d,c=(term(k) for k in ("start","step","count"))
            requirements.extend([f"{d}<>0",f"0<{c}",f"0<={s}<{n}",f"0<={s}+{d}*({c}-1)<{n}"])
        elif kind=="broadcast": requirements.extend([f"{n}=1",f"0<{term('size')}"])
        elif kind=="pad": requirements.extend([f"0<={term('left')}",f"0<={term('right')}"])
        elif kind=="swizzle": requirements.append(f"{n} mod (2^{term('bits')})=0")
        shape=local_op(op,shape,symbols).after
        requirements.extend(f"0<{x}" for x in shape)
    return list(dict.fromkeys(requirements))


def oracle_examples(spec, selected, symbols, samples):
    """Compute independent expectations and bind them to the checked Coq reader."""
    lines = []
    counts = []
    for i, assignment in enumerate(samples):
        check_domain(spec, assignment)
        table = enumerate_view(selected, assignment)
        indices = list(product(*(range(n) for n in table.shape)))
        if len(indices) > 4096:
            raise ValueError("A proof sample is limited to 4096 output coordinates")
        arguments = " ".join(f"({assignment[name]})" for name in symbols)
        exported = f"(observable {arguments})"
        coords = "; ".join(tup(map(str, index)) for index in indices)
        expected = []
        for index in indices:
            cell = table.read(index)
            expected.append("None" if cell is None else f"Some ({cell[1]})")
        shape = tup(map(str, table.shape))
        lines.extend([
            f"Example shape_sample{i} : fst (snd {exported}) = {shape}.",
            "Proof. vm_compute; reflexivity. Qed.",
            f"Example read_sample{i} : List.map (snd (snd {exported})) [{coords}] ="
            f" [{'; '.join(expected)}].",
            "Proof. vm_compute; reflexivity. Qed.",
        ])
        counts.append({"parameters": assignment, "shape": list(table.shape),
                       "live": len(table.cells), "masked": len(indices)-len(table.cells)})
    return lines, counts


def render(spec,side,samples=(),export=False):
    if side not in ("left","right","layout","view") or side not in spec: raise ValueError("missing selected view")
    params=spec.get("parameters",{})
    where=spec.get("where",[])
    run=Investigation(params,3000,where)
    selected=spec[side]
    compile_layout(selected,run.env)
    nonempty=run.check_domain()
    if nonempty is not None: raise ValueError(nonempty.reason)
    symbols={name:f"p{i}" for i,name in enumerate(params)}
    conditions=[]
    for name,(lo,hi) in params.items():
        conditions.append(f"({lo}) <= {symbols[name]}")
        if hi is not None: conditions.append(f"{symbols[name]} <= ({hi})")
    for op,x,y in where: conditions.append(f"{coq_expr(x,symbols)} {op} {coq_expr(y,symbols)}")
    lines=["From Coq Require Import ZArith Bool Lia Ring.","From LayoutLab Require Import Guarded.","Open Scope Z_scope."]
    binder=" ".join(symbols.values())
    if binder:
        values=", ".join(f"({run.domain_witness['parameters'][p]})" for p in params)
        lines.extend([f"Theorem declared_domain_has_instance : exists {binder} : Z, {conj(conditions)}.",
                      f"Proof. exists {values}; repeat split; vm_compute; discriminate || reflexivity || congruence. Qed."])
    lines.append("Section SelectedView.")
    if binder: lines.append(f"Variables {binder} : Z.")
    lines.extend(f"Hypothesis domain{i} : {c}." for i,c in enumerate(conditions))
    if not binder and conditions:
        # A constant where clause is checked by computation outside the section.
        lines.insert(3,f"Theorem declared_domain_has_instance : {conj(conditions)}. Proof. repeat split; nia. Qed.")
    requirements=wellformed(selected,symbols)
    lines.append(f"Lemma view_well_formed : {conj(requirements)}.\nProof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.")
    steps,outshape=compile_steps(selected,symbols)
    # Make derived positivity and stage premises available to every local proof.
    for i,s in enumerate(steps):
        if s.startswith("Lemma stage"):
            s=s.replace("Proof. unfold step","Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\\ _ => destruct WF as [? WF] end. unfold step")
            steps[i]=s
    lines.extend(steps)
    coords=coordinates("x",len(selected["shape"]))
    if "strides" in selected:
        terms=[f"({a}*{coq_expr(b,symbols)})" for a,b in zip(coords,selected["strides"],strict=True)]
        linear="("+"+".join(terms)+")"
    else:
        linear=coords[0]
        for a,extent in zip(coords[1:],selected["shape"][1:],strict=True):
            linear=f"({linear}*{coq_expr(extent,symbols)}+{a})"
    m=len(selected.get("ops",[]))
    lines.extend([f"Definition root_element (x:{typ(len(coords))}) := {coq_expr(selected.get('offset',0),symbols)}+{linear}.",
                  f"Definition read_element (y:{typ(len(outshape))}) := map_option root_element (pull{m} y).",
                  f"Theorem read_agrees_with_forward : forall y, box{m} y -> forall addr,\n  read_element y=Some addr <-> exists x, box0 x /\\ forwards{m} x y /\\ root_element x=addr.",
                  f"Proof. apply observed_exact. exact correct{m}. Qed.","End SelectedView.",
                  "Print Assumptions view_well_formed.","Print Assumptions read_agrees_with_forward."])
    if samples or export:
        end = lines.index("End SelectedView.")
        lines.insert(end, f"Definition observable := ({tup(list(symbols.values()))},"
                          f"({tup(outshape)},read_element)).")
        if export:
            lines.insert(end+1, f"Definition domain_box := ({tup(list(symbols.values()))}, box{m}).")
    if samples:
        lines[0] = "From Coq Require Import ZArith Bool Lia Ring List.\nImport ListNotations."
        sample_lines, _ = oracle_examples(spec, selected, symbols, samples)
        lines.extend(sample_lines)
    return "\n\n".join(lines)+"\n"


def check_case(spec,side,directory,replay=False,samples=None):
    if samples is None and replay:
        selection = json.loads((directory/"selection.json").read_text())
        samples = selection.get("samples", [])
    samples = samples or []
    source=render(spec,side,samples)
    selection = {"view":side}
    records = {"selection.json":selection}
    if samples:
        selection["samples"] = samples
        _, counts = oracle_examples(spec, spec[side], spec.get("parameters",{}), samples)
        records["oracle.json"] = counts
    kernel_artifact(spec,source,directory,replay,records)
    return {"view":side,"stages":len(spec[side].get("ops",[])),"kernel_checked":True}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path);p.add_argument("directory",type=Path)
    p.add_argument("--view",default="layout");p.add_argument("--replay",action="store_true")
    p.add_argument("--sample",action="append",type=json.loads,help="Concrete JSON parameter assignment for exhaustive oracle agreement")
    a=p.parse_args()
    print(json.dumps(check_case(json.loads(a.spec.read_text()),a.view,a.directory,a.replay,a.sample)))
