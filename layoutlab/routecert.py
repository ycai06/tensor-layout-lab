"""Kernel-check minimum communication scopes and a concrete affine route."""
import argparse
import json
from pathlib import Path
import sys

from .bitcert import nums
from .bitlinear import BitMap
from .certificate import kernel_artifact
from .routing import Distribution,SCOPES,find_route,verify_route


def render(src,dst,proof):
    if not verify_route(src,dst,proof): raise ValueError("Invalid routing certificate")
    out_bits=src.logical.output_bits
    cap_s=1<<src.logical.input_bits
    cap_d=1<<dst.logical.input_bits
    off_s,off_d=src.logical.offset,dst.logical.offset
    pieces=["From Coq Require Import NArith List.","From LayoutLab Require Import BitLinear Routes.",
            "Import ListNotations.","Open Scope N_scope.",
            f"Definition source : list N := {nums(src.logical.columns)}.",
            f"Definition destination : list N := {nums(dst.logical.columns)}."]
    for claim in proof["attempts"]:
        scope=claim["scope"]
        level=SCOPES.index(scope)+1
        ls,ld=sum(src.widths[:level]),sum(dst.widths[:level])
        h=src.logical.input_bits-ls
        if "route" in claim:
            route=BitMap.parse(claim["route"])
            thm=f"within_{scope}"
            pieces.append(f"""Definition route : list N := {nums(route.columns)}.
Theorem {thm} : forall y, y < {cap_d} ->
  let x:=affine route {route.offset} y in
  x < {cap_s} /\\ affine source {off_s} x = affine destination {off_d} y /\\
  N.shiftr x {ls} = N.shiftr y {ld}.
Proof.
  apply (valid_route {ls}%nat {ld}%nat {h}%nat source destination route {off_s} {off_d} {route.offset});
    first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity].
Qed.""")
        else:
            y=claim["destination"]
            mask=claim["annihilator"]
            obs=nums((mask>>i)&1 for i in range(out_bits+h))
            target=f"(affine destination {off_d} {y})"
            identity=f"(N.shiftr {y} {ld})"
            thm=f"impossible_within_{scope}"
            pieces.append(f"""Theorem {thm} : {y} < {cap_d} /\\ forall x, x < {cap_s} ->
  ~ (affine source {off_s} x = {target} /\\ N.shiftr x {ls} = {identity}).
Proof.
  split; [vm_compute; reflexivity | ].
  apply (no_local_owner source {off_s} {ls}%nat {h}%nat {out_bits} {obs} {target} {identity});
    vm_compute; discriminate || reflexivity.
Qed.""")
        pieces.append(f"Print Assumptions {thm}.")
    return "\n\n".join(pieces)+"\n"


def check_case(spec,directory,replaying=False):
    if set(spec)!={"source","destination"}: raise ValueError("Expected source and destination distributions")
    src,dst=(Distribution.parse(spec[k]) for k in ("source","destination"))
    proof=find_route(src,dst)
    kernel_artifact(spec,render(src,dst,proof),directory,replaying,{"certificate.json":proof})
    return proof["minimum_scope"]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    try:
        scope=check_case(json.loads(a.spec.read_text()),a.directory,a.replay)
        print(json.dumps({"minimum_scope":scope,"kernel_checked":True}))
    except (OSError,ValueError,RuntimeError) as exc:
        print(str(exc),file=sys.stderr)
        sys.exit(2)
