"""Build and replay Coq certificates for finite affine bit maps."""
import argparse
import json
from pathlib import Path
import sys

from .bitlinear import BitMap,certificate,verify_certificate
from .certificate import kernel_artifact


def nums(seq):
    return "["+"; ".join(map(str,seq))+"]"


def render(transform,cert):
    if not verify_certificate(transform,cert): raise ValueError("Invalid bit-map certificate")
    n,m,r=transform.input_bits,transform.output_bits,cert["rank"]
    cs=nums(transform.columns)
    off=transform.offset
    basis=nums(transform.columns[i] for i in cert["independent"])
    embed=nums(1<<i for i in cert["independent"])
    decoder=nums(cert["decode"]["columns"])
    coords=nums(cert["coordinates"])
    arithmetic="vm_compute; reflexivity"
    bounds="repeat constructor; vm_compute; reflexivity"
    rank_stmt=f"""Theorem rank_parametrization :
  (forall u v, u < {1<<r} -> v < {1<<r} ->
    affine basis {off} u = affine basis {off} v -> u=v) /\\
  (forall y, (exists x, x < {1<<n} /\\ affine columns {off} x=y) <->
             (exists u, u < {1<<r} /\\ affine basis {off} u=y)).
Proof.
  apply (rank_image {n}%nat {r}%nat columns basis {decoder} {coords} {embed} {off});
    first [{arithmetic} | {bounds}].
Qed."""
    if r==n:
        left=nums(cert["injectivity"]["left_inverse"]["columns"])
        inj=f"""Theorem input_claim : forall x y, x<{1<<n} -> y<{1<<n} ->
  affine columns {off} x=affine columns {off} y -> x=y.
Proof. apply (affine_injective {n}%nat columns {left} {off}); {arithmetic}. Qed."""
    else:
        x,y=cert["injectivity"]["collision"]
        inj=f"""Theorem input_claim : {x}<{1<<n} /\\ {y}<{1<<n} /\\ {x}<>{y} /\\
  affine columns {off} {x}=affine columns {off} {y}.
Proof. repeat split; vm_compute; discriminate || reflexivity. Qed."""
    if r==m:
        right=nums(cert["surjectivity"]["right_inverse"]["columns"])
        surj=f"""Theorem output_claim : forall y, y<{1<<m} ->
  exists x, x<{1<<n} /\\ affine columns {off} x=y.
Proof. apply (affine_surjective {n}%nat {m}%nat columns {off} {right});
  first [{arithmetic} | {bounds}]. Qed."""
    else:
        missed=cert["surjectivity"]["missing"]
        mask=cert["surjectivity"]["annihilator"]
        observer=nums((mask>>i)&1 for i in range(m))
        surj=f"""Theorem output_claim : {missed}<{1<<m} /\\ forall x, affine columns {off} x<>{missed}.
Proof. split; [ {arithmetic} | apply (annihilator_missing columns {off} {observer} {missed});
   vm_compute; discriminate || reflexivity ]. Qed."""
    return f"""From Coq Require Import NArith List.
From LayoutLab Require Import BitLinear.
Import ListNotations.
Open Scope N_scope.

Definition columns : list N := {cs}.
Definition basis : list N := {basis}.

{rank_stmt}

{inj}

{surj}

Print Assumptions rank_parametrization.
Print Assumptions input_claim.
Print Assumptions output_claim.
"""


def check_artifact(spec,directory,replaying=False):
    transform=BitMap.parse(spec)
    cert=certificate(transform)
    source=render(transform,cert)
    kernel_artifact(spec,source,directory,replaying,{"certificate.json":cert})
    return {"input_bits":transform.input_bits,"output_bits":transform.output_bits,"rank":cert["rank"],
            "injective":cert["rank"]==transform.input_bits,"surjective":cert["rank"]==transform.output_bits}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    try:
        print(json.dumps(check_artifact(json.loads(a.spec.read_text()),a.directory,a.replay),indent=2))
    except (OSError,ValueError,RuntimeError) as e:
        print(str(e),file=sys.stderr)
        sys.exit(2)
