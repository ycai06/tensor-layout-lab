"""Archive and independently replay PTX layout obligations and concrete trace witnesses."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from layoutlab.certificate import ROOT,kernel_artifact
from layoutlab.ptx import parse
from layoutlab.ptx_contract import VARIANTS
from layoutlab.ptx_verify import verify,replay_witness
from layoutlab.replay import query_signature,secondary


def audit(ptx,directory,replay,second,ms,nvcc):
    data=ptx.read_bytes()
    kernels=parse(data.decode())
    source=ROOT/"research/cuda/layout_ptx.cu"
    if nvcc:
        with tempfile.TemporaryDirectory() as tmp:
            rebuilt=Path(tmp)/"layout.ptx"
            subprocess.run([nvcc,"-ptx","-arch=compute_120","-O3",str(source),"-o",str(rebuilt)],check=True)
            if rebuilt.read_bytes()!=data:
                raise ValueError("Recompilation differs from archived PTX")
    info=dict(ptx_sha256=sha256(data).hexdigest(),cuda_sha256=sha256(source.read_bytes()).hexdigest(),
              target="sm_120",version="9.2")
    manifest=directory/"manifest.json"
    archived=json.loads(manifest.read_text()) if replay else None
    if replay and info!=archived["input"]:
        raise ValueError("Compilation inputs differ")
    if not replay and directory.exists():
        raise ValueError("Select a new evidence directory")
    cases,controls,stats={},[],Counter()
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        staging=Path(tmp)/"evidence"
        staging.mkdir()
        for name,k in kernels.items():
            for variant in ["original",*sorted(VARIANTS[name])]:
                label=f"{name}-{variant}"
                result,queries=verify(k,variant,ms,check_bounds=variant=="original")
                details={}
                for key,smt in queries.items():
                    filename=f"{label}-{key}.smt2"
                    current=result["checks"][key]
                    if replay:
                        stored=(directory/filename).read_text()
                        if query_signature(stored)!=query_signature(smt):
                            raise ValueError(f"Changed query {filename}")
                        info_check=archived["cases"][label]["checks"][key]
                        if info_check["result"]!="unknown" and current["result"]!=info_check["result"]:
                            raise ValueError(f"Outcome changed for {filename}")
                    else:
                        stored=smt
                        (staging/filename).write_text(stored)
                        info_check=dict(current)
                    if key=="nonempty" and current["result"]!="sat":
                        raise ValueError(f"Infeasible or unresolved input domain for {label}")
                    if variant=="original" and key not in ("bounds","nonempty") and current["result"]!="unsat":
                        raise ValueError(f"Original PTX failed {key}")
                    if key=="bounds" and variant=="original" and current["result"]=="sat":
                        raise ValueError("Out-of-bounds original PTX")
                    if "witness" in info_check:
                        if not replay_witness(k,variant,key,info_check["witness"],ms):
                            raise ValueError(f"Non-replayable witness in {filename}")
                    if second:
                        outcome,note=secondary(stored,ms,second)
                        if current["result"] not in ("unknown",outcome) and outcome!="unknown":
                            raise ValueError(f"Solvers disagree on {filename}: {outcome} {note}")
                        if outcome=="error":
                            raise ValueError(note)
                        stats["second_"+outcome]+=1
                        if not replay:
                            info_check["cvc5"]=outcome
                    details[key]=info_check
                    stats["z3_"+current["result"]]+=1
                if variant!="original":
                    key={"top_left":"event_sequence","plain_column":"byte_offsets",
                         "zero_halo":"stored_values","reversed_words":"stored_values"}[variant]
                    witness=details[key].get("witness")
                    if not witness:
                        raise ValueError(f"Negative control {variant} produced no witness")
                    controls.append(dict(entry=name,variant=variant,check=key,witness=witness))
                cases[label]=result|{"checks":details}
        if replay:
            expected_files={f"{case}-{key}.smt2" for case,detail in cases.items() for key in detail["checks"]}
            if {p.name for p in directory.glob("*.smt2")}!=expected_files:
                raise ValueError("Unexpected archive query set")
            if cases!=archived["cases"] or json.loads((directory/"controls.json").read_text())!=controls:
                raise ValueError("Evidence manifest differs")
        proof=ROOT/"proofs/PtxBounds.v"
        kernel_artifact({"lemma":"contiguous_row_span","tile_coverage":"grid_lane_unique"},
                        proof.read_text(),(directory if replay else staging)/"row-lemma",replay)
        if not replay:
            (staging/"manifest.json").write_text(json.dumps(dict(input=info,cases=cases),indent=2)+"\n")
            (staging/"controls.json").write_text(json.dumps(controls,indent=2)+"\n")
            staging.rename(directory)
    return dict(queries=sum(v for k,v in stats.items() if k.startswith("z3_")),controls=len(controls),
                results=dict(stats),row_lemma="Coq checked")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    p.add_argument("--nvcc",type=Path)
    p.add_argument("--timeout-ms",type=int,default=2500)
    a=p.parse_args()
    print(json.dumps(audit(a.ptx,a.directory,a.replay,a.cvc5,a.timeout_ms,a.nvcc),indent=2))
