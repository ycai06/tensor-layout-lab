"""Check the report's linked evidence, replay coverage and normal command-line entry points."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from research.reproduce import ROOT, REPORTS, read, same


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def receipt(name):
    d = read(REPORTS / "reproduction" / (name+".json"))
    same(d["status"],"passed",name)
    return {k:v["result"] for k,v in d["steps"].items()} if "profile" in d else d["steps"]


def invoke(module, *args, expect=0):
    job=subprocess.run([sys.executable,"-m",module,*map(str,args)],cwd=ROOT,text=True,capture_output=True)
    if job.returncode!=expect:
        raise ValueError(f"{module} expected {expect}, got {job.returncode}: {job.stderr} {job.stdout[:300]}")
    return json.loads(job.stdout)


def acceptance():
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        checked={}
        for name, spec, status, code in [
            ("packed", read(ROOT/"examples/qkv-correct.json"), "proved",0),
            ("stride", read(ROOT/"examples/qkv-missing-three.json"), "refuted",1),
            ("alias", {"check":"injective","layout":{"shape":[2,3],"strides":[2,1]}}, "refuted",1),
            ("capacity", {"check":"in_bounds","layout":{"shape":[3],"strides":[-1],"offset":2},"capacity":3}, "proved",0),
            ("invalid", {"check":"injective","parameters":{"N":[0,2]},"layout":{"shape":["N"]}}, "invalid",2),
        ]:
            path=d/(name+".json")
            path.write_text(json.dumps(spec))
            evidence=d/name
            result=invoke("layoutlab",path,"--evidence",evidence,expect=code)
            same(result["status"],status,name)
            replay=invoke("layoutlab.replay",evidence)
            same(replay["replay"],"verified",name)
            checked[name]={"status":status,"exit_code":code,"queries":len(result["queries"])}
        f=d/"stride/result.json"
        changed=read(f)
        changed["witness"]["first"]["read"]["element"]+=1
        f.write_text(json.dumps(changed))
        refused=invoke("layoutlab.replay",d/"stride",expect=1)
        same(refused["replay"],"failed","mutated read")
        checked["changed_witness_rejected"]=True
        cap=d/"pair-limit.json"
        cap.write_text(json.dumps({"shape":[2,2],"strides":[2,1],"periods":[2,2],
                                   "residues":[[0,0],[0,1],[1,0],[1,1]]}))
        capped=invoke("research.periodic_alias",cap,"--pair-limit",1,expect=3)
        same(capped["status"],"unknown","limited periodic search")
        checked["periodic_pair_limit"]={"status":capped["status"],"exit_code":3}
    return checked


def audit():
    linked=Counter()
    documents = [ROOT/name for name in ("REPORT.md", "README.md", "WORKLOG.md",
                                        "examples/README.md", "reports/README.md")]
    documents.extend(sorted((ROOT/"docs").rglob("*.md")))
    for document in documents:
        name = document.relative_to(ROOT).as_posix()
        for dest in re.findall(r"\[[^\]]+\]\(([^)]+)\)", document.read_text()):
            if "://" not in dest and not dest.startswith("#"):
                if not (document.parent/dest.split("#")[0]).exists():
                    raise ValueError(f"Broken link in {name}: {dest}")
                linked[name] += 1
    inventory=read(ROOT/"research/proof_inventory.json")
    proofs=receipt("proofs")
    same(proofs["kernel_checked"]["libraries"], len(inventory["libraries"]), "library count")
    same(set(proofs["archives_compiled"]),set(inventory["cases"]),"compiled archive set")
    for name,record in proofs["libraries_compiled"].items():
        same(record["sha256"],digest(ROOT/"proofs"/(name+".v")),name)
    for name,record in proofs["archives_compiled"].items():
        same(record["sha256"],digest(REPORTS/name),name)
    regenerated=receipt("regenerate")
    same(set(regenerated),{str(Path(f).parent) for f in inventory["cases"]},"regenerated archive set")
    if any(r!={"regenerated":True,"kernel_checked":True} for r in regenerated.values()):
        raise ValueError("Incomplete Coq source regeneration")
    same(regenerated,receipt("isolated-regenerate"),"clean extraction theorem regeneration")
    queries=sorted(REPORTS.rglob("*.smt2"))
    files=Counter(f.relative_to(REPORTS).parts[0] for f in queries)
    query_set=sha256()
    for path in queries:
        entry=f"{digest(path)}  {path.relative_to(REPORTS).as_posix()}\n"
        query_set.update(entry.encode())
    a=receipt("solvers"); x=receipt("extended")
    n_generic=sum(a["generic_evidence"]["query_outcomes"].values())
    same(n_generic,sum(files[k] for k in ("smt-audit","paged-evidence","reshape-evidence","tail-lane")),"generic queries")
    counted={"general":n_generic,"affine":sum(a["affine_evidence"]["queries"].values()),
             "piecewise":sum(a["piecewise_evidence"]["queries"].values()),"ptx":x["ptx_trace"]["queries"]+
             sum(v for k,v in x["ptx_ownership"].items() if k.startswith("z3_")),
             "shared":len(read(REPORTS/"shared/ring/audit.json")["selected"]),
             "warp":sum(len(v.get("queries",[])) for v in x["warp"].values()),
             "paged-repairs":sum(1 for v in x["paged-repairs"].values() if v["lower_bound_answers"])}
    for k,n in counted.items():
        if k!="general":same(n,files[k],k)
    same(sum(files.values()),sum(counted.values()),"all stored SMT queries")
    core=receipt("full-environment-core")
    fresh=receipt("isolated-core")
    def tests(x):
        return int(re.search(r"Ran (\d+) tests", " ".join(x["unit_tests"])).group(1))
    same(tests(core),tests(fresh),"optional and minimal test discovery")
    native=receipt("native")
    for name,entry in native.items():
        if isinstance(entry,dict) and entry.get("matched_reference"):
            same(entry["sha256"],digest(REPORTS/(name+".json")),name)
    compiled={"layout":"ptx/layout.ptx","pipeline":"shared/pipeline.ptx",
              "optimized":"shared/optimized.ptx","piecewise":"piecewise-device/kernels.ptx"}
    for name, path in compiled.items():
        same(native["compiled_"+name],digest(REPORTS/path),name)
    device=receipt("device")
    for name, result in device.items():
        reference=read(REPORTS/(name+".json"))
        for field, value in result.items():
            if field not in ("device","driver_version"):
                same(value,reference[field],name+" "+field)
    periodic=read(REPORTS/"periodic-alias.json")["counts"]
    physical=read(REPORTS/"periodic-native.json")["counts"]
    large=read(REPORTS/"periodic-alias-isl.json")
    same(periodic["finite_cases"],periodic["injective"]+periodic["alias"],"finite alias decisions")
    same(physical["arrays"],physical["exact"]+physical["period_mismatch"],"NumPy mask decisions")
    large_decisions=sum(v for group in large["families"].values() for k,v in group.items() if k.startswith("confirmed_"))
    same(large_decisions,large["cases"],"large ISL decisions")
    sample=invoke("research.periodic_alias",ROOT/"examples/periodic-alias.json",expect=1)
    same([sample["first"],sample["second"],sample["address"]],[[0,2],[3,0],6],"periodic CLI collision")
    return {"file_links":dict(linked),"libraries":len(inventory["libraries"]),"regenerated_theorems":len(regenerated),
            "smt_queries":counted,"total_smt_queries":sum(counted.values()),"query_manifest_sha256":query_set.hexdigest(),"unit_tests":tests(core),
            "full_unit_result":core["unit_tests"][-1],"minimal_unit_result":fresh["unit_tests"][-1],
            "native_records":sum(isinstance(v,dict) and bool(v.get("matched_reference")) for v in native.values()),
            "byte_identical_ptx":sum(k.startswith("compiled_") for k in native),"device_reports":len(device),
            "periodic_checks":{"numpy_arrays":physical["arrays"],"finite_alias_layouts":periodic["finite_cases"],
                               "large_isl_layouts":large_decisions,"sample_alias":sample},
            "cli_acceptance":acceptance()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--output",type=Path)
    p.add_argument("--verify",action="store_true",help="Compare all results with the archived acceptance record")
    a=p.parse_args();r=audit()
    if a.verify:
        same(r,read(REPORTS/"reproduction/acceptance.json"),"archived acceptance record")
    if a.output:
        with a.output.open("x") as f:json.dump(r,f,indent=2);f.write("\n")
    print(json.dumps(r,indent=2))
