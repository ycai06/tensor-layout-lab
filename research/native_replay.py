"""Recompile the stored PTX and repeat upstream device and framework comparisons."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from time import monotonic

from research.reproduce import REPORTS, ROOT, read, same
from research.ring_device import cuda_source


def check(cmd, env=None):
    job = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
    if job.returncode:
        raise RuntimeError(f"{cmd} exited {job.returncode}\n{job.stdout[-1500:]}\n{job.stderr[-4000:]}")
    return job.stdout


def campaign(nvcc, engine, cutlass, flashinfer):
    tool = str(nvcc)
    native = str(ROOT / "scripts/triton-python")
    env = dict(os.environ, LAYOUT_ENGINE=str(engine))
    yield "compiler", check([tool, "--version"]).strip().splitlines()[-2:]
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        generated = d / "ring.cu"
        generated.write_text(cuda_source())
        for name, src, archive in [
                ("layout", ROOT/"research/cuda/layout_ptx.cu", REPORTS/"ptx/layout.ptx"),
                ("pipeline", ROOT/"research/cuda/shared_pipeline.cu", REPORTS/"shared/pipeline.ptx"),
                ("optimized", generated, REPORTS/"shared/optimized.ptx"),
                ("piecewise", ROOT/"research/cuda/piecewise_xor.cu", REPORTS/"piecewise-device/kernels.ptx")]:
            out = d / (name+".ptx")
            check([tool, "-ptx", "-O3", "-arch=compute_120", "-I", str(ROOT/"research/cuda"), str(src), "-o", str(out)])
            if archive.read_bytes() != out.read_bytes():
                raise ValueError(f"{name} differs from archived PTX")
            yield "compiled_"+name, sha256(out.read_bytes()).hexdigest()
        tests = [
            ("qkv-rtx5080", native, "torch_probe", ["--device","cuda"]),
            ("reshape-native", native, "reshape_native", ["--cuda"]),
            ("triton-ownership-rtx5080", native, "triton_ownership", []),
            ("triton-conversion-rtx5080", native, "triton_conversion", []),
            ("cute-swizzle-rtx5080", sys.executable, "cute_swizzle", ["--nvcc", tool, "--cutlass", str(cutlass)]),
            ("vector-copy-rtx5080", sys.executable, "vector_device", ["--nvcc", tool]),
            ("kernel-trace-rtx5080", sys.executable, "kernel_trace", ["--nvcc", tool, "--engine", str(engine)]),
            ("warp-shuffles-rtx5080", sys.executable, "shuffle_device", ["--nvcc", tool]),
            ("flashinfer-append-rtx5080", native, "paged_device", ["--nvcc", tool, "--source", str(flashinfer)]),
            ("paged-repair-rtx5080", native, "paged_repair_device", ["--nvcc", tool, "--source", str(flashinfer)]),
        ]
        for archive, py, mod, args in tests:
            out = d / (archive + ".json")
            argv = [py, "-m", "research."+mod, *args]
            if mod.startswith("paged_"):
                data = json.loads(check(argv,env))
            else:
                check([*argv, "--output", str(out)],env)
                data = read(out)
            expected = read(REPORTS / (archive+".json"))
            if data != expected:
                differences = [k for k in sorted(set(data)|set(expected)) if data.get(k)!=expected.get(k)]
                raise ValueError(f"{archive}: changed fields {differences}")
            yield archive, {"matched_reference":True, "sha256":sha256((REPORTS/(archive+".json")).read_bytes()).hexdigest()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nvcc",type=Path,required=True)
    p.add_argument("--engine",type=Path,default=Path("../gpt-engine"))
    p.add_argument("--cutlass",type=Path,default=Path(".tools/cutlass"))
    p.add_argument("--flashinfer",type=Path,default=Path(".tools/flashinfer"))
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    if a.output.exists():p.error("Choose a new output path")
    started=monotonic()
    result={"steps":{}}
    try:
        for key,record in campaign(*(v.resolve() for v in (a.nvcc,a.engine,a.cutlass,a.flashinfer))):
            result["steps"][key]=record
            print("Checked "+key,flush=True)
        result["status"]="passed"
    except Exception as err:
        result.update(status="failed",error=str(err))
        print(str(err), file=sys.stderr)
    result["seconds"]=monotonic()-started
    a.output.write_text(json.dumps(result,indent=2)+"\n")
    sys.exit(result["status"]!="passed")
