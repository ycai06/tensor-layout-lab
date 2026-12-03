"""Replay minimum affine dispatch tables and a direct CUDA XOR gather on actual GPU buffers."""
import argparse
from array import array
from collections import Counter
from contextlib import ExitStack
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path

from layoutlab.piecewise import verify_certificate
from research.piecewise_cases import cases
from research.ptx_device import Driver


def audit(ptx, evidence):
    driver = Driver()
    reference = cases()
    counts = Counter()
    summaries = {}
    with driver.module(ptx) as module:
        gpu = C.create_string_buffer(256)
        driver.call("cuDeviceGetName", gpu, 256, 0)
        for name in ("one-bit", "two-bit", "three-bit", "three-rows", "four-rows", "five-rows"):
            d = evidence / name
            spec = json.loads((d / "spec.json").read_text())
            cert = json.loads((d / "certificate.json").read_text())
            if spec != reference[name]:
                raise ValueError("Changed hardware case")
            verify_certificate(spec, cert)
            dispatch = array("I", cert["assignment"])
            coeff = array("i", (v for f in cert["formulas"] for v in f))
            shape = spec["layout"]["shape"]
            rows, cols = shape
            period = spec["periods"][0]
            heights = [rows] if isinstance(rows, int) else [1, 2, 3, 4, 7, 8, 13, 32, 65, 127]
            summary = Counter(formulas=len(cert["formulas"]))
            for h in heights:
                for block in ((4, 2, 1), (32, 4, 1)):
                    guard = 16
                    n = h * cols
                    src = array("I", ((i * 2654435761 + 0x34567) & 0xffffffff for i in range(n + 2*guard)))
                    before = src[:]
                    baseline = array("I", [0xfeadfeed]) * (n + 2*guard)
                    candidate = baseline[:]
                    expected = baseline[:]
                    for x in range(h):
                        for y in range(cols):
                            physical = (y // period) * period + ((y % period) ^ (x % period))
                            expected[guard + x*cols+y] = src[guard + x*cols+physical]
                    grid = ((cols+block[0]-1)//block[0], (h+block[1]-1)//block[1], 1)
                    with ExitStack() as stack:
                        handles = [stack.enter_context(driver.upload(a)) for a in (src, baseline, candidate, dispatch, coeff)]
                        inp, direct, dst, select, terms = handles
                        for kernel, target, extra in (("direct_xor", direct, []),
                                                      ("affine_dispatch", dst, [select, terms])):
                            args = [C.c_ulonglong(inp + 4*guard), C.c_ulonglong(target + 4*guard),
                                    C.c_int(h), C.c_int(cols), C.c_int(period), *(C.c_ulonglong(i) for i in extra)]
                            driver.dispatch(module, kernel, grid, block, args)
                    if (baseline != expected or candidate != expected or src != before or
                            list(dispatch) != cert["assignment"] or list(coeff) != [v for f in cert["formulas"] for v in f]):
                        raise AssertionError((name, h, block))
                    summary.update(launches=2, compared_output_words=2*n, compared_output_guards=4*guard)
                    counts.update(launches=2, compared_output_words=2*n, compared_output_guards=4*guard)
            summaries[name] = dict(summary)
    return {"device": gpu.value.decode(), "ptx_sha256": sha256(ptx).hexdigest(), "total": dict(counts), "cases": summaries}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx", type=Path)
    p.add_argument("evidence", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    result = audit(args.ptx.read_bytes(), args.evidence)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["total"]))
