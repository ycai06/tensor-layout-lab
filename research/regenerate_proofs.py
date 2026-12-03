"""Regenerate every archived Coq statement from its owning input and replay the kernel check."""
import json
from pathlib import Path

from layoutlab.certificate import ROOT, kernel_artifact


def read(path):
    return json.loads(path.read_text())


def regenerate(d):
    """Each producer compares the regenerated statement and supporting records before compilation."""
    r = ROOT / "reports"
    s = read(d / "spec.json")
    name = d.name
    if name.startswith("affine-coq-"):
        from layoutlab.affine_cert import render
        original = r / "affine" / name.removeprefix("affine-coq-")
        if s != read(original / "spec.json"):
            raise ValueError("Affine proof has different source data")
        fit = read(original / "result.json")
        kernel_artifact(s, render(s, fit), d, True, {"fit.json": fit})
    elif name.startswith("reshape-coq-"):
        from layoutlab.reshapecert import render
        source, point = render(s, read(d / "selection.json")["point"])
        kernel_artifact(s, source, d, True, {"selection.json": {"point":point}})
    elif name == "guarded-random":
        from research.guarded_audit import campaign
        campaign(9071, 24, d, True)
    elif name.startswith("guard-bounds-"):
        from layoutlab.guard_bounds import render
        selection = read(d / "selection.json")
        kernel_artifact(s, render(s, selection["maximum"]), d, True, {"selection.json": selection})
    elif name.startswith("guarded-"):
        from layoutlab.guardcert import check_case
        check_case(s, read(d / "selection.json")["view"], d, True)
    elif name.startswith("guardpair-"):
        from layoutlab.guardpair import render_pair
        kernel_artifact(s, render_pair(s), d, True)
    elif name in ("cute-xor5-coq", "replicated-bit-coq"):
        from layoutlab.bitcert import check_artifact
        check_artifact(s, d, True)
    elif name.startswith("route-"):
        from layoutlab.routecert import check_case
        check_case(s, d, True)
    elif name == "residue-pitch-coq":
        from layoutlab.rectangle import certificate
        certificate(s, d, True)
    elif name in ("dense-six-coq", "padded-flipped-coq", "interleaved-coq"):
        from layoutlab.certificate import render
        kernel_artifact(s, render(s), d, True)
    elif name in ("two-pitches-coq", "qkv-polynomial-coq", "qkv-tight-coq", "modular-guard-bounds-coq"):
        from layoutlab.polycert import check_case
        check_case(s, d, True)
    elif name == "qkv-attained-coq":
        from research.packed_extremum import audit, coq_case
        spec, idx, root, _ = audit()
        coq_case(spec, idx, root, d, True)
    elif name.startswith("coq-") and d.parent == r / "ptx":
        from hashlib import sha256
        from layoutlab.ptx_coq import render, negative_example
        entry = name.removeprefix("coq-")
        raw = (r / "ptx/layout.ptx").read_bytes()
        case, = [c for c in read(r / "ptx/evidence/controls.json") if c["entry"] == entry]
        spec = {"entry": entry, "ptx_sha256": sha256(raw).hexdigest(), "negative_variant": case["variant"],
                "negative_inputs": case["witness"]["inputs"]}
        kernel_artifact(spec, render(raw.decode(), entry) + negative_example(entry, case), d, True)
    elif name in ("row-lemma", "row-ownership", "RingOpt", "SharedRing"):
        libraries = {"row-lemma": ("PtxBounds", {"lemma":"contiguous_row_span","tile_coverage":"grid_lane_unique"}),
                     "row-ownership": ("PtxOwnership", {"lemmas":["same_byte_same_owner","each_dense_byte_has_group"]}),
                     "RingOpt": ("RingOpt", {"library":"RingOpt"}), "SharedRing": ("SharedRing", {"library":"SharedRing"})}
        library, spec = libraries[name]
        kernel_artifact(spec, (ROOT / "proofs" / (library + ".v")).read_text(), d, True)
    elif name in ("conditional-coq-square", "packing-coq-fifteen", "moments-coq-thirteen"):
        if name == "conditional-coq-square":
            from layoutlab.conditional_cert import render
        elif name == "packing-coq-fifteen":
            from layoutlab.packing_cert import render
        else:
            from layoutlab.moment_cert import render
        kernel_artifact(s, render(s), d, True)
    else:
        raise ValueError(f"No producer registered for {d}")


def campaign():
    manifest=read(ROOT / "research/proof_inventory.json")
    if [str(p.relative_to(ROOT / "reports")) for p in sorted((ROOT / "reports").rglob("Instance.v"))] != manifest["cases"]:
        raise ValueError("Archived statement inventory changed")
    for case in manifest["cases"]:
        d=ROOT / "reports" / Path(case).parent
        regenerate(d)
        yield str(d.relative_to(ROOT / "reports")), {"regenerated":True,"kernel_checked":True}
