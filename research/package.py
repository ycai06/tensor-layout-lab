"""Build a byte-reproducible source and evidence archive with per-file SHA-256 hashes."""
import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
TOP = "tensor-layout-lab"


def files():
    selected = [ROOT / name for name in ("LICENSE", "README.md", "REPORT.md", "WORKLOG.md", "requirements.txt")]
    suffixes = {"docs": {".md", ".png", ".py"}, "examples": {".json", ".md"}, "layoutlab": {".py"}, "proofs": {".v"},
                "research": {".py", ".cu", ".cuh", ".json"}, "tests": {".py"},
                "reports": {".md", ".json", ".log", ".ptx", ".smt2", ".v"}}
    for name, kinds in suffixes.items():
        selected.extend(p for p in (ROOT/name).rglob("*") if p.is_file() and p.suffix in kinds)
    selected.extend((ROOT/"scripts").glob("*"))
    for path in sorted(selected):
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular file: {path}")
        yield path.relative_to(ROOT).as_posix(), path


def build(output):
    def add(tar, name, payload, mode):
        info = tarfile.TarInfo(TOP + "/" + name)
        info.size = len(payload)
        info.mode = mode
        tar.addfile(info, BytesIO(payload))
    with output.open("xb") as raw:
        try:
            with GzipFile(fileobj=raw, mode="wb", filename="", mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tar:
                    hashes = []
                    for name, path in files():
                        data = path.read_bytes()
                        add(tar, name, data, 0o755 if name.startswith("scripts/") else 0o644)
                        hashes.append(sha256(data).hexdigest() + "  " + name)
                    add(tar, "MANIFEST.sha256", ("\n".join(hashes)+"\n").encode(), 0o644)
        except BaseException:
            output.unlink(missing_ok=True)
            raise
    return {"sha256": sha256(output.read_bytes()).hexdigest(), "files": len(hashes), "bytes":output.stat().st_size}


if __name__ == "__main__":
    import json
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    print(json.dumps(build(args.output)))
