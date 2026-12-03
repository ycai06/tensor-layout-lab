import argparse
from .evidence import record, save
import json
from pathlib import Path
import sys
from .layout import SpecError
from .verify import verify

def main():
    p = argparse.ArgumentParser(description="Verify predicated tensor layouts over mathematical integer indices.")
    p.add_argument("spec",type=Path)
    p.add_argument("--timeout-ms",type=int,default=3000)
    p.add_argument("--evidence",type=Path,help="Write a new directory of replayable solver queries")
    a = p.parse_args()
    try:
        spec = json.loads(a.spec.read_text())
        result = verify(spec,a.timeout_ms)
        if a.evidence:
            save(a.evidence,spec,result,a.timeout_ms)
        print(json.dumps(record(result,a.timeout_ms),indent=2))
        return {"proved":0,"refuted":1,"invalid":2,"unknown":3}[result.status]
    except (SpecError, OSError, ValueError) as e:
        print(str(e),file=sys.stderr)
        return 2

if __name__ == "__main__":
    raise SystemExit(main())
