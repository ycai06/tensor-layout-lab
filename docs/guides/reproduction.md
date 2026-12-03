# Reproducing native experiments

Run the commands from the repository root.

## Replaying external implementations

The native replay recompiles four PTX files and byte-compares them with the archives, then re-executes ten source or framework comparisons. It uses Coq-free GPU code paths. Run it with the pinned upstream checkouts and the Python environment described in the report. The optional arguments `--engine`, `--cutlass` and `--flashinfer` select source directories. Set `LAYOUT_TRITON_PYTHON` to select a framework interpreter outside the engine directory.

```sh
.venv/bin/python -m research.native_replay --nvcc ../llama-batch-study/tools/cuda/bin/nvcc --output /tmp/layout-native.json
python3 -m research.package /tmp/tensor-layout-lab.tar.gz
```

The source archive includes the report, examples, code, proofs, evidence and a per-file SHA-256 manifest. After extraction, run `sha256sum -c MANIFEST.sha256` inside the top-level directory. The archive excludes virtual environments, external checkouts and compiled Coq objects. Rebuilding from identical files produces identical archive bytes.
