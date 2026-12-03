# Evidence index

| Question | Primary evidence |
|---|---|
| Which K element does a token read? | [Expected read queries](smt-audit/qkv/) · [Tight capacity proof](guard-bounds-packed/Instance.v) · [GPU observations](qkv-rtx5080.json) |
| How many formulas does the XOR swizzle need? | [Finite search](piecewise-audit.json) · [11×11 cover and 12×12 lower bound](conditional-coq-square/Instance.v) · [Device measurements](piecewise-device/device.json) |
| When can distant masked cells alias? | [Finite and large witnesses](periodic-alias.json) · [Independent ISL checks](periodic-alias-isl.json) |
| Does compiled code match its layout contract? | [PTX queries and counterexamples](ptx/evidence/manifest.json) · [Store counts](ptx/store-counts.json) |
| Which checks can I reproduce? | [Release audit](reproduction/acceptance.json) · [CPU profile](reproduction/isolated-core.json) · [Proof regeneration](reproduction/isolated-regenerate.json) · [Native replay](reproduction/native.json) |

Evidence directories keep a specification together with its queries, generated proofs or witnesses. Standalone JSON files record experiment results. Historical test and build transcripts are in [logs](logs/). For commands, see the [technical guides](../docs/README.md).
