# Report figures

### Packed attention

![Two token blocks showing a faulty stride of 128 reaching V at element 256 and the correct stride of 384 reaching K at 512.](packed-attention.png)

Arrows start at the first K block. Block sizes and token strides come from the [correct layout](../../examples/qkv-correct.json) and [mutated layout](../../examples/qkv-missing-three.json).

### XOR swizzle

![An 11 by 11 grid labeled with the six formulas that cover its swizzled addresses.](swizzle-cover.png)

Every cell carries the first matching formula in the certificate's list. A cell may admit more than one match. The right-hand key gives the address as a function of row and column at pitch 11. [Certificate input](../../reports/conditional-coq-square/spec.json) · [Checked construction](../../reports/conditional-coq-square/Instance.v)

### Periodic aliasing

![Live integer addresses on a six-row and a seven-row grid, with the duplicate zero highlighted in the larger grid.](periodic-alias.png)

The illustration uses periods 2 and 3 so that every live address is visible. The archived example uses the same construction with periods near 10³⁰. [Boundary cases](../../reports/periodic-alias.json)

### Solver timeouts

![Of 15 queries per kernel, Z3 left one inconclusive for each kernel. cvc5 left five for causal transpose, three for XOR gather, five for column halo and five for vector copy.](solver-outcomes.png)

Each kernel contributes its original and deliberately modified contracts. Both solvers had 2.5 seconds per query. [Per-query results](../../reports/ptx/evidence/manifest.json)

## Regenerate the figures

The checked-in PNGs render directly on GitHub. To regenerate them, install Matplotlib in a separate environment. These commands run from the repository root.

```sh
python3 -m venv .venv-figures
.venv-figures/bin/python -m pip install matplotlib==3.11.2
.venv-figures/bin/python docs/figures/render.py
```

Use `--output DIRECTORY` to render a separate copy for comparison.
