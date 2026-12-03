# Verifying what a GPU tensor view actually reads

In a packed attention buffer, element **256** is a perfectly legal address. It is also the wrong answer when the program asks for the first key element of the second token. The right address is **512**. A shape check and a bounds check both let this error through.

Tensor Layout Lab checks the read itself. Given two descriptions of a tensor, it asks whether they agree at every logical coordinate for every permitted shape. This report follows one wrong stride from a two-token counterexample to a proof for arbitrary batch and sequence lengths. A second case uses the same address model to answer a different question. How many ordinary affine formulas does it take to express an XOR layout?

## A wrong stride that passes a one-token test

The example stores queries, keys and values (Q, K and V) consecutively for each token. Each block has four heads of 32 elements, so a block occupies 128 elements and a token occupies 384. Here are the zero-based element addresses in a batch with two tokens.

![Packed attention memory map. From element 128, advancing 128 reaches V for token 0 and advancing 384 reaches K for token 1.](docs/figures/packed-attention.png)

One description obtains K by slicing the packed tensor and permuting the axes into batch, head, token and lane order. The other computes an address directly. For batch `b`, head `h`, token `t`, lane `d` and sequence length `T`, the correct formula is

```text
128 + 384·(b·T + t) + 32·h + d
```

The deliberately faulty version changes the token stride from 384 to 128. At token 0 the two descriptions agree for every head and lane. At token 1, head 0, lane 0 in batch 0, the faulty calculation gives `128 + 128 = 256`. That is the start of **V for token 0**. The correct calculation gives `128 + 384 = 512`, the start of **K for token 1**. With only one token there is no coordinate where the faulty stride contributes, which explains why that test passes. [Correct specification](examples/qkv-correct.json) · [Single-stride mutation](examples/qkv-missing-three.json)

The same formula gives a tight allocation bound. In a batch of size `B`, the last key element is at batch `B−1`, token `T−1`, head 3, lane 31. Substituting those indices gives **384BT−129**, so a buffer measured from the packed allocation origin needs **384BT−128 elements** to accommodate every K read. The final 128-element V block lies beyond that bound. Coq checks both that every live read fits and that this last coordinate attains the bound for all positive `B,T`. Separately, the RTX 5080 run compared all 53,504 K values across four concrete shapes. [Capacity proof](reports/guard-bounds-packed/Instance.v) · [GPU observations by shape](reports/qkv-rtx5080.json)

### Replay the counterexample

With the Python environment installed as described in the README, run these commands from the repository root. The middle command is expected to exit with code 1. The last command independently checks the reported reads and replays the saved solver queries. [Setup](README.md)

```sh
run_dir=$(mktemp -d)
.venv/bin/python -m layoutlab examples/qkv-missing-three.json --evidence "$run_dir/stride"
.venv/bin/python -m layoutlab.replay "$run_dir/stride"
```

## What counts as the same layout?

Two views must have the same output shape. At every output coordinate they must also agree on whether to read. If both read, they must name the same allocation and element address. Masking matters even with a single stored element. In the tiled-tail example, at coordinate `(0, 7)` one view suppresses the read and the other returns element 0. Every attempted address fits in storage, yet the views disagree. [Tiled-tail witness](reports/tail-lane/result.json)

The main checker starts at an output coordinate and traces it backward through operations such as a permutation, a signed slice or a tile. It asks the solver for a shape and coordinate that violate the claimed property. A separate reference implementation works in the opposite direction. It takes each source cell and places it in the output, building the whole table on small shapes. This catches mistakes in the translation that rerunning the same solver query would preserve.

On **800 held-out specifications**, the forward reference enumerated 7,176 permitted parameter assignments and 88,349 logical cells. It agreed with the SMT checker on 222 proved properties, 259 refutations and 319 invalid specifications. An invalid specification violates an operation's preconditions somewhere in its declared domain. A second verifier built with the Integer Set Library (ISL) initially left one true bounds claim open. Splitting an integer inequality into its zero and positive cases resolved it. A separate Coq proof covers the unbounded version of that example. [Initial disagreement](reports/symbolic-holdout-initial.json) · [Results after the split](reports/symbolic-holdout.json) · [Unbounded proof](reports/modular-guard-bounds-coq/Instance.v)

## Why a two-bit XOR swizzle needs a seventh formula

Consider a layout whose address at row `x`, column `y` is `pitch·x + (y XOR (x mod 4))`. The row changes the low two bits of the column. For example, columns 0, 1, 2, 3 in row 1 are read in the order 1, 0, 3, 2. Suppose each cell may choose **any** formula from a shared list, and each formula has the form `a·x + b·y + c` with integer coefficients. How short can the list be?

**Seven always suffice.** XOR changes the column by an amount between −3 and +3. Use the ordinary address `pitch·x + y` plus one of those seven corrections. A smaller square can do better because a formula with a different row slope can cover cells that need different corrections. At pitch 11, these six formulas cover all 121 cells of the 11×11 square.

| Base expression | Constants to add, one per formula |
|---|---|
| `12x + y` | 0, −4, −8 |
| `10x + y` | 8, 4, 0 |

![An 11 by 11 grid. Each cell is labeled with one of the six affine formulas that returns the correct XOR address at that coordinate.](docs/figures/swizzle-cover.png)

**At 12×12, six are impossible.** Some formula must cover the origin, so its constant is zero. Reducing its two slopes modulo nine leaves 81 cases. For each case, the proof assigns weights to selected cells and bounds how much weight one formula can cover. Even after crediting the formula at the origin, five more cannot cover the remaining weight. Coq checks every case. Any larger square contains the 12×12 obstruction, and a change in pitch adds the same linear row term to every formula. This makes 12×12 the first square requiring seven at any integral pitch. [Six-formula construction and lower-bound certificate](reports/conditional-coq-square/Instance.v) · [General construction](proofs/Piecewise.v)

This is a result about representation size. It assumes the selector may choose independently at each cell and charges only for the number of formulas. Restricting the selector changes the answer. On 8×8, arbitrary selection needs five formulas, while fixing a choice for each pair of low-bit residues needs seven. Device tests compared direct XOR with synthesized address tables over 132 launches and 29,728 output words. They measured agreement on those words. [Finite cover search](reports/piecewise-audit.json) · [GPU comparison](reports/piecewise-device/device.json)

## Other results and their scope

| Question | What the experiment established |
|---|---|
| Can a reshape share storage? | For a fully live rectangular tensor with equal source and destination element counts, the checker tests whether the flat address sequence admits destination strides in C or Fortran order. It matched 8,802 finite cases, 5,000 NumPy cases and 1,547 supported PyTorch cases on each of CPU and GPU. [Theorem](proofs/Reshape.v) · [Finite oracle](reports/reshape-audit.json) · [Framework results](reports/reshape-native.json) |
| Can a mask hide a stride change? | On the diagonal, adding one to the row stride and subtracting one from the column stride leaves every live address unchanged. The synthesizer returns a family of compatible integer coefficients. It matched exhaustive observations on 300 finite view families and an independent integer-system check on 1,200 systems. [View families](reports/affine-audit.json) · [Integer systems](reports/integer-fit.json) |
| Which thread owns an element? | The ownership model matched 6,912 CuTe device offsets and 11,008 physical Triton/Gluon slots. In 1,200 direct warp-shuffle instances, the greedy schedule used more rounds than the optimum in 13. [CuTe offsets](reports/cute-swizzle-rtx5080.json) · [Triton slots](reports/triton-ownership-rtx5080.json) · [Shuffle schedules](reports/shuffle-audit-7024.json) |
| When can shared storage be reused? | For an ordered eight-tile, four-slot ring, increasing lookahead from 0 through 3 gave minimum block-wide barrier counts of 3, 4, 4 and 6. A lower bound and matching construction passed Coq. The event-order checker also matched an independent interpreter on 496 small schedules spanning 76,655 states. [Barrier theorem](proofs/RingOpt.v) · [Schedule exploration](reports/shared-audit.json) · [Compiled schedules](reports/shared/optimized-device.json) |
| Can two paged KV-cache appends conflict? | The checker detects two appends writing the same location and an append overwriting a retained token. On 350 repair problems, its minimum-cost copy-on-write placement matched exhaustive search over 28,191 placements. The original and repaired cases were also exercised with FlashInfer. [Ownership results](reports/paged-audit.json) · [Repair search](reports/paged-repair-audit.json) · [Repaired GPU runs](reports/paged-repair-rtx5080.json) |

### A collision about 10⁶⁰ cells away

A periodic mask can make two live coordinates with the same address very far apart. Take strides `(1, −1)`, so the address is `row − column`. Keep only rows divisible by `p = 10³⁰ + 1` and columns divisible by `q = p + 1`. Any collision requires equal displacements on the two axes. The displacement must therefore be divisible by both periods. Consecutive integers are coprime, so the smallest positive displacement is `L = p·q`. On an `(L+1) × (L+1)` grid, both `(0, 0)` and `(L, L)` read address zero. Removing one row makes *every* live address unique. The checker decided each case by examining one pair of residues. ISL confirmed both answers, and exhaustive grouping matched the checker on 11,200 finite layouts. [Boundary witnesses](reports/periodic-alias.json) · [Independent ISL checks](reports/periodic-alias-isl.json)

![A scaled example with periods 2 and 3. The live cells at (0,0) and (6,6) share address zero. Dropping the last row removes the second endpoint.](docs/figures/periodic-alias.png)

A related bounds checker first verifies a proposed mask period, then uses the stride signs to find the extreme live addresses in each occupied residue class. It matched 1,000 physical NumPy arrays, including 202 cases where the proposed period was wrong. Coq proves the signed-stride corner argument. [Corner theorem](proofs/PeriodicBounds.v) · [Native masked arrays](reports/periodic-native.json)

## What carries over to compiled GPU code?

The core view model uses mathematical integers and element addresses. An actual kernel introduces fixed-width arithmetic, byte widths, alignment and launch geometry. Four compiled CUDA examples exercise those differences in a causal transpose, a pitched XOR gather, a halo fill and a vector copy. A symbolic PTX interpreter checked their memory events. A separately implemented decoder translated the same entries into Coq, which checked the complete memory-event sequences under the stated assumptions. The RTX 5080 executed the archived PTX in 280 launches. In 240 further instrumented launches, store counters identified 107,222 destination cells with one writer and 5,226 with none. [Compiled entries and proofs](reports/ptx) · [Driver results](reports/ptx/device.json) · [Store counts](reports/ptx/store-counts.json)

Each solver had 2.5 seconds per query. Of the same 60 trace queries, Z3 finished 56 and cvc5 finished 42. Both solvers returned 13 satisfiable results. Z3 returned 43 unsatisfiable and four inconclusive results, while cvc5 returned 29 and 18. The set included the original contracts and deliberate negative controls.

![Inconclusive queries by kernel. Z3 left one open for each of four kernels. cvc5 left five for transpose, three for XOR, five for halo and five for vector copy.](docs/figures/solver-outcomes.png)

A satisfiable query can be an expected outcome, such as a witness for a deliberately wrong contract. Separate row-span and ownership proofs establish the relevant properties for the four original kernels under their launch, alignment and allocation premises. The archived direct results retain their timeouts. Each Coq proof checks a precise theorem about the decoded program. A reviewer still has to check that the theorem states the intended kernel contract. The PTX semantics covers the instructions and acyclic control flow used here. General CUDA memory ordering, cache behavior and translation from PTX to final machine code remain outside those proofs. [Trace queries](reports/ptx/evidence/manifest.json) · [Ownership queries](reports/ptx/ownership/manifest.json)

In the symbolic layout model, a timeout can likewise leave a true statement open. A short direct query timed out on injectivity for a dense rank-six tensor, whereas a structural proof recovered each coordinate from its address. For 160 unbounded periodic-mask families, the forward positivity method left nine true lower bounds open and the reverse SMT checker proved all 160. These examples identify where the choice of proof method affected the result. [Rank-six proof](reports/dense-six-coq/Instance.v) · [Bounds by method](reports/guard-slack-audit.json)

## Reproducing the results

From the repository root, run the CPU profile with Python 3.14 and the pinned Z3 dependency. Give each run a new output path.

```sh
run_dir=$(mktemp -d)
.venv/bin/python -m research.reproduce core --output "$run_dir/core.json"
.venv/bin/python -m research.release_audit --verify
```

The archived full environment passed all 111 unit tests. In a clean Z3-only environment, 90 passed and 21 optional tests skipped. The release audit accounts for 397 saved SMT-LIB queries. A separate clean extraction regenerated all 46 archived theorem files from their inputs and checked them with Coq. Native replay independently rebuilt four PTX files byte-for-byte and reproduced ten framework or upstream records. [Release audit](reports/reproduction/acceptance.json) · [Clean CPU run](reports/reproduction/isolated-core.json) · [Regenerated proofs](reports/reproduction/isolated-regenerate.json) · [Native replay](reports/reproduction/native.json)

| To repeat | Profile after `.venv/bin/python -m research.reproduce` | Additional requirements |
|---|---|---|
| Compile the 21 proof libraries and archived theorems | `proofs` | Coq 8.20.1 |
| Regenerate theorem statements from their owning inputs | `regenerate` | Coq and islpy 2026.2.2 |
| Replay general, affine and piecewise solver queries | `solvers` | cvc5 1.3.2 |
| Replay PTX, scheduling, repair and symbolic-domain campaigns | `extended` | Coq, islpy and cvc5 |
| Execute the archived PTX | `device` | A compatible NVIDIA GPU and CUDA driver |

The recorded device was an RTX 5080 with CUDA compiler 13.2.86. The upstream comparisons used PyTorch 2.11.0+cu130, Triton 3.6.0 and NumPy 2.5.5. The technical guides give the specialist commands and the ledger records intermediate failures and how they were resolved. [Technical guides](docs/README.md) · [Environment record](reports/reproduction/clean-environment.json) · [Investigation ledger](WORKLOG.md)
