# Layout verification

Run the commands from the repository root.

## Verification methods

The core model uses mathematical integers, positive extents and element addresses in named allocations. It checks the shape, mask and address of a view. Extensions below introduce byte widths, machine overflow, thread ownership and synchronization where those enter the claim. The forward materializer gives an independent reference for small tensors. The investigation log records how the models and counterexamples developed. [Work ledger](../../WORKLOG.md)

The optional Coq backend certifies injectivity for dense and explicitly strided permutation chains. It proves positive extents throughout the declared parameter domain. An inductive theorem recovers a packed index one digit at a time. A second theorem handles signed strides if each nonsingleton axis separates the full span of inner addresses. Failure of a sufficient condition leaves the property undecided.

```sh
.venv/bin/python -m layoutlab.certificate examples/dense-six.json reports/dense-six-coq --replay
.venv/bin/python -m layoutlab.certificate examples/padded-flipped.json reports/padded-flipped-coq --replay
```

Both commands regenerate the theorem statement from the JSON, compare the local proof sources to the archived files, and invoke coqc and coqchk. The generated proposition is human-readable in each Instance.v. The JSON-to-statement translation and its interpretation in element units remain part of the trust boundary. The checker uses the installed Coq executables or the project-local Debian Coq 8.20.1 installation found by scripts/coq.

## Fixed-stride proofs

For constant extents and strides, the checker can combine the total inner address span with a divisibility test. Every difference between inner addresses is a multiple of the gcd of the inner strides. The certificate generator chooses an order of axes. Coq verifies that the only compatible difference on each successive axis is zero. This handles some interleaved strides, including the 2×2×2 example with weights 2, 3 and 4. The exhaustive coverage study in reports/stride-coverage.json identifies cases beyond both rules.

```sh
.venv/bin/python -m layoutlab.certificate examples/interleaved-strides.json reports/interleaved-coq --replay
.venv/bin/python -m research.stride_coverage
```

## Evidence replay

```sh
.venv/bin/python -m layoutlab.replay reports/tail-lane
.venv/bin/python -m layoutlab.replay reports/smt-audit/norm-grid --cvc5
.venv/bin/python -m research.evidence_audit reports/smt-audit
```

Replay regenerates the obligations from the archived specification, checks the stored query structure modulo let bindings and commutative argument order, and checks each archived witness. The optional cvc5 executable runs the archived SMT-LIB inputs. Replay returns 0 for reproduced evidence, 1 for a mismatch or malformed archive, and 3 for inconclusive evidence. An archived UNKNOWN may resolve with a new solver run and still counts as inconclusive historical evidence. Z3 and cvc5 share the same encoding. Agreement between them checks the solver result, while the independent view oracles and native traces test the encoding's interpretation.

## Forward integer-set checker

The optional ISL backend represents each transformation as a relation from the previous coordinates to the new ones. It composes those relations forward and compares the resulting live sets and access maps. The backend shares JSON syntax checks with the SMT implementation. It independently constructs preconditions and decides the integer-set queries. For affine stage relations, the access comparison also handles polynomial strides and offsets. It restricts the address difference to paired live roots and checks whether the resulting polynomial is identically zero. The inequality backend proves some symbolic bounds by expressing each required nonnegative polynomial as a nonnegative rational combination of products of domain inequalities. Search limits or lack of a suitable decomposition can yield an inconclusive answer. Identically shaped dense roots permit a shortcut because their mixed-radix encoding is injective. Use `--masks-only` to project equivalence onto shape and liveness. The output explicitly names that weaker property.

```sh
python -m pip install islpy==2026.2.2
python -m layoutlab.polyhedral examples/causal-tiled.json
python -m layoutlab.polyhedral examples/qkv-correct.json --masks-only
python -m research.polyhedral_audit
```

The packed K projection at output `[B-1, 3, T-1, 31]` reaches element `384*B*T-129` for every positive B and T. Thus the smallest allocation starting at element zero that can hold these K reads has `384*B*T-128` elements. This is the K view's footprint within a shared interleaved allocation. Other views can require more storage. Two Coq artifacts check the bound and its attainment. Their statements use the translated live coordinate relations and independently transcribed source address expressions. JSON interpretation and construction of the live relations remain trusted.

```sh
python -m research.polynomial_audit --count 750
python -m research.polynomial_bounds_audit
python -m layoutlab.polycert examples/qkv-correct.json reports/qkv-polynomial-coq --replay
python -m layoutlab.polycert examples/two-pitches.json reports/two-pitches-coq --replay
python -m layoutlab.polycert examples/qkv-tight.json reports/qkv-tight-coq --replay
python -m research.packed_extremum --certificate reports/qkv-attained-coq --replay
```

## Symbolic stride aliasing

For live views with symbolic stride products, the forward checker partitions distinct roots by their first differing coordinate. It tries signed address-gap proofs and modular separation. Multiple live outputs of one root immediately supply a collision. The polynomial alias audit compared 250 generated specifications with exhaustive parameter and coordinate enumeration. It reproduced 66 genuine collisions, proved 172 of 184 injective layouts and returned unknown on 12.

For a complete rectangular two-axis layout with height H, width W and signed element strides A and B, there is an exact criterion. Let g be their greatest common divisor. When g is positive, a collision exists exactly when both `abs(B/g) < H` and `abs(A/g) < W`. The minimal displacement is `(B/g, -A/g)`. If both strides vanish, a collision exists exactly when the rectangle contains multiple elements. Coq checks this equivalence, including negative and zero strides. A second theorem proves a two-row layout with row stride N²+1 and column stride 4 remains injective for arbitrary width. The possible residues of N²+1 modulo 4 are 1 and 2.

```sh
python -m layoutlab.rectangle examples/residue-pitch.json --parameters '{"N":7,"W":100}'
python -m layoutlab.rectangle examples/residue-pitch.json --certificate reports/residue-pitch-coq --replay
python -m research.rectangle_audit
python -m research.polynomial_alias_audit
python -m research.conic_audit
```

## Guarded layout proofs

`proofs/Guarded.v` defines the forward relation on live coordinates and a backward reader that returns a root coordinate or a mask. It proves their correspondence under composition and for tile, merge, pad, slice (including negative steps), broadcast, mask, permutation and low-bit XOR swizzle. A generated certificate instantiates those results at every stage of a JSON view and checks all stage preconditions over the parameter domain. Element offsets are mathematical integers. A cell's storage identity is constant within a single view. The pair checker also compares allocation identity for each live read.

```sh
.venv/bin/python -m layoutlab.guardcert examples/guarded-chain.json reports/guarded-chain-sampled --view view --replay
.venv/bin/python -m layoutlab.guardpair examples/causal-tiled.json reports/guardpair-causal --replay
.venv/bin/python -m layoutlab.guardpair examples/qkv-correct.json reports/guardpair-qkv --replay
.venv/bin/python -m research.guarded_audit reports/guarded-random --replay
```

Both paired proofs cover every output position and all positive parameter values for the respective layouts. Sample tables generated by a separate forward materializer test the translation from JSON. The generated definitions and the Coq kernel delimit the formal claim. The random audit checks 608 output coordinates in 24 chains. The tests also require rejection of a changed root offset and the incorrect top-left rectangular causal mask. Pair tactics can fail on true equivalences. A failure to construct a proof leaves the equivalence open.

## Periodic masked rectangles

`periodic_extrema` computes exact minimum and maximum addresses and the number of live cells at a selected parameter assignment. Its input is a two-axis affine root with masks and permutations. Give the proposed periods in output-axis order. A failed period check returns two indices with different mask membership. An entirely masked view returns zero live cells and null extrema.

```sh
.venv/bin/python -m layoutlab.periodic_extrema examples/modular-guard-bounds.json --parameters '{"N":7,"W":8}' --periods 3 3
.venv/bin/python -m research.periodic_extrema_audit
```

For this example the output shape is 8×7, 32 cells are live, and the minimum and maximum element addresses are 3 and 57. The running time includes the mask-period check and a pass over the in-box representatives in the proposed residue grid. Proposed grids above the configured analysis limit return unknown. The symbolic signed-stride theorem is in [PeriodicBounds.v](../../proofs/PeriodicBounds.v).

The native comparison builds actual NumPy arrays over a buffer where each word contains its signed offset. It applies two independent masks and up to two transposes, then checks the live count and the cells at the reported extremal coordinates. Select a Python with NumPy using `--numpy-python`.

```sh
.venv/bin/python -m research.periodic_native --numpy-python scripts/triton-python
```

## Aliasing under an explicit periodic mask

For an affine rectangular view, give two positive extents, two signed element strides, positive row and column periods, the list of live residue pairs, and an optional signed offset. The command returns 0 for injective, 1 with a pair of distinct colliding coordinates, and 3 when the configured pair limit is exhausted. The example returns (0,2) and (3,0), both reading element 6. This specialized decision uses integer arithmetic and runs with standard Python.

```sh
python3 -m research.periodic_alias examples/periodic-alias.json
.venv/bin/python -m research.periodic_alias_audit
.venv/bin/python -m research.periodic_alias_isl
.venv/bin/python -m research.release_audit --verify
```

For strides `a,b` with at least one nonzero, let `g = gcd(a,b)`. Every colliding displacement is an integer multiple of `(b/g, −a/g)`. Swapping the endpoints makes the multiplier positive. For each ordered pair of live residues the algorithm solves one linear congruence per axis, then combines them by the generalized Chinese remainder theorem. The least positive solution gives the shortest shift for that pair. For a signed shift `d` on an axis of extent `n`, the allowed start interval is `[max(0,−d), min(n−1,n−1−d)]`. As the positive multiplier grows, this interval only shrinks. Testing its first member with the desired residue therefore suffices. With two zero strides, any two live cells collide. For R in-box live representatives the search examines at most R² ordered pairs, independently of the area. The arithmetic cost still grows with the bit length of the inputs. This argument assumes a single affine address and an explicit periodic mask.
