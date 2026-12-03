# Tensor layout lab

This research project checks what a GPU tensor view reads. A view maps an output index either to a pair of buffer name and element address, or to a suppressed read. The first verifier compares output shapes and these maps over declared integer parameter ranges.

Run from this directory with Python 3.14 and the Z3 version in requirements.txt.

```sh
.venv/bin/python -m unittest discover -s tests -v
.venv/bin/python -m layoutlab examples/qkv-correct.json --evidence /tmp/qkv-proof
.venv/bin/python -m layoutlab examples/qkv-missing-three.json
.venv/bin/python -m research.differential --count 300
```

Exit codes are 0 for a proved property, 1 for a counterexample, 2 for an invalid specification or command error, and 3 for an inconclusive solver result. Each evidence directory contains the source specification, expected answers and solver queries in SMT-LIB format. Run an individual query with `.venv/bin/z3 path/to/query.smt2`. An UNSAT result depends on Z3 and the correctness of the encoder. The forward materializer provides a separate small-domain check.

**Example.** A packed K tensor shares storage with Q and V. For four heads and head width 32, the token stride of K is 384 elements. Using a stride of 128 reads element 256 for token 1 in the first head, while the correct address is 512. The symbolic check covers positive batch and sequence lengths with these fixed head dimensions. The RTX 5080 probe also reads every K value on four concrete shapes, including a sequence of 127 tokens. It compares observable values across the contiguous copy while inspecting storage identity separately. A singleton axis can legally have different concrete strides for the same address map.

The current model uses mathematical integers, positive extents, unique named buffers and element units. It checks allocation bounds and aliasing separately from equivalence. Inter-thread synchronization, physical GPU caches, arithmetic overflow and compiler lowering need separate arguments. All-masked views have no observable address, but their output shapes still matter.

The [research report](REPORT.md) gives the results, measured limits and reproduction commands. The [work ledger](WORKLOG.md) records the investigation in chronological order.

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

## Finite-width lowering

A `lowering` query compares a typed index program to one named buffer's ideal element offsets. The property covers every declared parameter instance and every coordinate in the output box. The optional `where` array restricts parameters through comparisons of integer expressions. A separate satisfiability query checks that the restricted domain contains an instance.

The program contains ordered instructions with unique IDs. Numeric values use `i32`, `u32`, `i64` or `u64`. Boolean instructions support comparisons, conjunction, disjunction, negation and lazy selection. An instruction's optional `when` guard controls whether it executes. Reading an absent value on an executed path is a fault. A program returns a Boolean `live` register and a numeric `element` register. The latter is required only for a live read. Arithmetic evaluated on an inactive lane can still fault if the instruction runs before predication.

Signed arithmetic must be representable at every executed instruction. Unsigned arithmetic wraps modulo the type's width. Division truncates toward zero. Both division and remainder require a nonzero divisor and a representable quotient. The model requires explicit same-type operands or a numeric cast. It conservatively requires representability for any conversion to a signed type. A narrower unsigned cast has modular semantics. The finite-width model is a hand transcription of integer operations. C++ parsing, implicit promotions, pointer provenance, byte-address overflow and memory ordering are outside its contract. [C++ arithmetic expressions](https://eel.is/c++draft/expr.pre), [integer representations](https://eel.is/c++draft/basic.fundamental), [division and remainder](https://eel.is/c++draft/expr.mul).

An optional `geometry` program derives iteration extents from parameters. The checker establishes defined geometry arithmetic, equality of the iteration box, defined per-coordinate execution, and matching predication and element offsets. The warp-per-row example's last axis represents loop iterations. Its first two axes are physical block and thread IDs. The checker verifies the modeled address calculation and loop increment. The CUDA trace observes one selected store per kernel, including the dynamic order of stores inside each thread.

```sh
.venv/bin/python -m research.index_width
.venv/bin/python -m research.kernel_launch
.venv/bin/python -m layoutlab examples/gelu-relaxed.json --evidence /tmp/gelu-overflow
.venv/bin/python -m research.machine_differential --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
.venv/bin/python -m research.kernel_trace --engine ../gpt-engine --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
```

The two native tests default to the local RTX 5080 target, sm_120. Pass `--arch` for another GPU. The trace builds temporary instrumented copies of forward.cu and backward.cu and records the source hashes. At 20 shapes, all 38,793 observed writes and 16,247 unused loop slots matched the oracle and interpreter. Tensor values, other memory sites and execution timing are outside this measurement.

Large counterexample replay falls back to a bounded-memory point evaluator when an intermediate box exceeds the forward table's cell limit. It reconstructs a predecessor at each stage, checks the concrete forward relation, and verifies exact gaps in padded or tiled outputs. A separate 500-chain campaign compared it to every cell of a forward table.

## Evidence replay

```sh
.venv/bin/python -m layoutlab.replay reports/tail-lane
.venv/bin/python -m layoutlab.replay reports/smt-audit/norm-grid --cvc5
.venv/bin/python -m research.evidence_audit reports/smt-audit
```

Replay regenerates the obligations from the archived specification, checks the stored query structure modulo let bindings and commutative argument order, and checks each archived witness. The optional cvc5 executable runs the archived SMT-LIB inputs. Replay returns 0 for reproduced evidence, 1 for a mismatch or malformed archive, and 3 for inconclusive evidence. An archived UNKNOWN may resolve with a new solver run and still counts as inconclusive historical evidence. Z3 and cvc5 share the same encoding. Agreement between them checks the solver result, while the independent view oracles and native traces test the encoding's interpretation.

## Byte footprints

The byte properties accept an access descriptor containing a view, element size in bytes, optional access width in bytes and optional byte origin. At a live logical element, the start is `origin_bytes + element_bytes * element_offset`. Its half-open interval includes `access_bytes` consecutive bytes. The default width equals the element size. Both must be positive on the full parameter domain.

- `byte_bounds` checks every byte against the allocation capacity.
- `byte_unique` checks that distinct live coordinates in one view have disjoint byte intervals.
- `byte_disjoint` checks two accesses, possibly of different ranks and element types, for any shared byte in the same named allocation.
- `byte_aligned` checks each start using the declared buffer-base residue modulo the requested alignment. The default residue is zero, an explicit aligned-base assumption.

```sh
.venv/bin/python -m research.vector_access
.venv/bin/python -m research.footprint_differential
```

The byte verifier uses mathematical address arithmetic. The finite-width backend checks typed element-offset programs separately. The reports include witnesses with allocation-relative byte intervals and their exact intersection.

## Causal masks and vector ownership

A `mask` stage keeps the same output shape and filters reads according to its `predicate`. A predicate can compare stage-local coordinates such as `["idx",1]` and parameter expressions. Arithmetic supports integer addition, subtraction and multiplication, plus floor division and remainder by a positive literal. A `partition` query checks that a same-shaped set of piece layouts supplies exactly one matching read per live target coordinate and zero reads elsewhere. It reports missing owners, duplicate owners, unexpected reads and wrong addresses separately.

The causal-layout study checks bottom-right diagonal alignment on unequal lengths, the convention documented in FlashAttention 2.1. The symbolic proofs apply to the modeled score predicates. The two published rectangular examples also match the forward oracle. [FlashAttention causal-mask semantics](https://github.com/Dao-AILab/flash-attention#21-change-behavior-of-causal-flag).

The unpadded vector study checks a scalar prefix, an aligned interior and a scalar tail. The report preserves a direct SMT timeout on the tail-disjointness query. A separately written Coq theorem covers this byte-separation property for arbitrary positive vector lengths and valid pitches. A second theorem connects scalar body membership to a unique full aligned vector. Read their statements in proofs/VectorRows.v. The GPU copy study checks 240 shapes and offsets against the ownership oracle and reports generated PTX memory widths.

```sh
.venv/bin/python -m research.causal_masks
.venv/bin/python -m research.vector_partition
scripts/coq coqc -Q proofs LayoutLab proofs/VectorRows.v
scripts/coq coqchk -silent -Q proofs LayoutLab LayoutLab.VectorRows
.venv/bin/python -m research.vector_device --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
```

## CuTe swizzles and bit-linear certificates

A packed binary matrix describes an affine map on index bits. Its columns encode the contribution of individual input bits and its offset is combined by XOR. A rank certificate gives an explicit basis, a left inverse for that basis and coordinates of every original column. For singular maps it also supplies a collision or an output outside the image. Coq checks the induced one-to-one parametrization of the image by a rank-sized bit vector. Such maps describe layouts with XOR and disjoint bit-field packing. Carries from general integer addition require separate analysis. [Triton linear layouts paper](https://arxiv.org/abs/2505.23819), [prior modeling of CuTe and Triton using integer set relations](https://arxiv.org/abs/2511.10374).

The CuTe test compiles the upstream device functor from the pinned version. Seven actual device mappings match its reconstruction from tensor view primitives. For a full warp's scalar 32-bit shared read at fixed coordinates, the difference between word rank and bank rank gives the base-two logarithm of distinct words per active bank. Reads of the same word count once. The accompanying clock64 experiment measures a dependent pointer-chasing loop including control overhead. Wider transactions, writes and partial warps require additional modeling. [Pinned CuTe implementation](https://github.com/NVIDIA/cutlass/blob/b18df7d206c53394bcdbd71dca917fed0842e684/include/cute/swizzle.hpp), [NVIDIA shared-memory bank mapping](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#shared-memory-and-memory-banks).

```sh
git clone --depth 1 --filter=blob:none --sparse --branch v4.4.3 https://github.com/NVIDIA/cutlass.git .tools/cutlass
git -C .tools/cutlass sparse-checkout set include
.venv/bin/python -m research.cute_swizzle --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
.venv/bin/python -m research.bank_timing --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
.venv/bin/python -m research.bit_audit
.venv/bin/python -m layoutlab.bitcert examples/cute-xor5.json reports/cute-xor5-coq --replay
.venv/bin/python -m layoutlab.bitcert examples/replicated-bits.json reports/replicated-bit-coq --replay
```

## Distributed tensor ownership and routing

The native Triton study captures each thread's logical values before storage, including physical replicas. It compares a blocked-layout arithmetic calculation, Triton's exported binary bases and actual Gluon register operands. The observed pack order is specific to this compiler version. Its public inline-assembly interface leaves grouping unspecified. [Triton layout tutorial](https://triton-lang.org/main/getting-started/tutorials/gluon/layouts.html).

The routing checker finds the narrowest scope where every destination physical slot can source its value. It tries the same thread, the same warp, the same CTA and unrestricted locations in that order. For a positive result it supplies an affine route. For each excluded scope it supplies a destination and a parity equation obeyed by all potential sources and violated by the requested destination. Coq checks both the routing equality and equality of the actual high physical ID bits. The lower bounds assume values start resident in the supplied source distribution and must arrive in the supplied destination distribution.

On the installed Triton 3.6, a replicated source gave every lane both candidate values. For a destination where each lane needs only one of them, the compiler emitted a butterfly shuffle. A generated per-thread selection produced the same 256 captured slots with local PTX instructions. This experiment validates a data-movement alternative. It does not measure end-to-end kernel speed or provide a compiler pass.

```sh
scripts/triton-python -m research.triton_ownership
scripts/triton-python -m research.triton_conversion
scripts/triton-python -m research.local_route
.venv/bin/python -m research.routing_audit
.venv/bin/python -m layoutlab.routecert examples/route-lane-warp-swap.json reports/route-lane-warp-coq --replay
.venv/bin/python -m layoutlab.routecert examples/route-replica-selection.json reports/route-replica-selection-coq --replay
```

## Warp-shuffle transcripts

The direct model permits one original opaque word to be offered by each lane per round. Any number of lanes can select the same sender, and each receiver can retain one word per round. The relay variant also permits offers of words received in earlier rounds. Both models assume complete participation, free local register operations and enough storage to retain received words. Each plan is replayed against these rules. A receiver demand count or a deficient set of senders supplies a lower bound. Tighter bounds use standard Boolean SMT clauses. The CUDA harness uses live warp shuffles with independent payloads across batches. It tests schedules without claiming a speedup.

```sh
.venv/bin/python -m layoutlab.shufflecert reports/warp/receiver-contention --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.shufflecert reports/warp/relayed-contention --cvc5 scripts/cvc5
.venv/bin/python -m research.shuffle_audit
.venv/bin/python -m research.relay_audit
.venv/bin/python -m research.shuffle_layouts
.venv/bin/python -m research.shuffle_device --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
```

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

## Paged KV append ownership

A `paged_append` query models a post-allocation snapshot. Each request declares logical length, append length, a page table and an optional offset into its first page. A token in the suffix writes every K/V head and channel. Other live tokens retain their contents. Read sharing is allowed. The result requires valid live page entries, exclusive append destinations and preservation of all retained slots. Unused entries are ignored. The optional first-page offset models a cropped view.

The pool supports contiguous NHD and HND pages in separate K/V buffers or combined storage. The direct SMT encoding selects a logical token and uses quotient and remainder. Setting `"encoding": "interval"` clips each retained or appended window to the statically listed pages and eliminates division. A concrete interval sweep handles enormous logical lengths when few pages are present. The Coq proofs in `proofs/Paged.v` establish scalar address injectivity, whole-token overlap and the equivalence between intersecting clipped intervals and two tokens occupying the same lane.

The device experiment invokes the actual FlashInfer v0.7.6 append kernel from commit `ebf047a43bf84a2d0a635d25c697b51f4addded9`. It tested shuffled append order, both storage formats, both axis orders, and contiguous and padded source strides. Every written value, unused cache cell and allocation guard matched the CPU reference across 48 launches. This measurement covers valid FP32 test inputs on the RTX 5080. The symbolic model uses mathematical integer addresses. Library integer-width limits and arbitrary strided cache storage require separate checks. The tested upstream interface uses a CSR page list and metadata that already includes the append. [FlashInfer cache layouts](https://docs.flashinfer.ai/tutorials/kv_layout.html) and [append contract](https://docs.flashinfer.ai/generated/flashinfer.page.append_paged_kv_cache.html).

```sh
python -m layoutlab examples/paged-symbolic-shared.json
python -m layoutlab examples/paged-retained-read.json
python -m layoutlab.replay reports/paged-evidence/symbolic-shared --cvc5
python -m research.paged_audit
scripts/coq coqc -Q proofs LayoutLab proofs/Dense.v
scripts/coq coqc -Q proofs LayoutLab proofs/Paged.v
scripts/coq coqchk -silent -Q proofs LayoutLab LayoutLab.Paged
git clone --depth 1 --branch v0.7.6 https://github.com/flashinfer-ai/flashinfer.git .tools/flashinfer
scripts/triton-python -m research.paged_device --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
```

## Verified copy-on-write transitions

The repair planner takes a concrete paged snapshot and an explicit list of fresh frames leased for this batch. A logical page reference can keep its original frame or move to a leased frame. A copy transfers an entire K/V token vector at the same page lane. All copies finish before appends begin. Within this contract the planner minimizes, in order, the number of fresh frames used, retained token slots copied and logical page references remapped.

The transition verifier checks destination ownership, the origin of every retained lane, disjoint copy destinations, frame leases and copy ranges. It accepts a read-only prefix shared by several requests when the old values remain available to all of them. Distinct references can use the same fresh frame if their requirements agree at every overlapping lane. In one example, moving two short readers uses one shared one-slot copy. Moving their competing writer would copy three slots. Another example fits two writes from different old pages into one fresh page because the writes use different lanes.

The optimality artifact contains the proposed operations and an SMT query for any strictly cheaper assignment. Replay checks the operations and their costs and regenerates the lower-bound query without the fresh-frame symmetry restriction used during search. A separate CPU simulation uses a distinguishable initial value at every scalar address and a distinct value for every append. Coq formalizes consistency of demanded values and the per-slot copy lower bound. The graph encoding and the connection from physical intervals to demands also rely on their implementation.

```sh
python -m layoutlab.paged_repair_cert reports/paged-repairs/share-one-copy --cvc5 scripts/cvc5
python -m research.paged_repair_audit
scripts/coq coqc -Q proofs LayoutLab proofs/CopyEpoch.v
scripts/coq coqchk -silent -Q proofs LayoutLab LayoutLab.CopyEpoch
scripts/triton-python -m research.paged_repair_device --nvcc ../llama-batch-study/tools/cuda/bin/nvcc
```

### Guarded layout proofs

`proofs/Guarded.v` defines the forward relation on live coordinates and a backward reader that returns a root coordinate or a mask. It proves their correspondence under composition and for tile, merge, pad, slice (including negative steps), broadcast, mask, permutation and low-bit XOR swizzle. A generated certificate instantiates those results at every stage of a JSON view and checks all stage preconditions over the parameter domain. Element offsets are mathematical integers. A cell's storage identity is constant within a single view. The pair checker also compares allocation identity for each live read.

```sh
.venv/bin/python -m layoutlab.guardcert examples/guarded-chain.json reports/guarded-chain-sampled --view view --replay
.venv/bin/python -m layoutlab.guardpair examples/causal-tiled.json reports/guardpair-causal --replay
.venv/bin/python -m layoutlab.guardpair examples/qkv-correct.json reports/guardpair-qkv --replay
.venv/bin/python -m research.guarded_audit reports/guarded-random --replay
```

Both paired proofs cover every output position and all positive parameter values for the respective layouts. Sample tables generated by a separate forward materializer test the translation from JSON. The generated definitions and the Coq kernel delimit the formal claim. The random audit checks 608 output coordinates in 24 chains. The tests also require rejection of a changed root offset and the incorrect top-left rectangular causal mask. Pair tactics can fail on true equivalences. A failure to construct a proof leaves the equivalence open.

### Checking actual compiled PTX

Four CUDA kernels exercise rectangular causal transpose, three-bit XOR gathers from pitched rows, scalar halo fills and 16-byte vector copies. The exact PTX is archived in `reports/ptx/layout.ptx`. The symbolic executor follows forward branches and tracks fixed-width arithmetic, typed pointers, byte-addressed memory and ordered per-thread transactions. The independent contract uses a 32×4 thread block, positive logical extents up to 4,096, pitch between width and 8,192 words, separate aligned allocations and a ceiling-divided grid. XOR pitch is a multiple of eight and both vector widths are multiples of four. The contract covers arbitrary initial word values. [NVIDIA PTX ISA 9.2](https://docs.nvidia.com/cuda/archive/13.2.0/parallel-thread-execution/index.html).

```sh
.venv/bin/python -m research.ptx_audit reports/ptx/layout.ptx reports/ptx/evidence --replay --cvc5 scripts/cvc5
.venv/bin/python -m research.ptx_ownership reports/ptx/layout.ptx reports/ptx/ownership --replay
.venv/bin/python -m research.ptx_device reports/ptx/layout.ptx --controls reports/ptx/evidence/controls.json
.venv/bin/python -m research.ptx_store_counts reports/ptx/layout.ptx
```

The first command accepts `--nvcc PATH` to check byte-identical recompilation on the recorded CUDA 13.2.86 toolchain. The CUDA driver loads the archived PTX directly in the device check. The separate store count experiment adds atomic counters at the actual compiled store operands. The symbolic PTX model covers the listed instructions and acyclic control flow. It assumes valid base allocations with sufficient alignment and capacity. It does not model SASS scheduling or cache traffic. Separate mathematical arguments checked by Coq establish row-span bounds, uniqueness of vector owners and completeness of the physical grid. Raw bounds and two-thread byte overlap queries timed out at 2.5 s in Z3. Factoring those queries into row, group and lane obligations resolved the four original layout cases. Both archives keep the direct queries and their inconclusive outcomes.

A second PTX decoder emits a flat register-and-branch program for the Coq interpreter in `proofs/PtxTrace.v`. For each of the four entries, its theorem executes that program symbolically and proves equality to the complete expected event list for every admitted coordinate and arbitrary initial memory. A concrete theorem also refutes each deliberately wrong contract. The Coq interpreter models aligned words at byte offsets. Its small instruction set and the correspondence between the two decoders and the NVIDIA ISA are part of the interpretation boundary.

```sh
.venv/bin/python -m layoutlab.ptx_coq reports/ptx/layout.ptx column_halo reports/ptx/coq-column_halo --replay --controls reports/ptx/evidence/controls.json
```

### Shared-memory provenance and minimum barriers

A finite CTA program in `layoutlab/shared.py` describes ordinary reads/writes, asynchronous copy issues, commit groups, waits and named participant rendezvous. A graph orders both thread instructions and separate copy completions. It checks every conflicting word pair, then verifies the value observed by each read. For a race, it returns two complete legal graph schedules in which the conflicting events occur in opposite orders. The model assumes immutable global input, aligned full-word accesses and the stated rendezvous semantics. A CTA barrier by itself does not wait for an outstanding asynchronous copy group. [PTX asynchronous copy and wait-group semantics](https://docs.nvidia.com/cuda/archive/13.2.0/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-wait-group).

```sh
.venv/bin/python -m layoutlab.shared examples/shared-before-wait.json --replay reports/shared/early-read.json
.venv/bin/python -m research.shared_audit
.venv/bin/python -m research.ring_audit reports/shared/ring --replay --cvc5 scripts/cvc5
.venv/bin/python -m research.shared_device reports/shared/pipeline.ptx
.venv/bin/python -m research.ring_device reports/shared/optimized.ptx
```

The ring optimizer assumes tiles are issued and consumed in order, use fixed loader/consumer assignments and share S reusable slots. A group becomes eligible to read after its issuing thread waits and the CTA publishes it at a rendezvous. A slot becomes reusable after its previous consumers reach a rendezvous. For each phase that consumes tiles, lookahead L means at least the smaller of L and the number of remaining tiles have been issued and need not yet have completed. The metric measures a scheduling opportunity.

For T≤S tiles, one rendezvous suffices. If T>S and L≥S, that lookahead is infeasible. Otherwise let D=S−L and M=min(2D,S). The maximum pre-drain consumption after j barrier steps is bounded by `floor(j/2)*M + (j mod 2)*D`. Take the first j where this reaches T−S, then add two barriers. One phase issues and publishes the remaining groups and the last phase consumes them. Coq checks the construction and lower bound in `proofs/RingOpt.v`. At T=8 and S=4 the optima for L=0,1,2,3 are 3,4,4,6. The corresponding GPU kernels produced the expected transposed output including partial-vector zero fill. Warp-specialized schedules, changing slot ownership and cross-CTA protocols are outside this optimality claim.

### Exact no-copy reshaping

`reshape_view` asks whether a rectangular strided source can use the same storage and starting offset after changing its shape in C or Fortran traversal order. It permits signed and zero strides, scalar rank, empty extents and arbitrary singleton-axis strides. Specify explicit extents in both shapes. On an empty or singleton axis the constructor chooses zero for an unobservable stride. This separate check compares the sequence of addresses in logical traversal order.

For each source axis with extent d, stride s and traversal weight p, add s to the coefficient at p and subtract d×s at p×d. Each coefficient multiplies `floor(flat_index / p)`. The coefficients at positive periods smaller than the element count are unique. A target view exists precisely when every nonzero source coefficient occurs at a nonsingleton target traversal weight, given equal element counts. A required target stride is forced by the source address at the corresponding unit coordinate. A negative witness records those addresses and one flat index where the only candidate fails. The argument assumes the full rectangular logical domain is live. [PyTorch view semantics](https://docs.pytorch.org/docs/2.11/generated/torch.Tensor.view.html), [NumPy reshape traversal and copy semantics](https://numpy.org/doc/stable/reference/generated/numpy.reshape.html).

```sh
.venv/bin/python -m layoutlab examples/reshape-packed-k.json
.venv/bin/python -m layoutlab.reshape examples/reshape-packed-k.json --at '{"B":2,"T":3}'
.venv/bin/python -m research.reshape_audit --evidence reports/reshape-evidence --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.reshapecert reports/reshape-evidence/qkv-flatten/spec.json reports/reshape-coq-impossible --replay
scripts/triton-python -m research.reshape_native --cuda
```

### All affine formulas on live cells

A mask can make the strides of a layout ambiguous. For a diagonal mask, adding one to the row stride and subtracting one from the column stride preserves every read. This checker returns one integral coefficient vector and a basis for **all** additive changes that preserve the address at every live coordinate. The spec can select parameter-dependent features such as sequence length times batch index. Empty masks impose no constraints. The feature list describes a single named allocation, and views use the general DSL's positive extents.

```sh
.venv/bin/python -m layoutlab.affine_fit reports/affine/diagonal/spec.json reports/affine/diagonal --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.affine_cert reports/affine/half-rate reports/affine-coq-half-rate --replay
.venv/bin/python -m research.affine_audit --evidence reports/affine --replay
```

On a live sample, an integer equation fixes one free coefficient or gives a divisibility or consistency obstruction. A solver asks whether the current base or any free direction disagrees with a live address. A final UNSAT therefore establishes agreement for every member. With k coefficient features the refinement uses at most k+1 family queries. A solver timeout leaves the family unresolved. The Coq artifacts additionally check the observed equations against the selected reader and prove necessity and sufficiency. The half-rate example observes floor(x/2) only at even x. Its implied stride is 1/2, which explains the rejection of any integral stride.

### Minimum piecewise affine address formulas

The piecewise checker accepts a residue period for each output axis and an optional list of affine features. Every position with a given residue tuple chooses the same coefficient vector. The certificate includes a total dispatch table, an independently verified upper bound and finite live observations that rule out a cheaper table. For comparison, the separate geometric oracle can let every cell choose any plane.

```sh
.venv/bin/python -m layoutlab.piecewise reports/piecewise/four-rows/spec.json reports/piecewise/four-rows --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.conditional_cert reports/conditional-coq-square/spec.json reports/conditional-coq-square --replay
.venv/bin/python -m layoutlab.guard_bounds examples/qkv-tight.json reports/guard-bounds-packed --replay
.venv/bin/python -m research.symbolic_holdout --isl
.venv/bin/python -m research.guard_slack_audit
```

The 12×12 sharp-threshold artifact contains the modular obstruction and the explicit 11×11 cover. Its replay uses exact integer arithmetic. To regenerate the weight search, use `python -m research.conditional_packing --height 12 --width 12 --modulus 9 --lower 7` in an environment with SciPy 1.18.1. The coefficients found by an LP solver can differ across implementations. Every accepted certificate must satisfy the integer inequalities.

### Replaying external implementations

The native replay recompiles four PTX files and byte-compares them with the archives, then re-executes ten source or framework comparisons. It uses Coq-free GPU code paths. Run it with the pinned upstream checkouts and the Python environment described in the report. The optional arguments `--engine`, `--cutlass` and `--flashinfer` select source directories. Set `LAYOUT_TRITON_PYTHON` to select a framework interpreter outside the engine directory.

```sh
.venv/bin/python -m research.native_replay --nvcc ../llama-batch-study/tools/cuda/bin/nvcc --output /tmp/layout-native.json
python3 -m research.package /tmp/tensor-layout-lab.tar.gz
```

The source archive includes the report, examples, code, proofs, evidence and a per-file SHA-256 manifest. After extraction, run `sha256sum -c MANIFEST.sha256` inside the top-level directory. The archive excludes virtual environments, external checkouts and compiled Coq objects. Rebuilding from identical files produces identical archive bytes.

### Periodic masked rectangles

`periodic_extrema` computes exact minimum and maximum addresses and the number of live cells at a selected parameter assignment. Its input is a two-axis affine root with masks and permutations. Give the proposed periods in output-axis order. A failed period check returns two indices with different mask membership. An entirely masked view returns zero live cells and null extrema.

```sh
.venv/bin/python -m layoutlab.periodic_extrema examples/modular-guard-bounds.json --parameters '{"N":7,"W":8}' --periods 3 3
.venv/bin/python -m research.periodic_extrema_audit
```

For this example the output shape is 8×7, 32 cells are live, and the minimum and maximum element addresses are 3 and 57. The running time includes the mask-period check and a pass over the in-box representatives in the proposed residue grid. Proposed grids above the configured analysis limit return unknown. The symbolic signed-stride theorem is in [PeriodicBounds.v](proofs/PeriodicBounds.v).

The native comparison builds actual NumPy arrays over a buffer where each word contains its signed offset. It applies two independent masks and up to two transposes, then checks the live count and the cells at the reported extremal coordinates. Select a Python with NumPy using `--numpy-python`.

```sh
.venv/bin/python -m research.periodic_native --numpy-python scripts/triton-python
```

### Aliasing under an explicit periodic mask

For an affine rectangular view, give two positive extents, two signed element strides, positive row and column periods, the list of live residue pairs, and an optional signed offset. The command returns 0 for injective, 1 with a pair of distinct colliding coordinates, and 3 when the configured pair limit is exhausted. The example returns (0,2) and (3,0), both reading element 6. This specialized decision uses integer arithmetic and runs with standard Python.

```sh
python3 -m research.periodic_alias examples/periodic-alias.json
.venv/bin/python -m research.periodic_alias_audit
.venv/bin/python -m research.periodic_alias_isl
.venv/bin/python -m research.release_audit --verify
```

For strides `a,b` with at least one nonzero, let `g = gcd(a,b)`. Every colliding displacement is an integer multiple of `(b/g, −a/g)`. Swapping the endpoints makes the multiplier positive. For each ordered pair of live residues the algorithm solves one linear congruence per axis, then combines them by the generalized Chinese remainder theorem. The least positive solution gives the shortest shift for that pair. For a signed shift `d` on an axis of extent `n`, the allowed start interval is `[max(0,−d), min(n−1,n−1−d)]`. As the positive multiplier grows, this interval only shrinks. Testing its first member with the desired residue therefore suffices. With two zero strides, any two live cells collide. For R in-box live representatives the search examines at most R² ordered pairs, independently of the area. The arithmetic cost still grows with the bit length of the inputs. This argument assumes a single affine address and an explicit periodic mask.
