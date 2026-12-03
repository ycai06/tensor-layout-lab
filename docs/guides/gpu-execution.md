# GPU execution

Run the commands from the repository root.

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

## Checking actual compiled PTX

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

## Shared-memory provenance and minimum barriers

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
