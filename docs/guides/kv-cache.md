# Paged KV caches

Run the commands from the repository root.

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
