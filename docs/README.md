# Technical guides

| Guide | Topics |
|---|---|
| [Layout verification](guides/layouts.md) | Shape and mask equivalence, aliasing, signed strides, symbolic bounds and witness replay |
| [GPU execution](guides/gpu-execution.md) | Machine arithmetic, byte accesses, warp shuffles, PTX and shared-memory synchronization |
| [Paged KV caches](guides/kv-cache.md) | Append ownership, retained tokens and copy-on-write repair |
| [Reshape and address synthesis](guides/synthesis.md) | No-copy reshapes, integer stride families and minimum affine covers |
| [Reproducing native experiments](guides/reproduction.md) | Compiler checks, GPU replay and building the source archive |
| [Report figures](figures/README.md) | Figure inputs and commands to regenerate the illustrations |

For an introduction, start with the two-token example in the [research report](../REPORT.md). The [work ledger](../WORKLOG.md) records how the investigation developed.
