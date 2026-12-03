# Example specifications

Start with the two packed-K checks in the [quick start](../README.md#quick-start). For specialist formats, use the matching command in the [technical guides](../docs/README.md).

## Packed attention

[qkv-correct](qkv-correct.json) · [qkv-missing-three](qkv-missing-three.json) · [qkv-tight](qkv-tight.json) · [qkv-unique](qkv-unique.json) · [qkv-within-packed](qkv-within-packed.json) · [packed-qk](packed-qk.json) · [reshape-packed-k](reshape-packed-k.json)

## Shapes, masks and signed strides

[tail-lane](tail-lane.json) · [dense-six](dense-six.json) · [padded-flipped](padded-flipped.json) · [interleaved-strides](interleaved-strides.json) · [guarded-chain](guarded-chain.json) · [modular-guard-bounds](modular-guard-bounds.json) · [periodic-alias](periodic-alias.json) · [residue-pitch](residue-pitch.json) · [two-pitches](two-pitches.json)

## Machine arithmetic and byte accesses

[first-lane-bounds](first-lane-bounds.json) · [masked-eager](masked-eager.json) · [masked-guarded](masked-guarded.json) · [pitched-aligned](pitched-aligned.json) · [unrestricted-int32](unrestricted-int32.json) · [unrestricted-int64](unrestricted-int64.json) · [gelu-contract](gelu-contract.json) · [gelu-floor](gelu-floor.json) · [gelu-relaxed](gelu-relaxed.json) · [gelu-tail](gelu-tail.json) · [gelu-wide-grid](gelu-wide-grid.json) · [norm-host-contract](norm-host-contract.json) · [norm-warp-grid](norm-warp-grid.json)

## GPU ownership and synchronization

[causal-tiled](causal-tiled.json) · [causal-top-left](causal-top-left.json) · [cute-xor5](cute-xor5.json) · [replicated-bits](replicated-bits.json) · [route-lane-warp-swap](route-lane-warp-swap.json) · [route-replica-selection](route-replica-selection.json) · [shared-before-wait](shared-before-wait.json)

## Paged KV caches

[paged-symbolic-shared](paged-symbolic-shared.json) · [paged-retained-read](paged-retained-read.json) · [paged-repair](paged-repair.json)
