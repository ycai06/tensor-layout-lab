# Tensor Layout Lab

A tensor can have the expected shape and stay inside its allocation while reading the wrong data. This verifier checks which element each logical index reads, including whether a mask suppresses the read. It supports symbolic dimensions, signed strides, bounds and alias checks. A refutation includes coordinates you can replay.

The research report follows a packed-attention example where changing one stride makes a key read return a value from the previous token. It also shows why a two-bit XOR swizzle fits six affine formulas on an 11×11 square and needs seven on 12×12. [Read the research report](REPORT.md)

![Packed attention memory map. From element 128, advancing 128 reaches V for token 0 and advancing 384 reaches K for token 1.](docs/figures/packed-attention.png)

## See a silent training error

A one-token input hides the bug. With two tokens, the faulty view reads the previous value vector in place of the next key. The shapes still match. Both the prediction inside attention and the gradient flowing back to the packed tensor change.

| Tokens | Wrong stride, max output error | Wrong stride, max gradient error | Correct stride, both errors |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 0.78905 | 0.00933 | 0 |
| 17 | 2.43587 | 0.00167 | 0 |

Run `python -m research.attention_gradients` in a PyTorch environment, adding `--device cuda` for GPU. The experiment reads the example strides and compares PyTorch causal attention to a direct split of the same seeded FP64 tensor. Autograd differentiates mean squared output with respect to the packed input. These are maximum absolute errors from one fixture, not downstream model accuracy. See `reports/attention-cpu.json` and `reports/attention-cuda.json` for the two runs.

## Quick start

Run these commands from the repository root with Python 3.14.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m layoutlab examples/qkv-correct.json
.venv/bin/python -m layoutlab examples/qkv-missing-three.json
```

The first check prints `proved`. The second prints `refuted` and exits with code 1. On the second token, the expected element is 512 and the faulty view reads 256. To see how the verifier obtained the result, pass `--evidence NEW_DIRECTORY`, then run `.venv/bin/python -m layoutlab.replay NEW_DIRECTORY`. The directory contains the specification, the solver queries and the expected results. Exit codes 2 and 3 mean invalid input and inconclusive, respectively.

If your Python installation lacks the venv bootstrap package, the tested setup is `python3 -m venv --without-pip .venv` followed by `pip --python .venv/bin/python install -r requirements.txt`.

## Find your way around

| I want to… | Start here |
|---|---|
| Follow a worked example | [Illustrated research report](REPORT.md) |
| Run a different specification | [Example index](examples/README.md) |
| Understand a method or find its command | [Technical guides](docs/README.md) |
| Inspect a witness, theorem or GPU measurement | [Evidence index](reports/README.md) |
| Change the verifier or a kernel | [Verifier](layoutlab/) · [CUDA sources](research/cuda/) · [Experiments](research/) |
| Check the implementation | [Tests](tests/) · [Coq proof libraries](proofs/) · [Reproduction guide](docs/guides/reproduction.md) |

## License

Original verifier code, proofs and examples are licensed under [MIT](LICENSE). Libraries and headers the probes build against (CUDA, Triton, CUTLASS, FlashInfer) are not vendored here and keep their own licenses, including in PTX compiled from them.
