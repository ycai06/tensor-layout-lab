"""Replay the packed key counterexample through PyTorch autograd."""
import argparse
import json
from pathlib import Path

import torch
from torch.nn import functional as F

ROOT = Path(__file__).resolve().parents[1]


def evaluate(data, view):
    packed = data.detach().clone().requires_grad_()
    b, t, _, h, d = packed.shape
    q, k, v = [x.transpose(1, 2) for x in packed.unbind(2)]
    if view:
        spec = json.loads((ROOT / "examples" / view).read_text())["right"]
        batch_stride, *strides = spec["strides"]
        if batch_stride != ["*", "T", 384]:
            raise ValueError("Expected a packed batch stride")
        k = packed.as_strided((b, h, t, d), (t * 384, *strides), spec["offset"])
    y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
    loss = y.square().mean()
    grad, = torch.autograd.grad(loss, packed)
    return y.detach(), grad


def run(device):
    rng = torch.Generator().manual_seed(47)
    rows = []
    for length in [1, 2, 17]:
        data = torch.randn((2, length, 3, 4, 32), generator=rng, dtype=torch.float64).to(device)
        ref = evaluate(data, None)
        for file in ["qkv-correct.json", "qkv-missing-three.json"]:
            actual = evaluate(data, file)
            errors = [(a-b).abs().max().item() for a,b in zip(actual, ref)]
            if length == 1 or file == "qkv-correct.json":
                for a,b in zip(actual,ref):
                    torch.testing.assert_close(a,b,rtol=1e-10,atol=1e-12)
            elif not all(e > 1e-9 for e in errors):
                raise AssertionError("Expected both output and gradient to differ")
            rows.append(dict(tokens=length, view=file, max_output_error=errors[0],
                             max_gradient_error=errors[1]))
    return dict(device=device, torch=str(torch.__version__), seed=47, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", choices=["cpu", "cuda"], default="cpu")
    print(json.dumps(run(parser.parse_args().device), indent=2, allow_nan=False))
