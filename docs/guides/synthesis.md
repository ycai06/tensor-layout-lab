# Reshape and address synthesis

Run the commands from the repository root.

## Exact no-copy reshaping

`reshape_view` asks whether a rectangular strided source can use the same storage and starting offset after changing its shape in C or Fortran traversal order. It permits signed and zero strides, scalar rank, empty extents and arbitrary singleton-axis strides. Specify explicit extents in both shapes. On an empty or singleton axis the constructor chooses zero for an unobservable stride. This separate check compares the sequence of addresses in logical traversal order.

For each source axis with extent d, stride s and traversal weight p, add s to the coefficient at p and subtract d×s at p×d. Each coefficient multiplies `floor(flat_index / p)`. The coefficients at positive periods smaller than the element count are unique. A target view exists precisely when every nonzero source coefficient occurs at a nonsingleton target traversal weight, given equal element counts. A required target stride is forced by the source address at the corresponding unit coordinate. A negative witness records those addresses and one flat index where the only candidate fails. The argument assumes the full rectangular logical domain is live. [PyTorch view semantics](https://docs.pytorch.org/docs/2.11/generated/torch.Tensor.view.html), [NumPy reshape traversal and copy semantics](https://numpy.org/doc/stable/reference/generated/numpy.reshape.html).

```sh
.venv/bin/python -m layoutlab examples/reshape-packed-k.json
.venv/bin/python -m layoutlab.reshape examples/reshape-packed-k.json --at '{"B":2,"T":3}'
.venv/bin/python -m research.reshape_audit --evidence reports/reshape-evidence --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.reshapecert reports/reshape-evidence/qkv-flatten/spec.json reports/reshape-coq-impossible --replay
scripts/triton-python -m research.reshape_native --cuda
```

## All affine formulas on live cells

A mask can make the strides of a layout ambiguous. For a diagonal mask, adding one to the row stride and subtracting one from the column stride preserves every read. This checker returns one integral coefficient vector and a basis for **all** additive changes that preserve the address at every live coordinate. The spec can select parameter-dependent features such as sequence length times batch index. Empty masks impose no constraints. The feature list describes a single named allocation, and views use the general DSL's positive extents.

```sh
.venv/bin/python -m layoutlab.affine_fit reports/affine/diagonal/spec.json reports/affine/diagonal --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.affine_cert reports/affine/half-rate reports/affine-coq-half-rate --replay
.venv/bin/python -m research.affine_audit --evidence reports/affine --replay
```

On a live sample, an integer equation fixes one free coefficient or gives a divisibility or consistency obstruction. A solver asks whether the current base or any free direction disagrees with a live address. A final UNSAT therefore establishes agreement for every member. With k coefficient features the refinement uses at most k+1 family queries. A solver timeout leaves the family unresolved. The Coq artifacts additionally check the observed equations against the selected reader and prove necessity and sufficiency. The half-rate example observes floor(x/2) only at even x. Its implied stride is 1/2, which explains the rejection of any integral stride.

## Minimum piecewise affine address formulas

The piecewise checker accepts a residue period for each output axis and an optional list of affine features. Every position with a given residue tuple chooses the same coefficient vector. The certificate includes a total dispatch table, an independently verified upper bound and finite live observations that rule out a cheaper table. For comparison, the separate geometric oracle can let every cell choose any plane.

```sh
.venv/bin/python -m layoutlab.piecewise reports/piecewise/four-rows/spec.json reports/piecewise/four-rows --replay --cvc5 scripts/cvc5
.venv/bin/python -m layoutlab.conditional_cert reports/conditional-coq-square/spec.json reports/conditional-coq-square --replay
.venv/bin/python -m layoutlab.guard_bounds examples/qkv-tight.json reports/guard-bounds-packed --replay
.venv/bin/python -m research.symbolic_holdout --isl
.venv/bin/python -m research.guard_slack_audit
```

The 12×12 sharp-threshold artifact contains the modular obstruction and the explicit 11×11 cover. Its replay uses exact integer arithmetic. To regenerate the weight search, use `python -m research.conditional_packing --height 12 --width 12 --modulus 9 --lower 7` in an environment with SciPy 1.18.1. The coefficients found by an LP solver can differ across implementations. Every accepted certificate must satisfy the integer inequalities.
