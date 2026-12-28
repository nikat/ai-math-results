# First-order logic

[All topics](../../README.md) · [Lean version](lean-toolchain) · [Verification guide](VERIFICATION.md)

With the structural identities of existential graphs fixed, the minimum total size of a finite basis for first-order logic with equality is **11** in Hart's first-order search class. One reversible law attains the bound.

The [main theorem](lean/SingleLaw.lean) formalizes the result via a reduction to Hart's five laws. The [lower bound](lean/HartBasis/Projection.lean) uses three propositional tests. Different laws may witness different failures.

## Reproducing the proof

Run `make check` and then `make replay` in this directory with Lean 4.37.1 and Python 3.10 or later. The [audit](lean/Audit.lean) gives the axiom dependencies. A [separate Python program](scripts/check_single.py) reconstructs the finite tables.
