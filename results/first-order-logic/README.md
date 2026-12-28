# First-order logic

[All topics](../../README.md) · [Papers](papers/README.md) · [Lean version](lean-toolchain) · [Verification guide](VERIFICATION.md)

With the structural identities of existential graphs fixed, the minimum total size of a finite basis for first-order logic with equality is **11** in Hart's first-order search class. One reversible law attains the bound.

The [main theorem](lean/SingleLaw.lean) formalizes the result via a reduction to Hart's five laws. The [lower bound](lean/HartBasis/Projection.lean) uses three propositional tests. Different laws may witness different failures.

[SingleLaw v1](papers/single-law/v1/README.md) · [PDF](papers/single-law/v1/main.pdf) · [TeX](papers/single-law/v1/main.tex) · [Statement comparison](papers/single-law/README.md#verification)

## Reproducing the proof

Run `make check` and then `make replay` in this directory with Lean 4.37.1 and Python 3.10 or later. The [audit](lean/Audit.lean) gives the axiom dependencies. A [separate Python program](scripts/check_single.py) reconstructs the finite tables. Run `make paper` with Tectonic to rebuild the manuscript.
