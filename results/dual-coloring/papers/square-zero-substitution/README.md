# Dual Coloring by square-zero substitution

The problem asks whether $\chi(G)\le n-k$ on a simple graph. The [constructive theorem](../../DualColoring/DirectTheorem.lean) returns a proper coloring on success. It proves a one-sided miss probability below $1/128$, a random budget depending only on $k$, and an additive graph and table work bound.

The [first edition](v1/README.md) gives the original [exact-natural theorem](../../DualColoring/MachineTheorem.lean). The [second edition](v2/README.md) proves a [bounded-word theorem](../../DualColoring/BoundedStandard.lean) for decision on a word-addressed heap. The [third edition](v3/README.md) gives the constructive algorithm with direct substitutions, power-sum weights and deterministic reconstruction. See [verification scope](../../VERIFICATION.md) for the computational models.

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · DualColoring](v1/README.md) | 28 December 2026 | [PDF](v1/DualColoring.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25720309) · [Hexagon 2612.10410v1](https://hexagonmath.org/2612.10410v1) · [aiXiv 2612.11781v1](https://aixiv.online/abs/2612.11781v1) |
| [v2 · DualColoring](v2/README.md) | 29 December 2026 | [PDF](v2/DualColoring.pdf) · [LaTeX](v2/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25734560) · [Hexagon 2612.10410v2](https://hexagonmath.org/2612.10410v2) · [aiXiv 2612.11781v2](https://aixiv.online/abs/2612.11781v2) |
| [v3 · DualColoring](v3/README.md) | 30 December 2026 | [PDF](v3/DualColoring.pdf) · [LaTeX](v3/main.tex) | Proved | — |
<!-- editions:end -->
