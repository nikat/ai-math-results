# Dual Coloring by square-zero substitution

**First edition, 28 December 2026.** Nikita Miropolskiy, ORCID [0009-0002-7493-5514](https://orcid.org/0009-0002-7493-5514).

A single finite program decides whether an n-vertex graph admits a coloring with at most n-k colors. It uses a square-zero algebra, local basis changes and simultaneous substitutions. Lean proves a bound of (n+2)^d times 2^k transitions for a constant d in a unit-cost exact-natural RAM with indexed array handles. No false positive is possible and the false-negative probability is below 1/128 per independent trial.

- [Manuscript](DualColoring.pdf) and [TeX source](main.tex)
- [Formal theorem](../../../DualColoring/MachineTheorem.lean) and [verification scope](../../../VERIFICATION.md)
- [Contribution record](research-summary.md) and [edition metadata](edition.json)

The main declaration is `DualColoring.Uniform.Machine.uniform_ram`. This edition cites [proof revision 7c42b2206ead6ed31e07b8ad710de2ff294d090d](https://github.com/nikat/ai-math-results/tree/7c42b2206ead6ed31e07b8ad710de2ff294d090d/results/dual-coloring).

OpenAI ChatGPT and Codex did most of the research work, including the algebraic construction, proof development, Lean formalization, testing and writing, under the direction of Nikita Miropolskiy.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25720309) | [10.5281/zenodo.25720309](https://doi.org/10.5281/zenodo.25720309) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/2612.10410v1) | [2612.10410v1](https://hexagonmath.org/2612.10410v1) | [PDF](https://hexagonmath.org/pdf/2612.10410v1) |
| [aiXiv](https://aixiv.online/abs/2612.11781v1) | [2612.11781v1](https://aixiv.online/abs/2612.11781v1) | [PDF](https://aixiv.online/pdf/2612.11781v1) |
