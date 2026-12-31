# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy** · [Binary heaps](../../README.md)

A deterministic comparison program chooses pairs by their comparison histories in blocks of up to 511 keys. Its limiting mean lies between 1.5189763059147676622 and 1.5189763059149868007 comparisons per key. The second edition proves convergence of the optimum over all sizes, sharpens the finite certificates and gives a second term on perfect trees.

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · HeapBounds](v1/README.md) | 29 December 2026 | [PDF](v1/HeapBounds.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25748658) · [Hexagon 2612.11096v1](https://hexagonmath.org/abs/2612.11096v1) · [aiXiv 2612.12259v1](https://aixiv.online/abs/2612.12259v1) |
| [v2 · HeapBounds](v2/README.md) | 31 December 2026 | [PDF](v2/HeapBounds.pdf) · [LaTeX](v2/main.tex) · [Supplement](v2/HeapSupplement.pdf) | Proved | — |
<!-- editions:end -->

See the [two theorems](../../HeapBounds/AdaptiveRate.lean), [formalization report](../../FORMALIZATION.md) and [verification guide](../../VERIFICATION.md).

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy.
