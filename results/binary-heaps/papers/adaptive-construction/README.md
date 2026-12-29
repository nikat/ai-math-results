# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy** · [Binary heaps](../../README.md)

The [first edition](v1/README.md) gives a deterministic algorithm that chooses partners using comparison histories in blocks of up to 511 keys. Theorem 2 improves on [Long’s algorithm](https://hexagonmath.org/2612.00774v1) by about 633.57 comparisons per million keys in the limit. Theorem 1 gives a finite criterion based on [Long’s reduction to perfect trees](https://hexagonmath.org/2612.00775v1).

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · HeapBounds](v1/README.md) | 29 December 2026 | [PDF](v1/HeapBounds.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25748658) · [Hexagon 2612.11096v1](https://hexagonmath.org/abs/2612.11096v1) · [aiXiv 2612.12259v1](https://aixiv.online/abs/2612.12259v1) |
<!-- editions:end -->

The [adaptive construction](../../HeapBounds/AdaptiveConstruction.lean), [finite criterion](../../HeapBounds/Main.lean) and [verification guide](../../VERIFICATION.md) distinguish the formal statements from the paper calculations.

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy.
