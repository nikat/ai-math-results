# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy** · Collection v1 · 29 December 2026 · [Paper](../README.md)

[HeapBounds.pdf](HeapBounds.pdf) · 23 pages · [main.tex](main.tex) · [edition.json](edition.json) · [Research summary](research-summary.md)

**Theorem 2** gives a deterministic construction whose limiting mean lies between 1.518976305912613 and 1.518976305944523 comparisons per key. It saves about 633.57 comparisons per million keys in the limit relative to [Long’s algorithm](https://hexagonmath.org/2612.00774v1). The [Lean proof](../../../HeapBounds/AdaptiveConstruction.lean) uses product quotas at heights 6 through 8 and identifies the rate with an [absolutely convergent series](../../../HeapBounds/CoefficientError.lean). The [Python calculations](../../../experiments/average-case/README.md) provide separate checks.

**Theorem 1** derives a finite criterion for strict upper bounds from Long’s reduction to perfect trees. The [formal proof](../../../HeapBounds/Main.lean) identifies the optimal limsup. [Long’s convergence theorem](https://hexagonmath.org/2612.00775v1) establishes the full limit over all sizes. Both theorems as stated in this edition have unconditional Lean proofs.

The proof revision is [dd4d4d49e1ec61ae05d8a7cb3c1536170724e114](https://github.com/nikat/ai-math-results/tree/dd4d4d49e1ec61ae05d8a7cb3c1536170724e114/results/binary-heaps). See the [verification guide](../../../VERIFICATION.md) for the commands. Compile from this directory with XeLaTeX twice. The output file name is set with `-jobname=HeapBounds`.

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy. The manuscript is licensed under CC BY 4.0.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25748658) | [10.5281/zenodo.25748658](https://doi.org/10.5281/zenodo.25748658) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.11096v1) | [2612.11096v1](https://hexagonmath.org/abs/2612.11096v1) | [PDF](https://hexagonmath.org/pdf/2612.11096v1) |
| [aiXiv](https://aixiv.online/abs/2612.12259v1) | [2612.12259v1](https://aixiv.online/abs/2612.12259v1) | [PDF](https://aixiv.online/pdf/2612.12259v1) |

The Hexagon copy uses T1 and Latin Modern for pdfLaTeX. The document body is identical to the tagged source. The original release and aiXiv use the XeLaTeX source.
