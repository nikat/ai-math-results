# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy** · Collection v1 · 29 December 2026 · [Paper](../README.md)

[HeapBounds.pdf](HeapBounds.pdf) · 22 pages · [main.tex](main.tex) · [edition.json](edition.json) · [Research summary](research-summary.md)

Lean proves both main statements without hypotheses.

- Theorem 1 identifies the limsup of the optimal normalized mean with the perfect-size limit and gives a finite strict criterion. The [Lean proof](../../../HeapBounds/Main.lean) is unconditional.
- Theorem 2 proves the existence of a deterministic family with limiting mean between 1.518976305912613 and 1.518976305944523 comparisons per key. The [unconditional proof](../../../HeapBounds/AdaptiveConstruction.lean) identifies the limit with an [absolutely convergent series](../../../HeapBounds/CoefficientError.lean). The formal witness uses the product quotas described in Section 8. The [Python calculations](../../../experiments/average-case/README.md) are separate checks.

The proof revision is [dd4d4d49e1ec61ae05d8a7cb3c1536170724e114](https://github.com/nikat/ai-math-results/tree/dd4d4d49e1ec61ae05d8a7cb3c1536170724e114/results/binary-heaps). See the [verification guide](../../../VERIFICATION.md) for the commands. Compile from this directory with XeLaTeX twice. The output file name is set with `-jobname=HeapBounds`.

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy. The manuscript is licensed under CC BY 4.0.
