# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy** · [Binary heaps](../../README.md)

The [first edition](v1/README.md) studies the optimal comparison count under a uniform random order and gives an algorithm using partial orders on blocks of up to 511 keys. The proof of the perfect-size criterion applies to unrestricted finite comparison programs. Lean also proves the numerical existence bound using a variant with product quotas.

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · HeapBounds](v1/README.md) | 29 December 2026 | [PDF](v1/HeapBounds.pdf) · [LaTeX](v1/main.tex) | Proved | — |
<!-- editions:end -->

The [main development](../../HeapBounds/Main.lean), [adaptive construction](../../HeapBounds/AdaptiveConstruction.lean) and [verification guide](../../VERIFICATION.md) distinguish the formal statements from the paper calculations.

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy.
