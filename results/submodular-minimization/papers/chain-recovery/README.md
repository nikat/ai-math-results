# Recovering all submodular minimizers from a maximal chain

**Nikita Miropolskiy** · [All papers](../README.md) · [Lean theorem](../../lean/ChainRecovery.lean)

Given an inclusion-maximal chain of submodular minimizers with k strict steps, a deterministic algorithm recovers the entire minimizing family in (1/4 + o(1))k² additional exact value queries. This constant is sharp for every prescribed chain, even for randomized algorithms required to finish correctly within their budget with any fixed positive probability on each input. For worst-input expected cost and success probability at least s, the sharp constant is s/4.

The input includes a maximal chain. The result measures the additional cost of identifying all minimizers once that chain is known.

## Editions

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · Sharp query constant](v1/README.md) | 30 December 2026 | [PDF](v1/main.pdf) · [LaTeX](v1/main.tex) | Proved | — |
<!-- editions:end -->
