# Dual Coloring by square-zero substitution

**Second edition, 29 December 2026.** Nikita Miropolskiy, ORCID [0009-0002-7493-5514](https://orcid.org/0009-0002-7493-5514).

Two fixed programs decide whether an n-vertex graph has a coloring with at most n-k colors. The first computes the sample width. The second runs the square-zero substitution algorithm on a word-addressed heap. Lean bounds the combined transition count and random bits by (n+2)^D times 2^k and the physical width by k+D(floor(log2(n+2))+1)+3 bits for a single constant D. Every no-instance is rejected and the probability of missing a yes-instance is strictly below 1/128.

The [first edition](../v1/README.md) counted transitions with exact natural numbers and indexed arrays. This edition accounts for finite arithmetic, data addresses, the control stack and the sample width. The random input consists of $n^2$ independent uniform field words. The result is a decision theorem.

- [Manuscript](DualColoring.pdf) and [TeX source](main.tex)
- [Formal theorem](../../../DualColoring/BoundedStandard.lean) and [verification scope](../../../VERIFICATION.md)
- [Contribution record](research-summary.md) and [edition metadata](edition.json)

The main declaration is `DualColoring.Uniform.Bounded.word_ram_trial`. This edition cites [proof revision 42acd93e678f37e581e7ea95f0e2476331cd7632](https://github.com/nikat/ai-math-results/tree/42acd93e678f37e581e7ea95f0e2476331cd7632/results/dual-coloring).

OpenAI ChatGPT and Codex did most of the research work, including the algebraic construction, proof development, Lean formalization, testing and writing, under the direction of Nikita Miropolskiy.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25734560) | [10.5281/zenodo.25734560](https://doi.org/10.5281/zenodo.25734560) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/2612.10410v2) | [2612.10410v2](https://hexagonmath.org/2612.10410v2) | [PDF](https://hexagonmath.org/pdf/2612.10410v2) |
| [aiXiv](https://aixiv.online/abs/2612.11781v2) | [2612.11781v2](https://aixiv.online/abs/2612.11781v2) | [PDF](https://aixiv.online/pdf/2612.11781v2) |
