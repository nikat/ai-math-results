# Dual Coloring by square-zero substitution

**Third edition, 30 December 2026.** Nikita Miropolskiy, ORCID [0009-0002-7493-5514](https://orcid.org/0009-0002-7493-5514).

One randomized trial returns either failure or a proper coloring with at most n-k colors. On a yes-instance its failure probability is strictly below 1/128. Direct coordinate substitutions and power-sum edge weights give an explicit additive work bound in a graph and table model, with O(k log(k+1)) fair bits. Lean verifies the executable trial, including bit decoding and recovery of the color classes.

For $\ell=1+\lfloor\log_2(k+1)\rfloor$, the complete trial reads at most $k(8+3\ell)$ fair bits. Its charged work in the model of Sections 5 and 6 is at most

$$
30000(n+1)^3+10^{13}(k+1)^7\ell^3\,2^k.
$$

The computational model charges graph scans, mask operations, ranked subset products and field conversions. The [second edition](../v2/README.md) proves a bounded-word machine result for its own decision program.

- [Six-page manuscript](DualColoring.pdf) and [TeX source](main.tex)
- [Lean project at the cited revision](https://github.com/nikat/ai-math-results/tree/38452ffc1b0d33a390bfcafc2451224b8dbbc972/results/dual-coloring)
- [Main theorem and executable trial](../../../DualColoring/DirectTheorem.lean)
- [Verification scope](../../../VERIFICATION.md) and [examples](../../../Examples.lean)
- [Contribution record](research-summary.md) and [edition metadata](edition.json)

The main declaration is `DualColoring.Direct.constructive`. Run `make check` and `make replay` in the topic directory using Lean 4.37.1 and Python 3.10 or newer.

OpenAI ChatGPT and Codex did most of the research, proof development, formalization, testing and writing under the direction of Nikita Miropolskiy.
