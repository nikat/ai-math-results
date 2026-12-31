# Sharp periodicity in the vector subtraction games T(2, 4m+1)

**Grundy2 · v2 · 30 December 2026**

[Nikita Miropolskiy](https://orcid.org/0009-0002-7493-5514)

[PDF, 9 pages](main.pdf) · [LaTeX](main.tex) · [Edition metadata](edition.json) · [Comparison and contributions](research-summary.md) · [First edition](../v1/README.md)

## The result

For $b=4m+1$ with $m\ge1$, put $p=4b+2$, $r=b(b+1)+4$ and $q=p+r$. The full Sprague–Grundy function is invariant under $(p,r)$ for $y-x\ge2$, with sharp margin 2.

For **every** $D\ge0$ the paper gives the exact least $X_0$ such that $(q,q)$ preserves values throughout $x\ge X_0$, $0\le y-x\le D$. The [formula](../../../README.md) has steps of width $b-2$. For $D>0$, adding $r-p$ to the cap increases the threshold by $p$. In the band of Chakrawar’s Conjecture 3 the threshold is $p$, an improvement of one period over the conjectured $p+q$.

## What changed

Two boundary tests replace the earlier three-strip reduction. At equal translated index sums the diagonal equality is proved first. The tests fit in the same square $-10\le i,j\le6L$ at every size $L=2m+1$.

One induction proves that contracting any free interval of length nine preserves values at every odd $L\ge43$. The inverse operation permits insertion at length seven for odd starting sizes at least 41. Lengths eight and six fail at every corresponding size. The revised base uses 21 boards.

## Verification and contributions

The [project](../../../README.md) includes a [verification guide](../../../VERIFICATION.md). The main [Lean declarations](../../../GrundyPeriodicity.lean) are `Grundy.diagonal_thresholds`, `Grundy.periodicity_nat` and `Grundy.thresholds`. The first gives the full classification. The others give the original two shifts and their sharp thresholds. [Proof revision](https://github.com/nikat/ai-math-results/tree/ccf59c616e0badcb378679b03f4c12f414764440/results/vector-subtraction).

Run the following in the topic directory with Lean 4.19.0 and Python 3.10 or later.

```sh
make check
make replay
```

To typeset the manuscript, run pdfLaTeX twice in this edition directory.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

OpenAI ChatGPT and Codex did most of the research work, including the threshold formula, the proof, the Lean formalization, the finite certificates and the manuscript. Nikita Miropolskiy selected the family, checked initial instances and directed the work.

[Research contributions](research-summary.md) · [Manuscript license CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25837263) | [10.5281/zenodo.25837263](https://doi.org/10.5281/zenodo.25837263) | Tagged collection snapshot with the paper and Lean proofs |
| [aiXiv](https://aixiv.online/abs/2612.11503v2) | [2612.11503v2](https://aixiv.online/abs/2612.11503v2) | [PDF](https://aixiv.online/pdf/2612.11503v2) |
