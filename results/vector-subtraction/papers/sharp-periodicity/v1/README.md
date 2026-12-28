# Sharp periodicity in the vector subtraction games T(2, 4m+1)

**Grundy2 · v1 · 27 December 2026**  
[Nikita Miropolskiy](https://orcid.org/0009-0002-7493-5514)

[PDF, 8 pages](main.pdf) · [LaTeX](main.tex) · [Edition metadata](edition.json) · [All editions](../README.md)

For every integer m ≥ 1, the Sprague–Grundy function of T(2, 4m+1) satisfies both translations in the a = 2 case of Chakrawar’s Conjecture 3. The diagonal translation starts at p, one full period earlier than conjectured. Both lower bounds are sharp for the specified translations and fixed band width. A two-place insertion argument reduces the family to finite certificates checked by the Lean kernel.

## Formal verification

[Proof at the cited commit](https://github.com/nikat/ai-math-results/tree/eea776dff007a28483fd26908f7313b64b4907a3/results/vector-subtraction) · [Verification guide](../../../VERIFICATION.md)

The main theorem is `Grundy.periodicity_nat`. The declarations `Grundy.sharpness_nat` and `Grundy.thresholds` give the boundary values and both equivalences. See Section 8 of the manuscript for the complete correspondence.

From the topic directory, run the following commands in order with Lean 4.19.0.

```sh
lake build
make check
make replay
```

## Contributions

OpenAI ChatGPT and Codex did most of the research work, including developing the insertion argument, formalizing the proof in Lean, constructing the finite certificates and drafting the manuscript. Nikita Miropolskiy selected the family, checked initial instances and directed the work.

[Research contributions](research-summary.md) · [Manuscript license CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25699105) | [10.5281/zenodo.25699105](https://doi.org/10.5281/zenodo.25699105) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.10173v1) | [2612.10173v1](https://hexagonmath.org/abs/2612.10173v1) | [PDF](https://hexagonmath.org/pdf/2612.10173v1) |
| [aiXiv](https://aixiv.online/abs/2612.11503v1) | [2612.11503v1](https://aixiv.online/abs/2612.11503v1) | [PDF](https://aixiv.online/pdf/2612.11503v1) |

