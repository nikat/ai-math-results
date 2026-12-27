# Guard25 and Guard26

**Version 1 · 27 December 2026 · 10 pages**

Nikita Miropolskiy · [ORCID](https://orcid.org/0009-0002-7493-5514)

[PDF](main.pdf) · [TeX](main.tex) · [Metadata](edition.json) · [Proof map](../README.md) · [Build instructions](../../../README.md) · [Contributions](research-summary.md)

Mira Cult’s five-symbol [Stair-36](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers/extensions/stair36/PROOF.md) already supports unrestricted comparison and a linear singleton restart. Guard25 implements the same positive word update on a binary tape, with a moving 01 guard and a different singleton restart. Relative to the cited Stair26 revision, the number of states falls from 26 to 25 for a transition signal and from 27 to 26 for a state signal. The paper gives both programs, a tape-level simulation, and a proof of PA independence for the two specified formulas.

[Proof revision b623f64eb14f7bdeb041f7b612723e38139dc948](https://github.com/nikat/ai-math-results/tree/b623f64eb14f7bdeb041f7b612723e38139dc948/results/pa-beepers)

The [main theorem](../../../lean/Guard/Results.lean) is `Guard.certificate`. A clean build, declaration audit and fresh kernel replay passed with Lean 4.33.1. The paper marks the sharper timing estimate separately.

OpenAI ChatGPT and Codex did most of the research work, including the construction, proof development, Lean adaptation, finite checks and manuscript, under the direction of Nikita Miropolskiy. The manuscript has received automated review.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25698420) | [10.5281/zenodo.25698420](https://doi.org/10.5281/zenodo.25698420) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.09666v1) | [2612.09666v1](https://hexagonmath.org/abs/2612.09666v1) | [PDF](https://hexagonmath.org/pdf/2612.09666v1) |
| [aiXiv](https://aixiv.online/abs/2612.11484v1) | [2612.11484v1](https://aixiv.online/abs/2612.11484v1) | [PDF](https://aixiv.online/pdf/2612.11484v1) |

## Licenses

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). New Lean code and scripts are licensed under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The 19 imported modules and material adapted from Mira Cult retain the [MIT notice](../../../Mira-Cult-MIT.txt).
