# A deterministic 3.376866-competitive algorithm for online traveling repairpersons

**Nikita Miropolskiy** · [ORCID](https://orcid.org/0009-0002-7493-5514) · 29 December 2026 · v1

[PDF](main.pdf) · [LaTeX](main.tex) · [Metadata](edition.json) · [Research contributions](research-summary.md)

A deterministic algorithm for weighted online traveling repairpersons has competitive ratio at most 3.376866 on any metric with a common depot and any positive number of servers. It chooses the route at departure and adapts the return deadline to arrivals during the phase. A finite averaging law certifies the cutoff choice. Lean proves the bound, including the real inequalities in the certificate.

## Formalization

Full. The [Lean proof at the cited revision](https://github.com/nikat/ai-math-results/tree/ea217aa888bdbe3d7e23be4c8d443b1a250b33ff/results/online-trp) establishes `OnlineTRP.online_competitive`. Table 2 maps the statements to the Lean declarations. The algorithm assumes instantaneous computation and reversible travel along a leg. A finite route optimization is allowed. See the [verification guide](../../../VERIFICATION.md) for the representation of appointments and first visits.

## Contributions and license

OpenAI ChatGPT and Codex did most of the research work, including the phase rule, the credit argument, the search for constants, the Lean formalization and the manuscript, under the direction of Nikita Miropolskiy.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25756205) | [10.5281/zenodo.25756205](https://doi.org/10.5281/zenodo.25756205) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.11325v1) | [2612.11325v1](https://hexagonmath.org/abs/2612.11325v1) | [PDF](https://hexagonmath.org/pdf/2612.11325v1) |
| [aiXiv](https://aixiv.online/abs/2612.12269v1) | [2612.12269v1](https://aixiv.online/abs/2612.12269v1) | [PDF](https://aixiv.online/pdf/2612.12269v1) |
