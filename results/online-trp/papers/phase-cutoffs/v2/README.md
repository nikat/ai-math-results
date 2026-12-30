# A deterministic 3.3768656-competitive algorithm for online traveling repairpersons

**Nikita Miropolskiy** · [ORCID](https://orcid.org/0009-0002-7493-5514) · 30 December 2026 · v2

[PDF](main.pdf) · [LaTeX](main.tex) · [Metadata](edition.json) · [Research contributions](research-summary.md) · [First edition](../v1/README.md)

A deterministic algorithm for weighted online traveling repairpersons achieves a competitive ratio of 3.3768656 on any metric with a common depot and any positive number of servers. The proof compares two cumulative moments and uses a single quadratic density on the last interval. Lean verifies the guarantee, including the numerical bounds.

## What changed

The competitive factor drops from 3.376866 to 3.3768656. The new phase rule uses a simpler score and different constants. One comparison at the cap switch replaces interpolation between old-request bounds. The final interval of the averaging law uses a quadratic density in place of eight slopes. The mass at the start of the last interval plus the polynomial increment exceeds 1.00000000041 before normalization. The proof and the formalization are self-contained apart from the Lean standard library and Mathlib.

## Formalization

The [main theorem](../../../lean/OnlineTRP.lean) is `OnlineTRP.online_competitive`. Table 1 maps the paper to the Lean declarations. [Polynomial.lean](../../../lean/OnlineTRP/Polynomial.lean) proves the interval inequalities and the mass estimate. The [verification guide](../../../VERIFICATION.md) gives the reproduction commands, the interpretation of first visits and the exact proof dependencies.

[Proof revision](https://github.com/nikat/ai-math-results/tree/7b02f1cdfc40584fff96b369d0815f8eb6aeeeb2/results/online-trp) · [First-edition proof and manuscript](../v1/README.md)

## Contributions and license

OpenAI ChatGPT and Codex did most of the research under the direction of Nikita Miropolskiy. They developed the phase rule and its credit argument, simplified the score, found the improved parameters and polynomial certificate, and wrote the Lean proof, independent arithmetic checks and manuscript.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
