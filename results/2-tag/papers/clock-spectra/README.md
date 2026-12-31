# The four-symbol threshold for bounded XOR clocks in 2-tag systems

[Third edition](v3/README.md) · [Article](v3/ClockSpectra.pdf) · [Appendices](v3/ClockSpectra-Appendices.pdf) · [Proof map](v3/Complete.md) · [Classifier](v3/clock_decide.py)

A table on at most three letters realizes one of seven bounded XOR spectra. The class can be computed from its finite rules. Four letters suffice for an infinite spectrum. The paper gives a sharp worst-case program length with erasure and exact program lengths for the four-letter example. The lower bound concerns bounded clocks under all input histories. The minimum alphabet for autonomous universal computation is a separate question.

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v2 · ClockSpectra](v2/README.md) | 29 December 2026 | [PDF](v2/ClockSpectra.pdf) · [LaTeX](v2/main.tex) · [Supplement](v2/ClockSpectra-Appendices.pdf) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25756187) · [Hexagon 2612.11329v1](https://hexagonmath.org/abs/2612.11329v1) |
| [v3 · ClockSpectra](v3/README.md) | 31 December 2026 | [PDF](v3/ClockSpectra.pdf) · [LaTeX](v3/main.tex) · [Supplement](v3/ClockSpectra-Appendices.pdf) | Proved | — |
<!-- editions:end -->

## Lean development

The [proof guide and coverage table](../../lean/ClockSpectra/README.md) and [Lean entry point](../../lean/ClockSpectra.lean) document the formalization of v3. Lean verifies the structural classification, the sharp program-length formula at every erasing cap and the four-letter theorem. The [total classifier](../../lean/ClockSpectra/Total.lean) covers all tables on one to three letters, including arbitrary production lengths. Its Boolean membership test accepts a finite prefix followed by a nonempty period. Two supplemental notes give a [correction to the binary argument](../../lean/ClockSpectra/BinaryCorrection.md) and a [constructive second lift](../../lean/ClockSpectra/SecondLift.md). The companion includes the revised binary proof. See the [changes from v2](v3/Comparison.md) for the shorter classification proof, exact prices for the three largest classes and new results on prescribed periods.

ChatGPT and Codex did most of the research work. No human peer review has taken place.
