# A universal 32-symbol 2-tag system with optimal initial word length

[All 2-tag papers](../README.md)

One fixed table with 32 letters and append words of length at most four simulates arbitrary binary two-stack programs. The manuscript gives a tight worst-case initial length of order m log(m + 1) + n for exact stack output and a live space upper bound using the current stack size.

The bound concerns exact recovery of both stacks. Alphabet minimization and a small absolute program overhead remain open.

[Lean proof guide](../../lean/SerialTag32/README.md) · [Experimental compilers](../../experiments/serialtag32/rotor/README.md)

## Editions

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · SerialTag-32](v1/README.md) | 27 December 2026 | [PDF](v1/SerialTag32.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25712192) · [Hexagon 2612.10196v1](https://hexagonmath.org/abs/2612.10196v1) · [aiXiv 2612.11770v1](https://aixiv.online/abs/2612.11770v1) |
<!-- editions:end -->
