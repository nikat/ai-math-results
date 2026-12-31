# AI math results

[![Verify](https://github.com/nikat/ai-math-results/actions/workflows/verify.yml/badge.svg)](https://github.com/nikat/ai-math-results/actions/workflows/verify.yml)
[![Axioms: standard only](https://img.shields.io/badge/axioms-standard%20only-brightgreen)](VERIFICATION.md)
[![Lean 4](https://img.shields.io/badge/Lean-4-blue)](VERIFICATION.md)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25698419.svg)](https://doi.org/10.5281/zenodo.25698419)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--7493--5514-a6ce39?logo=orcid&logoColor=white)](https://orcid.org/0009-0002-7493-5514)
[![License: Apache 2.0 and CC BY 4.0](https://img.shields.io/badge/license-Apache%202.0%20%7C%20CC%20BY%204.0-lightgrey)](#license)

Published mathematical research by [Nikita Miropolskiy](https://github.com/nikat). Each paper includes TeX source, Lean 4 code and reproducible examples. [MSSC v1](results/min-sum-subset-convolution/papers/mixed-blocks/v1/README.md) has a partial formalization. The other papers have Lean proofs of their main theorems. OpenAI ChatGPT and Codex did most of the research work. The [Verify workflow](.github/workflows/verify.yml) rebuilds every proof from scratch and rejects `sorry` and nonstandard axioms.

[Verification](VERIFICATION.md) · [Cite this collection](CITATION.cff)

<!-- editions:start -->
| Topic | Paper | Edition in this collection | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [Universal 2-tag systems](results/2-tag/README.md) | [The four-symbol threshold for bounded XOR clocks in 2-tag systems](results/2-tag/papers/clock-spectra/README.md) | [v2 · ClockSpectra](results/2-tag/papers/clock-spectra/v2/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25756187) · [Hexagon 2612.11329v1](https://hexagonmath.org/abs/2612.11329v1) |
| [Universal 2-tag systems](results/2-tag/README.md) | [The four-symbol threshold for bounded XOR clocks in 2-tag systems](results/2-tag/papers/clock-spectra/README.md) | [v3 · ClockSpectra](results/2-tag/papers/clock-spectra/v3/README.md) | Proved | — |
| [Universal 2-tag systems](results/2-tag/README.md) | [Seven symbols suffice for universal 2-tag evaluation with natural halting](results/2-tag/papers/natural-halting/README.md) | [v1 · Tag7](results/2-tag/papers/natural-halting/v1/README.md) | Proved | [Hexagon 2612.08563v4](https://hexagonmath.org/abs/2612.08563v4) · [aiXiv 2612.11085v2](https://aixiv.online/pdf/2612.11085v2) · [Zenodo](https://doi.org/10.5281/zenodo.25691391) |
| [Universal 2-tag systems](results/2-tag/README.md) | [A universal 32-symbol 2-tag system with optimal initial word length](results/2-tag/papers/serialtag32/README.md) | [v1 · SerialTag-32](results/2-tag/papers/serialtag32/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25712192) · [Hexagon 2612.10196v1](https://hexagonmath.org/abs/2612.10196v1) · [aiXiv 2612.11770v1](https://aixiv.online/abs/2612.11770v1) |
| [Binary heaps](results/binary-heaps/README.md) | [Adaptive comparisons for binary heap construction](results/binary-heaps/papers/adaptive-construction/README.md) | [v1 · HeapBounds](results/binary-heaps/papers/adaptive-construction/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25748658) · [Hexagon 2612.11096v1](https://hexagonmath.org/abs/2612.11096v1) · [aiXiv 2612.12259v1](https://aixiv.online/abs/2612.12259v1) |
| [Dual Coloring](results/dual-coloring/README.md) | [Dual Coloring by square-zero substitution](results/dual-coloring/papers/square-zero-substitution/README.md) | [v1 · DualColoring](results/dual-coloring/papers/square-zero-substitution/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25720309) · [Hexagon 2612.10410v1](https://hexagonmath.org/2612.10410v1) · [aiXiv 2612.11781v1](https://aixiv.online/abs/2612.11781v1) |
| [Dual Coloring](results/dual-coloring/README.md) | [Dual Coloring by square-zero substitution](results/dual-coloring/papers/square-zero-substitution/README.md) | [v2 · DualColoring](results/dual-coloring/papers/square-zero-substitution/v2/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25734560) · [Hexagon 2612.10410v2](https://hexagonmath.org/2612.10410v2) · [aiXiv 2612.11781v2](https://aixiv.online/abs/2612.11781v2) |
| [First-order logic](results/first-order-logic/README.md) | [One law of minimum size for first-order logic with equality](results/first-order-logic/papers/single-law/README.md) | [v1 · SingleLaw](results/first-order-logic/papers/single-law/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25718184) · [Hexagon 2612.10366v1](https://hexagonmath.org/abs/2612.10366v1) · [aiXiv 2612.11776v1](https://aixiv.online/abs/2612.11776v1) |
| [Min-sum subset convolution](results/min-sum-subset-convolution/README.md) | [Shared inputs across splits in min-sum subset convolution](results/min-sum-subset-convolution/papers/mixed-blocks/README.md) | [v1 · MSSC](results/min-sum-subset-convolution/papers/mixed-blocks/v1/README.md) | **Partial** | [Zenodo](https://doi.org/10.5281/zenodo.25720511) · [Hexagon 2612.10424v1](https://hexagonmath.org/abs/2612.10424v1) · [aiXiv 2612.11782v1](https://aixiv.online/abs/2612.11782v1) |
| [Online traveling repairpersons](results/online-trp/README.md) | [A deterministic 3.376866-competitive algorithm for online traveling repairpersons](results/online-trp/papers/phase-cutoffs/README.md) | [v1 · Phase cutoffs](results/online-trp/papers/phase-cutoffs/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25756205) · [Hexagon 2612.11325v1](https://hexagonmath.org/abs/2612.11325v1) · [aiXiv 2612.12269v1](https://aixiv.online/abs/2612.12269v1) |
| [PA-independent beepers](results/pa-beepers/README.md) | [A 25-state binary Turing machine whose infinite beeping is independent of Peano arithmetic](results/pa-beepers/papers/guard/README.md) | [v1 · Guard25 and Guard26](results/pa-beepers/papers/guard/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25698420) · [Hexagon 2612.09666v1](https://hexagonmath.org/abs/2612.09666v1) · [aiXiv 2612.11484v1](https://aixiv.online/abs/2612.11484v1) |
| [Vector subtraction games](results/vector-subtraction/README.md) | [Sharp periodicity in the vector subtraction games T(2, 4m+1)](results/vector-subtraction/papers/sharp-periodicity/README.md) | [v1 · Grundy2](results/vector-subtraction/papers/sharp-periodicity/v1/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25699105) · [Hexagon 2612.10173v1](https://hexagonmath.org/abs/2612.10173v1) · [aiXiv 2612.11503v1](https://aixiv.online/abs/2612.11503v1) |
| [Vector subtraction games](results/vector-subtraction/README.md) | [Sharp periodicity in the vector subtraction games T(2, 4m+1)](results/vector-subtraction/papers/sharp-periodicity/README.md) | [v2 · Grundy2](results/vector-subtraction/papers/sharp-periodicity/v2/README.md) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25837263) · [aiXiv 2612.11503v2](https://aixiv.online/abs/2612.11503v2) |
<!-- editions:end -->

## Reproduce

From the collection root, `make quick` needs Python 3.10+ and Make. The Lean targets need [Lean via elan](https://lean-lang.org/install/) and a C++ compiler; each topic pins its own Lean version.

```sh
make quick     # fast checks in every topic, no Lean needed
make check     # Lean build and comparison checks in every topic
make replay    # kernel replay after the build
```

[Verification](VERIFICATION.md) describes the coverage, and each topic's README explains its result.

## License

Lean code and scripts are licensed under [Apache 2.0](LICENSE) and manuscripts under [CC BY 4.0](LICENSE-CC-BY-4.0). A topic with its own `LICENSE` file uses that license for all its files: [2-tag systems](results/2-tag/LICENSE) is entirely CC BY 4.0, as published.
