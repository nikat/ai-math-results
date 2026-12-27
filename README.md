# AI math results

[![Verify](https://github.com/nikat/ai-math-results/actions/workflows/verify.yml/badge.svg)](https://github.com/nikat/ai-math-results/actions/workflows/verify.yml)
[![Axioms: standard only](https://img.shields.io/badge/axioms-standard%20only-brightgreen)](VERIFICATION.md)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-blue)](results/2-tag/lean-toolchain)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25691390.svg)](https://doi.org/10.5281/zenodo.25691390)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--7493--5514-a6ce39?logo=orcid&logoColor=white)](https://orcid.org/0009-0002-7493-5514)
[![License: Apache 2.0 and CC BY 4.0](https://img.shields.io/badge/license-Apache%202.0%20%7C%20CC%20BY%204.0-lightgrey)](#license)

Published mathematical research by [Nikita Miropolskiy](https://github.com/nikat). Every paper proves its main theorem in Lean 4 and comes with its TeX source and reproducible examples. OpenAI ChatGPT and Codex did most of the research work. The [Verify workflow](.github/workflows/verify.yml) rebuilds every proof from scratch and rejects `sorry` and nonstandard axioms.

[Verification](VERIFICATION.md) · [Cite this collection](CITATION.cff)

<!-- editions:start -->
| Topic | Paper | Edition in this collection | Archives |
| --- | --- | --- | --- |
| [Universal 2-tag systems](results/2-tag/README.md) | [Seven symbols suffice for universal 2-tag evaluation with natural halting](results/2-tag/papers/natural-halting/README.md) | [v1 · Tag7](results/2-tag/papers/natural-halting/v1/README.md) | [Hexagon 2612.08563v4](https://hexagonmath.org/abs/2612.08563v4) · [aiXiv 2612.11085v2](https://aixiv.online/pdf/2612.11085v2) · [Zenodo](https://doi.org/10.5281/zenodo.25691391) |
<!-- editions:end -->

## Seven symbols suffice

A single seven-symbol 2-tag system evaluates every partial recursive function of finite arity. The input is a queue. Each step removes two letters and appends the production of the first. For example, `aDeG` becomes `eGb` and then `b`. The last word is too short for another step.

On a defined input, the decoder reports the value at exactly one step and the queue later halts. On an undefined input, the computation continues forever in silence. The minimum alphabet size remains open.

[PDF](results/2-tag/papers/natural-halting/v1/Tag7.pdf) · [TeX](results/2-tag/papers/natural-halting/v1/main.tex) · [Supplement](results/2-tag/papers/natural-halting/v1/Checkpoints.pdf) · [Lean theorem](results/2-tag/lean/Tag7.lean#L27) · [Examples](results/2-tag/experiments/tag7/README.md)

This collection starts with Tag7. The preprint is [Hexagon 2612.08563v4](https://hexagonmath.org/abs/2612.08563v4) and [aiXiv 2612.11085v2](https://aixiv.online/pdf/2612.11085v2). Each archive assigns its own version numbers. Zenodo archives every collection release; the [collection DOI](https://doi.org/10.5281/zenodo.25691390) always resolves to the latest one.

## Reproduce

From the collection root, run `make quick` with Python 3.10+ and Make. The full build needs [Lean via elan](https://lean-lang.org/install/) and a C++ compiler.

```sh
make quick     # three terminating examples and one silent cycle
make check     # Lean 4.37.1 proofs and a comparison of the Lean and Python traces
make replay    # kernel replay after the build
```

[Source and adaptation notes](VERIFICATION.md#source-and-adaptations) · [Research contributions](results/2-tag/papers/natural-halting/v1/research-summary.md) · [CC BY 4.0](results/2-tag/LICENSE)

## License

Lean code and scripts are licensed under [Apache 2.0](LICENSE) and manuscripts under [CC BY 4.0](LICENSE-CC-BY-4.0). A topic with its own `LICENSE` file uses that license for all its files: [2-tag systems](results/2-tag/LICENSE) is entirely CC BY 4.0, as published.
