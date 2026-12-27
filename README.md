# AI math results

Published mathematical research by [Nikita Miropolskiy](https://github.com/nikat) with AI assistance. Each paper comes with its TeX source, Lean proofs and reproducible examples.

[Verification](VERIFICATION.md)

| Topic | Paper | Edition in this collection |
| --- | --- | --- |
| [2-tag systems](results/2-tag/README.md) | [Seven symbols suffice for universal 2-tag evaluation with natural halting](results/2-tag/papers/natural-halting/README.md) | [v1 · Tag7](results/2-tag/papers/natural-halting/v1/README.md) |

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
