# Shared inputs across splits in min-sum subset convolution

**Edition v1 · 28 December 2026 · Partial formalization**

Nikita Miropolskiy · [ORCID 0009-0002-7493-5514](https://orcid.org/0009-0002-7493-5514)

[Manuscript, 19 pages](MSSC.pdf) · [TeX source](main.tex) · [Research summary](research-summary.md) · [Verification scope](../../../VERIFICATION.md)

The proposed time and space bounds are for all output values on arbitrary signed binary inputs. The polynomial factors may depend on the fixed local format. No finite crossover or practical speedup follows.

## Reproduction

From the topic root, run `make verify` with Lean 4.37.1, Make and Python 3.10 or newer. The source imports only the Lean standard library. To rebuild the manuscript, run the following twice from this directory, with XeLaTeX and the Noto Serif, Inter, DejaVu Sans Mono and Latin Modern Math fonts installed.

```sh
xelatex -interaction=nonstopmode -halt-on-error -jobname=MSSC main.tex
```

[Code for the partial formalization and numerical checks](https://github.com/nikat/ai-math-results/tree/ee223cf9783e9043825caed1903a233b373e904f/results/min-sum-subset-convolution) at commit `ee223cf9783e9043825caed1903a233b373e904f`.

## Status

The executable list implementation in `MSSC.Greedy.compute_correct` is verified on all bounded signed inputs. The theorem `MSSC.RAM.filtered_output` checks the full output loop for the records prepared by that algorithm. Its RAM accounting begins at the packed state. The principal conditional theorem `MSSC.RAM.main_of_producer` proves that an efficient implementation of record preparation would imply the headline bound. The producer, `MSSC.MixedBackend` and `MSSC.MainClaim` are still open. Version 1 includes this partial formalization. A complete Lean proof of Claim 1.1 is planned for version 2.

## Contributions

OpenAI ChatGPT and Codex did most of the research work, including the construction, the partial Lean formalization and the manuscript, under the direction of Nikita Miropolskiy.

The manuscript is licensed under CC BY 4.0.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25720511) | [10.5281/zenodo.25720511](https://doi.org/10.5281/zenodo.25720511) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.10424v1) | [2612.10424v1](https://hexagonmath.org/abs/2612.10424v1) | [PDF](https://hexagonmath.org/pdf/2612.10424v1) |
| [aiXiv](https://aixiv.online/abs/2612.11782v1) | [2612.11782v1](https://aixiv.online/abs/2612.11782v1) | [PDF](https://aixiv.online/pdf/2612.11782v1) |

Hexagon compiles a pdfLaTeX copy with different fonts. The document body is byte-for-byte identical to the tagged TeX. aiXiv hosts the tagged XeLaTeX source and PDF.
