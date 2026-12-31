# Shared inputs across splits in min-sum subset convolution

**MSSC v2 · 31 December 2026 · Full formalization**

Nikita Miropolskiy · [ORCID 0009-0002-7493-5514](https://orcid.org/0009-0002-7493-5514)

[Manuscript, 16 pages](MSSC.pdf) · [TeX source](main.tex) · [Rational checker](../../../scripts/check_rates.py) · [Research summary](research-summary.md)

The paper gives deterministic time base **2.80645755** with peak space
base **2.58048** for the whole output table on signed binary inputs.
Its seven self-contained designs go down to space base **2.53400** at
time base **2.80855400**. Time and space suppress polynomial factors
in the number of positions plus the input bit width. The fixed
tables can be very large. These estimates give no practical crossover.

## Verification

The theorem `MSSC.Edition2.signed_bounds` proves both costs and the
full output specification. The program and its polynomial factor
are fixed before seeing the input. All seven choices use integer
formulas proved in Lean. No external rank estimate is required.

The [proof project](https://github.com/nikat/ai-math-results/tree/e7e107bc644e6ccf1f9c94095fe24c5c9d94f74b/results/min-sum-subset-convolution)
uses Lean 4.37.1 and a pinned version of Mathlib. See the
[verification notes](../../../VERIFICATION.md) and
[main theorem](../../../lean/MSSC/ProfileTapeClaim.lean).
Run these commands in the topic directory.

```sh
make verify
python3 -BO scripts/check_rates.py
```

To rebuild the manuscript, run the following command twice in this
directory with pdfLaTeX and Latin Modern installed.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=MSSC main.tex
```

## Contributions

OpenAI ChatGPT and Codex did most of the research work, including the
construction, proofs, verification code and manuscript, under the
direction of Nikita Miropolskiy.

The manuscript is licensed under CC BY 4.0.
