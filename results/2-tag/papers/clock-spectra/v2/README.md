# The four-symbol threshold for bounded XOR clocks in 2-tag systems

**Second edition · 29 December 2026**  
Nikita Miropolskiy

[Article](ClockSpectra.pdf) · [Appendices](ClockSpectra-Appendices.pdf) · [Source](main.tex) · [Literature](literature.md) · [Contributions](research-summary.md)

A fixed 2-tag table on at most three letters realizes one of seven bounded XOR spectra, each with at most eight masks. With an eraser, the worst minimum program length for an integer rule cap $L\ge3$ is $\max(19,2L-3)$. The four-letter table of de Ferrière realizes exactly the eventually periodic masks of power-of-two period. The article gives exact minimum lengths, including 25 letters for $(1000)^\infty$.

## From the paper to Lean

The [proof guide](../../../lean/ClockSpectra/README.md) describes the Lean 4.37.1 development. Run the following commands in the topic directory, three levels above this file.

```sh
lake build ClockSpectra
# To build and replay all proofs in the topic
make check
make replay
```

The [root module](../../../lean/ClockSpectra.lean) reports axiom dependencies. The following names are in the ClockSpectra namespace.

| Article | Lean | Scope |
| --- | --- | --- |
| §§1–2 | `stream_iff`, `interleaving` | Uniform boundedness over all histories, XOR on every input stream and the exact stripe criterion |
| Theorem 1 and §3 | `classification`, `class_exists_iff` | One of seven spaces for every table on one to three letters, with sharp alphabet minima |
| §4, A–E | `Decision.classifyFinite_correct`, `MaskInput.contains_iff_spectrum` | Classify arbitrary finite rules and test any prefix with a nonempty period |
| §5, F | `Cost.exact_costs` | Sharp worst minimum at every rule cap, with a designated eraser |
| §6 | `Four.four_symbols`, `Four.optimal25` | All and only masks with a power-of-two eventual period for the fixed table, exact lengths and the optimum 25 |

Lean proves these results independently of the programs below. It uses finite charts for the periodic case and an explicit second lift. There is no formal equivalence claim for the Python and Lean programs. The numerical surveys are separate experiments.

## Reading the proof

Start with [Complete.md](Complete.md) for the decision theorem and [Costs.md](Costs.md) for the length theorem. The twenty mathematical notes and the finite checks form part of the proof. The article contains the four-letter argument in full.

The PDF attachment `ClockSpectra-Proofs.zip` contains the proof sources, scripts and reference outputs. Its SHA-256 is printed in the proof guide. If reading the extracted attachment, start at [Complete.md](Complete.md). The article, print companion and typesetting sources are available in the full edition.

| Part | Proof files |
| --- | --- |
| A · Pruning and erasure | [Recognition](Recognition.md), [Eraser](Eraser.md), [Triangular](Triangular.md) |
| B · Closed components | [Closed sinks](sink_closed.md) |
| C · Critical singleton | [Singleton](Singleton.md), [Odd](sink_odd.md), [Radix](sink_radix.md), [Periodic](Periodic.md) |
| D · Critical pairs | [Trace one](TraceOdd.md), [One and four](sink_four.md), [Double](ps_double.md), [Equal](ps_equal.md), [Split](Split.md), [Inverse §§1–2](sink_inverse.md), [Module](KModule.md) |
| E · Irreducible triple | [Finite reduction and lifts](irr_proof.md) |
| F · Length | [Costs](Costs.md) |
| S · Supporting notes | [Structural proof](ClockSpectra.md), [Optional module bound](KSupport.md) |

## Computation

Use Python 3.10 or later with assertions enabled. The classifier needs only the standard library. A C++17 compiler is needed for the uniform exclusion in [TraceOdd.md](TraceOdd.md). Run commands from this directory.

```sh
python3 reproduce.py
```

This executes the eight finite calculations identified in [Complete.md §5](Complete.md#5-reproduction-and-scope-of-the-checks). The script stops on failure and compares the eraser, small-cap and trace outputs with the recorded results. The existence argument for the second lift is in [§7.3](irr_proof.md). The checker computes its numerical consequences from the verified first lift and doubled area.

```sh
python3 reproduce.py --all
```

This also runs comparisons, examples and censuses, including direct and grouped counts at cap four and the grouped count at cap six. These provide regression evidence. The argument for arbitrary rule lengths uses the reductions and the finite calculations specified above.

## Class and mask queries

[clock_decide.py](clock_decide.py) accepts a nonempty production table of at most three single-character keys. A mask is given by a binary prefix and a nonempty binary period in chronological order. Neither needs to be minimal.

```python
from clock_decide import classify, contains

table = {"A": "BBC", "B": "AA", "C": ""}
assert classify(table) == "VII"
assert contains(table, "0", "01")
assert not contains(table, "", "1000")
```

Use `decide(table)` to obtain the label and the proof route. The [encoding regression](check_masks.py) compares the recurrence with explicit class members on 13,454 finite descriptions, then checks a delayed discrepancy and invalid inputs.

## Rebuild from the full edition

Use TeX Live with pdfLaTeX, Latin Modern and the embedfile package. The print companion additionally requires Pandoc 3. The article embeds the exact archive produced by the first command.

```sh
python3 package.py
for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=ClockSpectra main.tex
done
python3 typeset_appendices.py . build
```

The last command writes `build/ClockSpectra-Appendices.pdf`. To extract the attachment with Poppler, run `pdfdetach -save 1 -o supplement.zip ClockSpectra.pdf` and compare `sha256sum supplement.zip` with the digest in the proof guide.

## Changes following review

* Theorem 1 and [Complete §1](Complete.md) distinguish classification of a finite table from membership for finitely described masks. The recurrence test now has a Python implementation.
* The article identifies its attached proof sources and separates proof calculations from optional experiments. Section 5 names both the small-cap survey and the six-bit exclusion.
* [The lift checker](irr_lift_check.py) separates verified words from deductions using the quotient. [The inverse checker](check_inverse.py) separates free-word tests from classifier regression.
* [Module §9](KModule.md) states the odd-prime divisibility condition. [Double §1](ps_double.md) accounts for the final unit shift of each physical letter.
* Sections 3–5 clarify the separate basis word, signed path differences, source-count hypothesis, trajectory coordinates, simultaneous divisibility induction and integer rule cap.
* [Recognition §4](Recognition.md) proves the binary obstruction by divisibility. Having both copies of a letter in the same stripe need not cause unbounded growth. The [counterexample](../../../lean/ClockSpectra/BinaryCorrection.md) has 26 descendants and maximum length 20.
* [Complete §4](Complete.md) specifies the copier and the nonempty feed. The last inverse case in the article states the inherited parity and displacement conditions.

OpenAI ChatGPT and Codex did most of the research work. An independent AI agent reviewed the first edition. There has been no human peer review. [CC BY 4.0](../../../LICENSE).

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25756187) | [10.5281/zenodo.25756187](https://doi.org/10.5281/zenodo.25756187) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.11329v1) | [2612.11329v1](https://hexagonmath.org/abs/2612.11329v1) | [PDF](https://hexagonmath.org/pdf/2612.11329v1) |

The Hexagon version links to [ClockSpectra-Proofs.zip](ClockSpectra-Proofs.zip) in this edition. The GitHub PDF embeds the same archive. Both versions print its SHA-256 digest.
