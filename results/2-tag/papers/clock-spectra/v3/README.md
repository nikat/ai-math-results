# The four-symbol threshold for bounded XOR clocks in 2-tag systems

**Third edition · 31 December 2026**

Nikita Miropolskiy

[Article](ClockSpectra.pdf) · [Appendices](ClockSpectra-Appendices.pdf) · [Source](main.tex) · [Literature](literature.md) · [Contributions](research-summary.md)

A fixed 2-tag table on at most three letters realizes one of seven bounded XOR spectra, each with at most eight masks. With an eraser, the worst minimum program length for an integer rule cap $L\ge3$ is $\max(19,2L-3)$. The four-letter table of de Ferrière realizes exactly the eventually periodic masks of power-of-two period. The article gives exact minimum lengths, including 25 letters for $(1000)^\infty$.

[Verification record](Reproduction.md) · [Comparison with v2](Comparison.md) · [Four labels and equality cases](ClockSpectra.md)

The new structural proof excludes the primitive quadratic by maximizing a single weight on descendants. It needs no incidence enumeration. The decision algorithm retains the separate finite reductions. The extra period-three results in S1 §§8–9 assume a local law on all tokens. Sections 10–11 program a full tree action on a minimal alphabet. Sections 12–13 give a direct test for the three eight-mask classes and sharp costs of 9, 9 and 7. The [proof revision](https://github.com/nikat/ai-math-results/tree/85d013f22fd00b44d26ccb968d3a41fa12aedc73/results/2-tag) fixes the Lean sources for this edition.

## From the paper to Lean

The [proof guide](../../../lean/ClockSpectra/README.md) describes the Lean 4.37.1 development. Run the following commands in the topic directory, three levels above this file.

```sh
lake build ClockSpectra
LEAN_NUM_THREADS=2 lake env leanchecker --verbose ClockSpectra
python3 -B papers/clock-spectra/v3/compare_lean.py
python3 -B papers/clock-spectra/v3/compare_edition.py
python3 -B papers/clock-spectra/v3/check_walks.py --lean
```

The [root module](../../../lean/ClockSpectra.lean) reports axiom dependencies. The following names are in the `ClockSpectra` namespace.

| Article | Lean | Scope |
| --- | --- | --- |
| §§1–2 | `stream_iff`, `interleaving` | Uniform boundedness over all histories, XOR on every input stream and the exact stripe criterion |
| S1 §2 | `odd_program_iff`, `TokenCover.bound_iff`, `Maximal.first_cover` | From a two-token identity to odd-length programs, and the sharp cost from the first common length when a bounded token translates |
| Theorem 1 and §3 | `classification`, `class_exists_iff` | One of seven spaces for every table on one to three letters, with sharp alphabet minima |
| §3 and S1 §§4, 8 | `Primitive.saturated_labels`, `Primitive.minimum_length`, `ThreeCycle.up_to_renaming` | Exclusion on three letters, sharp costs under the primitive law and equality on four letters |
| §3 and S1 §5 | `Fourth.lift_filter`, `Fourth.correction_zero`, `diagonal_lower` | Delete unmarked factors without changing the two-bit invariant, then reduce all lower rows to one multiplier |
| S1 §9 | `SumSystem.criterion`, `SectionLaw.graph_iff`, `SectionLaw.pump_iff`, `SectionLaw.token_bound`, `SectionLaw.tokenTest_iff` | Two equivalent graph criteria, a uniform cutoff and a polynomial-time test for bounded tokens under a quadratic section law |
| S1 §10 | `PrescribedPeriod.spectrum_iff`, `PrescribedPeriod.minimum_length`, `PrescribedPeriod.length_iff` | A fixed table for each period, its full spectrum and all attainable lengths |
| S1 §11 | `PrescribedPeriod.prefix_minimum`, `PrescribedPeriod.action_length_iff`, `LevelActivity.alphabet_bound` | Exact prices and unique continuations of all tree actions through depth $d+1$, with a sharp alphabet bound |
| S1 §12 | `SectionLaw.pulse_iff`, `SectionLaw.translating_token`, `SectionLaw.available_iff`, `SectionLaw.nine`, `SectionLaw.five` | Bounded tokens, pulses and mask prices on any finite alphabet satisfying the section law |
| S1 §12 | `SectionLaw.read_action`, `SectionLaw.unique_action`, `SectionLaw.action_length_iff`, `SectionLaw.program`, `SectionLaw.full_actions` | Read and synthesize bounded actions from the first three bits under the same law, including input-dependent actions |
| S1 §§12–13 | `Maximal.class_iff`, `Maximal.length_iff`, `Maximal.exact_price`, `Maximal.sharp_nine`, `Maximal.sharp_seven`, `Alternating.normal_forms`, `Alternating.cycle_iff` | Test V, VI and VII on arbitrary ternary tables, calculate their exact lengths, and characterize VII by three forms or a two-step cycle |
| §4, D1 and E | `Stationary.descent`, `Trace.trace_odd`, `Exceptional.fixed_color`, `Exceptional.positive_length`, `Exceptional.positive_pulse` | Integer descent, a three-bit invariant and positive lengths 156 for an identity and 311 for a pulse |
| D1 §4 | `Trace.fixes_iff`, `Trace.finite_even`, `Trace.depth_exact`, `Trace.uniform_bound`, `Trace.depth_sharp` | The least prefix length detecting every odd token word, for each of the two mixed matrices with the repeated source in one stripe |
| §4, A–E | `Decision.classifyFinite_correct`, `MaskInput.contains_iff_spectrum` | Classify arbitrary finite rules and test any prefix with a nonempty period |
| §5, F | `Cost.exact_costs` | Sharp worst minimum at every rule cap, with a designated eraser |
| §6 | `Four.four_symbols`, `Four.optimal25` | All and only masks with a power-of-two eventual period for the fixed table, exact lengths and the optimum 25 |

Lean proves these results independently of the programs below. It uses finite charts for the periodic case. The irreducible proof now checks a short positive word. The previous longer identity is still verified independently. There is no formal equivalence claim for the Python and Lean programs. The numerical surveys are separate experiments.

## Reading the proof

Start with [Complete.md](Complete.md) for the decision theorem and [Costs.md](Costs.md) for the length theorem. The print companion contains twenty notes. The case proofs and the finite calculations identified in [Complete §5](Complete.md#5-reproduction-and-scope-of-the-checks) form part of the proof. The article gives the entire proof for the four-letter table of de Ferrière.

The PDF attachment `ClockSpectra-Proofs.zip` contains the proof sources, scripts and reference outputs. Its SHA-256 is printed in the proof guide. If reading the extracted attachment, start at [Complete.md](Complete.md). The article, print companion, verification record, typesetting sources and Lean project are available in the full edition.

| Part | Proof files |
| --- | --- |
| A · Pruning and erasure | [Recognition](Recognition.md), [Eraser](Eraser.md), [Triangular](Triangular.md) |
| B · Closed components | [Closed sinks](sink_closed.md) |
| C · Critical singleton | [Singleton](Singleton.md), [Odd](sink_odd.md), [Radix](sink_radix.md), [Periodic](Periodic.md) |
| D · Critical pairs | [Trace one](TraceOdd.md), [One and four](sink_four.md), [Double](ps_double.md), [Equal](ps_equal.md), [Split](Split.md), [Inverse §§1–2](sink_inverse.md), [Module](KModule.md) |
| E · Irreducible triple | [Finite reduction and positive identity](irr_proof.md) |
| F · Length | [Costs](Costs.md) |
| S · Supporting notes | [Structural proof](ClockSpectra.md), [Optional module bound](KSupport.md) |

## Computation

Use Python 3.10 or later with assertions enabled. Both the classifier and the required proof calculations use only the standard library. Run commands from this directory.

```sh
python3 reproduce.py
```

This executes the finite calculations identified in [Complete.md §5](Complete.md#5-reproduction-and-scope-of-the-checks). The script stops on failure. It compares the eraser, small-cap and irreducible outputs with their reference values. [The section checks](check_counts.py) read the 156-token identity directly from [Appendix E, §7](irr_proof.md) and verify its three levels after deletion.

```sh
python3 reproduce.py --all
```

This adds comparisons, examples and censuses, including direct and grouped counts at cap four and the grouped count at cap six. It needs a C++17 compiler for the historical 10,518,528 assignments. [D1](TraceOdd.md) now handles both trace-one matrices by section counts and divisibility. The earlier [two lifts](LiftHistory.md) are also optional. These provide regression evidence. The argument for arbitrary rule lengths uses the reductions and the finite calculations specified above.

For the matrices $N_1,N_2$ of [D1 §4](TraceOdd.md), suppose the repeated source lies in a single stripe. The least depth $d$ at which every fixing product has even token length lies between one and five. It depends only on the matrix and the two source lengths modulo four. The [independent per-table test](check_trace.py) builds an odd product fixing $d-1$ levels, then checks the upper bound with signed permutations. Its default run covers all 24,150 eligible tables through cap nine. The two correcting pairs in the proof give explicit positive words even in the 5,300 cases that need five levels.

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

## Direct test for eight masks

[The direct test](maximal.py) recognizes V, VI or VII from the section law, the first two flips and boundedness. It returns `None` for I–IV. In each of the three maximal classes the initial three bits determine the mask. The function `programs` gives a shortest physical word for each initial triple. The function `largest` reads the largest of these eight lengths directly from the parities of the marked rows. It gives 9 for even marks only, 7 for odd marks only and 5 otherwise. The separate `cycle` test returns two physical words exchanged by either input exactly for VII.

```python
from maximal import cycle, largest, maximal, programs

P = dict(E="", A="BBE", B="AA")
assert cycle(P) == ("BBE", "AA")
assert maximal(P)[0] == "VII"
assert largest(P) == max(map(len, programs(P)[1].values())) == 5
assert maximal(dict(E="", B="EC", C="E"))[1]["101"] == 9
```

The default [comparison](check_maximal.py) checks all inputs at cap three and grouped candidates at cap five. Use `python3 -B check_maximal.py --cap 6` to check 762,482 grouped representatives and compare the accepted families with the cap-six census. [The alternating examples](check_alternating.py) cover all three forms through cap ten. The finite-state interpretation and counting formula are proved on paper. The Lean declarations concern the mathematical criteria, costs and normal forms.

## All bounded actions under a common section law

[The action compiler](local_actions.py) accepts closed tables on any finite nonempty alphabet of single characters. It checks the quadratic section law in [S1 §12](ClockSpectra.md), raises `ValueError` if no such law holds and computes all shortest representatives using the bounded letters. A key $(a,x,y)$ records the initial flip and the section signatures on inputs 0 and 1. The function `permutation` gives the eight three-bit images, with the earliest bit least significant. The keys in `masks` give the first three mask bits in chronological order.

```python
from local_actions import compile_actions, masks, permutation

law, bounded, words = compile_actions(dict(E="", B="EC", C="E"))
assert len(words) == 128 and len(masks(words)["101"]) == 9
key = (1, (0, 0, 1), (0, 0, 1))
assert len(words[key]) == 9
assert permutation(key) == tuple(i ^ 5 for i in range(8))
```

[The action checks](check_actions.py) compare 61,374 actions on 3,717 qualifying tables with direct search on permutations, and verify their full residual closures. Extra examples exercise larger alphabets. The common-length formula is also checked on all 198 abstract generator sets allowed by the character argument, without assuming that each is realized by a table. Both the three-bit criterion and the nine-letter bound in this paragraph require the section law.

## Period-three queries under the primitive law

For a finite alphabet of any size [primitive.py](primitive.py) checks the two sections of every token as in [S1 §§8–9](ClockSpectra.md). On a qualifying table it returns the bounded letters and an exact length for each realizable mask. The keys give the first three bits. After the leading bit, extend the remaining pair by $u_{j+2}=u_j+u_{j+1}$ modulo two.

```python
from primitive import analyze

table = dict(E="", A="B", B="CCE", C="AAAAE")
bounded, costs = analyze(table)
assert bounded == set(table)
assert costs["001"] == 4  # leading zero and suffix (011) repeated
assert costs["011"] == 2  # (011) repeated from the beginning
assert analyze(dict(table, D="BB"))[1]["001"] == 2
```

A failed local law raises `ValueError` and says nothing about the spectrum. Lean proves both graph criteria on all eight states per letter. Its executable `SectionLaw.tokenTest` searches for three walks on the same block. If every terminal is positive and every row has a child on each input, the full support is constant and a single graph suffices. The coefficient order in Lean is $\rho,\kappa,\sigma$. In Python it is $\sigma,\kappa,\rho$. The Python program builds only the states reached from the initial tokens. With $N$ such states it tries the support graph up to $N$ supports and then uses [three walks](walks.py). Each simultaneous search visits at most $N^3$ triples.

[The walk comparison](check_walks.py) includes 9,604 two-state systems, 700 larger systems, and all 16,702 valid local laws among 64,229 tables at cap three. With `--lean` it also calls [the Lean evaluator](dump_walks.lean) on the two-state systems, those laws and five physical examples, giving 69,019 state decisions across 26,311 inputs. [check_primitive.py](check_primitive.py) compares it with the three-letter classifier and checks the two four-letter forms with arbitrary eraser positions through rule length seven.

## A table for each period

Section 10 of [S1](ClockSpectra.md) gives a separate construction. For $d\ge1$ the table on $d+1$ letters realizes all masks with a leading bit and period $d$ thereafter. The minimum length reads these $d+1$ bits as a binary integer with the low bit first. This table is outside the primitive law at $d=3$.

```python
from check_periods import rules, program, translated

table = rules(3)
bits = (0, 0, 1, 1)
word = program(bits)
assert len(word) == 12
translated(table, word, bits)
```

The table also realizes every binary tree automorphism through depth $d+1$, including input-dependent actions. Section 11 proves that each has a unique continuation here and gives its shortest program. The alphabet is minimal for this stronger task. The function `compile_prefix` takes the permutation of the leaves, encoded in order of increasing integers with the first bit least significant. The regression verifies every one of the 32,768 permutations arising from tree actions at depth four.

## Rebuild from the full edition

Use TeX Live with pdfLaTeX, Latin Modern and the standard graphics packages. The print companion additionally requires Pandoc 3. The article embeds the exact archive produced by the first command.

```sh
export SOURCE_DATE_EPOCH=1798675200 TZ=UTC LC_ALL=C
python3 package.py
for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=ClockSpectra main.tex
done
python3 typeset_appendices.py . build
```

The last command writes `build/ClockSpectra-Appendices.pdf` and the matching TeX source. To extract the attachment with Poppler, run `pdfdetach -save 1 -o supplement.zip ClockSpectra.pdf` and compare `sha256sum supplement.zip` with the digest in the proof guide.

From the full edition, `python3 -B validate_edition.py` checks the PDF page counts, the twenty printed note references, all five Python examples above, local Markdown paths and every embedded file against the sources and digest. It requires the Poppler commands `pdfinfo`, `pdftotext` and `pdfdetach`. With `--rebuild` it also recreates the documents in an empty directory and checks byte identity. That comparison assumes the same typesetting tools and fonts. This edition used pdfTeX 1.40.29 and Pandoc 3.9.0.2.

## Clarifications carried over from the second edition

* Theorem 1 and [Complete §1](Complete.md) distinguish classification of a finite table from membership for finitely described masks. The recurrence test now has a Python implementation.
* The article identifies its attached proof sources and separates proof calculations from optional experiments. Section 5 names both the small-cap survey and the six-bit exclusion.
* [The lift checker](irr_lift_check.py) separates verified words from deductions using the quotient. [The inverse checker](check_inverse.py) separates free-word tests from classifier regression.
* [Module §9](KModule.md) states the odd-prime divisibility condition. [Double §1](ps_double.md) accounts for the final unit shift of each physical letter.
* Sections 3–5 clarify the separate basis word, signed path differences, source-count hypothesis, trajectory coordinates, simultaneous divisibility induction and integer rule cap.
* [Recognition §4](Recognition.md) proves the binary obstruction by divisibility. Having both copies of a letter in the same stripe need not cause unbounded growth. The [counterexample](../../../lean/ClockSpectra/BinaryCorrection.md) has 26 descendants and maximum length 20.
* [Complete §4](Complete.md) specifies the copier and the nonempty feed. The last inverse case in the article states the inherited parity and displacement conditions.

OpenAI ChatGPT and Codex did most of the research work. An independent AI agent reviewed the first edition. There has been no human peer review. [CC BY 4.0](../../../LICENSE).
