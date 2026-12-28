# A universal 32-symbol 2-tag system with optimal initial word length

Nikita Miropolskiy · 27 December 2026 · v1

[Manuscript](SerialTag32.pdf) · [LaTeX](main.tex) · [Checks and decoder](certcheck.py) · [Contributions](research-summary.md) · [Metadata](edition.json)

One fixed table with 32 letters and append words of length at most four simulates arbitrary binary two-stack programs. The manuscript gives a tight worst-case initial length of order m log(m + 1) + n for exact stack output and a live space upper bound using the current stack size.

The exact answer is observed at the unique word starting with `L X`. The system then erases to a single letter. A divergent run produces no report. The lower bound counts possible answers, so it applies only when the evaluator has to recover the full output. For integer inputs the initial data cost is logarithmic in their magnitudes. Working storage depends on the live stacks.

## From the paper to Lean

[Proof commit `565adda01a020638b0099c8e2f10af8432be14a4`](https://github.com/nikat/ai-math-results/tree/565adda01a020638b0099c8e2f10af8432be14a4/results/2-tag) · [Proof guide](../../../lean/SerialTag32/README.md)

All names below are in `SerialTag32`. Write M for the number of rows and D for M times the floor of log₂(M + 1). Lean uses `Source.Program (m+1)`, so M = m+1. For positive M, rounding down changes the paper's cost by at most a factor of two.

| Paper | Lean | Scope |
| --- | --- | --- |
| §§2, 4, Theorem 1 | [Compact.upper](../../../lean/SerialTag32/CompactTheorem.lean), [Compact.table_ids](../../../lean/SerialTag32/CompactAudit.lean) | Fixed table with 32 distinct letters, productions of length at most four and the transcribed numeric rows. One encoder works for every program and every pair of input strings. |
| §§2, 14–15 | [Compact.universal](../../../lean/SerialTag32/BurstUniversal.lean), [Codec.Exact](../../../lean/SerialTag32/Codec.lean) | Exactly one report of both stacks, followed strictly later by natural halting at E. Infinite runs remain silent. |
| §§13–15 | [Compact.exact_length and Compact.encoder_upper](../../../lean/SerialTag32/CompactLength.lean) | The program fixes both schedule terms. The initial length is O(D + n) for n input bits. |
| §§9–15 | [Compact.working_space](../../../lean/SerialTag32/CompactSpace.lean), [Compact.every_time](../../../lean/SerialTag32/CompactTheorem.lean) | O(D + s) at intermediate raw steps, using s live bits at the start of the current instruction. This also covers launch and final erasure. |
| §§2, 16, Theorem 2 | [Lower.witness](../../../lean/SerialTag32/LowerBound.lean), [Compact.optimal](../../../lean/SerialTag32/CompactAudit.lean) | For M ≥ 1024 and each n, some program of at most M rows and an input of exactly n bits require length at least (D + n)/(384q) over q ≥ 2 letters. The bound assumes exact answers. |

The formalization starts with binary two-stack programs. Section 2 gives the usual tape simulation separately. As explained in §19, Lean uses a different lookup schedule from §13 for the same table and controller. The checked bounds concern the existence of a single encoder with all three guarantees. The experimental word lengths and timings are finite checks. The manuscript has not received independent review.

## Reproduce

From `results/2-tag/` with Lean 4.37.1, run

```sh
lake build SerialTag32
LEAN_NUM_THREADS=2 lake env leanchecker --verbose SerialTag32
```

From this edition's directory, run the table and decoder checks with Python 3.10+ and assertions enabled. The full [experiment](../../../experiments/serialtag32/rotor/README.md) also requires Bash, GNU sha256sum and g++ with C++17 support.

```sh
python3 certcheck.py
rotor=../../../experiments/serialtag32/rotor
bash "$rotor/run.sh"
python3 certcheck.py "$rotor/cases/add23.frame" "$rotor/cases/both.frame" "$rotor/cases/add23.bin"
```

The last command prints `["101", ""]`, `["", ""]` and `null`. The last file holds an initial word with no report. The [expected log](../../../experiments/serialtag32/rotor/verification.txt) records the accelerated runs and literal erasures.

To rebuild the manuscript, run `pdflatex -halt-on-error -jobname=SerialTag32 main.tex` twice with Latin Modern, TikZ, microtype, titlesec, fancyhdr and the AMS packages installed.

## Contributions

OpenAI ChatGPT and Codex did most of the research work, including the construction, mathematical arguments, Lean proofs, implementation, tests and preparation of the manuscript, under the direction of Nikita Miropolskiy.

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [Zenodo](https://doi.org/10.5281/zenodo.25712192) | [10.5281/zenodo.25712192](https://doi.org/10.5281/zenodo.25712192) | Tagged collection snapshot with the paper and Lean proofs |
| [Hexagon](https://hexagonmath.org/abs/2612.10196v1) | [2612.10196v1](https://hexagonmath.org/abs/2612.10196v1) | [PDF](https://hexagonmath.org/pdf/2612.10196v1) |
| [aiXiv](https://aixiv.online/abs/2612.11770v1) | [2612.11770v1](https://aixiv.online/abs/2612.11770v1) | [PDF](https://aixiv.online/pdf/2612.11770v1) |

