# Verifying the PA-independent beepers

This topic pins [Lean 4.33.1](lean-toolchain) to match the imported Mira Cult development and uses only the standard library. From this directory: `make quick` checks row refinement and transition coverage for both beepers in Python; `make check` builds Guard, audits the declarations, compares both tables with the manuscript and checks the edition metadata; `make replay` replays the compiled modules with leanchecker; `make search` runs the optional finite test of one-pair contractions with a C++17 compiler; `make paper` builds the manuscript PDF with Tectonic.

[Guard.certificate](lean/Guard/Results.lean) combines literal input parsing, totality, state counts, agreement of the event streams, truth and PA independence of both closed formulas. [Two row quotient theorems](lean/Guard/Quotient.lean) exclude direct identifications only. The [proof map](papers/guard/README.md) separates these claims from the handwritten quadratic time bound and the finite search. The 19 imported modules retain the [Mira Cult license](Mira-Cult-MIT.txt).

## Exhaustive dispatch test

Run `python3 scripts/dispatch.py` from this directory. This optional test enumerates all compositions of s from 1 through 18, subtracting one from each part to obtain the word. It computes the successor on digits, then simulates each binary table independently from the corresponding prepared configuration. The target includes the entire tape, the head displacement and the dispatch state. A checked window bounds the cells visited. Crossing its boundary fails the test.

Each table passes 262,143 input words in 47,384,968 moves. The longest dispatch takes 1,214 moves. The counts exclude the blank boot. The test checks silence on positive inputs and the restart event and duration on all-zero inputs. It also checks the projection on all 52 arms of Guard26. The unrestricted statements in the manuscript rely on proofs.
