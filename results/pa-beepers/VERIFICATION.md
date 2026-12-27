# Verifying the PA-independent beepers

This self-contained proof revision pins [Lean 4.33.1](lean-toolchain). Run `make quick` for the table checks and `make check` for the Lean build and audit. Then run `make replay` for the fresh kernel replay. The optional `make search` target uses a C++17 compiler.

[Guard.certificate](lean/Guard/Results.lean) combines the literal inputs, state counts, totality, event agreement, truth and PA independence. The [quotient results](lean/Guard/Quotient.lean) address direct row identification only. The 19 imported modules retain the [Mira Cult license](Mira-Cult-MIT.txt).

## Exhaustive dispatch test

Run `python3 scripts/dispatch.py` from this directory. This optional test enumerates all compositions of s from 1 through 18, subtracting one from each part to obtain the word. It computes the successor on digits, then simulates each binary table independently from the corresponding prepared configuration. The target includes the entire tape, the head displacement and the dispatch state. A checked window bounds the cells visited. Crossing its boundary fails the test.

Each table passes 262,143 input words in 47,384,968 moves. The longest dispatch takes 1,214 moves. The counts exclude the blank boot. The test checks silence on positive inputs and the restart event and duration on all-zero inputs. It also checks the projection on all 52 arms of Guard26. The unrestricted statements in the manuscript rely on proofs.
