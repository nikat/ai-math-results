# An explicit second lift for AB, C, BAAB

The [second-edition argument](../../papers/clock-spectra/v3/LiftHistory.md) ends with an existence proof. The following finite witness replaces that part of the proof. The current classifier uses a separate [156-token identity](PositiveIdentity.lean) with a direct check on positive words. No minimality claim is intended.

## The certificate

The identity lengths are **5 and 34,304**, counted in production tokens. Their gcd is one. The argument for the longer identity uses a freely reduced signed word on two symbols. Its three levels of sections have the following lengths after free cancellation.

| Level | Lengths from left to right |
| --- | --- |
| 0 | 13808 |
| 1 | 1014, 0 |
| 2 | 34, 38, 0, 0 |
| 3 | Eight zeros |

At every internal vertex the two input bits are fixed. All leaves act trivially. It follows inductively that the original word acts identically on every stream.

[Signed.lean](Signed.lean) uses the order A, inverse A, B, inverse B for its four signed letters. Their positive spellings are A, CBAB, B, ABAC. A closed graph of 22 physical words proves the inverse cancellations and the four section rules. The graph also contains the expansion of CBABA. Every letter appears in this bounded word, so the factor bound and concatenation give boundedness for every word in this table. In particular, the long identity satisfies the boundedness requirement.

[Second.lean](Second.lean) contains the entire witness, packed in base four, low digit first. Lean checks the section calculation and the length of the positive spelling. [Exceptional.lean](Exceptional.lean) applies the gcd theorem and excludes the two possible extra suffixes with a finite action on **three** input bits. The resulting class is II. Reversal preserves the entire spectrum, which proves the companion case BA, C, BAAB.

## Reproducing the search result

Run `python3 lean/ClockSpectra/second_lift.py` from the project directory. The optional script checks the generated word against the packed data. Lean uses no Python code or external arithmetic in its proofs.

In the notation of §7, start with the four conjugators of the first lift. Pair the middle two. In the doubled word pair the two remaining factors with their opposite signs in the conjugate by H. For each pair, the relative conjugator fixes the origin in the auxiliary dihedral action. After a possible final B, reduction modulo the squares of B and D gives the empty path. Record conjugates of B squared when a B edge doubles back or when a negative B traverses an edge forward. Replace these records with conjugates of V or W, choosing the support on the opposite half of the tree. This adjusts the conjugators without changing the desired tree action.

The resulting relation has length 1,014. The script decomposes it into **334** conjugates of R or its inverse, with signed sum **24**. It verifies the factorization as an equality after free reduction. Lifting each conjugator and replacing R by the corrected first generator gives exponent sums 96 and 48. The script also checks all depth-three sections directly. The independent Lean certificate starts at the final word, so its validity does not require the auxiliary quotient argument.

ChatGPT and Codex did most of the research work.
