# What changes from ClockSpectra v2

The article retains the theorem on the seven spaces, the recognition theorem, the eraser length bound at every cap and the four-symbol dyadic spectrum with its exact cost. This note compares the pre-revision sources with the third edition. Both use Lean 4.37.1.

## Structural proof

The second edition uses stationarity, a split by reducibility, and a finite incidence calculation to eliminate the primitive quadratic. Its five weight vectors give the following counts, reproducible by running `python3 -B ../v2/verify_spectra.py` in the edition directory.

| Weight vector | Incidence matrices | Strongly connected | Survive the binary test |
|---|---:|---:|---:|
| 1,1,2 | 144 | 28 | 2 |
| 1,2,2 | 108 | 22 | 4 |
| 1,2,3 | 56 | 6 | 0 |
| 1,2,4 | 72 | 6 | 2 |
| 2,3,4 | 24 | 2 | 0 |
| **Total** | **404** | **64** | **8** |

The starting Lean proof already avoided this calculation in the nonzero-shear case. Its weights were 1 for a mark and the integer sum of the two flips otherwise. That argument used separation of the three letters and reachability of each letter below every descendant. The flat case had a separate proof. Giving *every* nonzero unmarked pair weight 2 makes the stripe bound automatic in both cases. The positive letters at equality carry the cyclic labels 01, 11 and 10. The odd row of label 11 forces a zero-weight fourth letter. The proof uses one bounded word and works on its closed support.

For persistent shear the same maximum argument counts marks. Deleting lower factors preserves the shear and a corrected third-bit sum. This handles the exceptional lower rows directly. Lean encodes the two bits as an additive invariant modulo four. Both possible numbers of marks now lead to one affine update. The defect of $z=c+\eta a$ cancels on passing to a section of a product with at most one mark. This replaces tracking two end factors around a marked source. The formal proof of the seven-space theorem does not invoke the recognizer.

The four-letter examples, the eraser consequence, the sharp token prices and the normal forms in [S1 §8](ClockSpectra.md) go beyond exclusion. Section 9 gives a polynomial-time test for boundedness using three walks and an algorithm for the prices on any finite alphabet satisfying the same law. Their hypothesis is an identity on the two sections of each token. Section 10 gives a four-letter table with all sixteen masks $a(bcd)^\infty$ that violates the identity. Its generalization realizes a free first bit and any suffix of prescribed period $d$ on $d+1$ letters. All its minimum lengths for masks are distinct. Section 11 gives the price for every prescribed tree action through depth $d+1$ and shows that this stronger task requires $d+1$ letters.

## Recognition

The five weights remain essential to the presented reduction for critical irreducible inputs. All 238 representatives, the 371 ordered candidates and the 388 erasing profiles remain covered. For the nonclosed pair, the relation $D^2=D+2I$ and a common divisibility argument treat both placements of the repeated letter. The 10,518,528 residue assignments in D1 are now an optional regression. The same divisibility argument covers eight cases in E. In another ten cases a positive integral quadratic form halves at every step.

When the two copies lie on a single stripe, D1 §4 gives an additional result. The least depth at which every fixing token product has even length depends only on the source lengths modulo four and the choice of matrix. The worst depths by row parity are 4, 2, 5, 1 and 2, 5, 4, 1. Copies of the third token correct the first three levels. Two pairs of flips, at distances one and two, handle the fourth. Neither the classification nor the recognition procedure uses this sharpness result.

* One block lemma passes the entire output to every appended factor. It certifies 88 physical orbits and four token orbits. The 88 use 12 reversals, 685 transitions before first repetition in total, at most 28 per orbit and tails of at most 47 letters.
* A second block lemma checks one and two copies and counts $2k+j\mapsto nk+mj$. Using $P_B$ as the block gives inputs of length two or three for the six old copy cases and both $BBB$ cases. All eight reach the intended stage. The checker also verifies an alternative starting at $B$, including lengths 1 through 100. The same lemma covers 38 doubling and two alternating token profiles.
* The 13 remaining signed tests involve bounded tables. Closing the two children of the three single letters gives 7 to 33 physical states per table. An orbit on sets of prefixes and a single bit certifies each exclusion. The same argument handles another seven short tables. The initial sets are the only signed witnesses supplied to Lean. The kernel computes the closure and checks every transition, comparing unordered lists by an actual permutation test. Equal integer keys alone cannot certify equality.
* For $AB,C,BAAB$ a two-input invariant on three bits supplies the upper bound. For the lower bound, three levels of positive words and deletion of five-token rotations certify an identity of length 156, yielding a pulse of length 311. The older Lean identity of 34,304 tokens and the two-lift calculation are still checked separately. The new lengths are witnesses, with no optimality claim.

A common-length lemma in S1 §2 needs just one bounded translating token. The first token length $d$ that represents every suffix gives the exact largest program minimum $2d+1$. This reduces each lower bound in S1 §12 to one missing triple at length $d-1$. Sections 12–13 of S1 give an independent criterion for V, VI and VII and sharp uniform bounds of 9, 9 and 7. Mark parities determine the exact largest price on each such table. A cycle of two physical words characterizes VII. The nine-letter bound also holds on any alphabet satisfying the common quadratic section law, even for input-dependent actions. The general recognizer still handles the smaller classes and proves termination for unrestricted rule lengths.

## Manuscript comparison

The three theorem statements, interleaving lemma and seven-space table in the article agree byte for byte. The following figures measure the indicated source ranges in UTF-8 bytes. They include displayed mathematics, headings and markup.

| Source range | v2 | v3 |
|---|---:|---:|
| Article §3 | 11,267 | 11,112 |
| Period-three exclusion including the maximum principle | 3,581 | 2,704 |
| Persistent shear | 3,336 | 3,098 |
| D1 through the original conclusion | 9,584 | 3,588 |
| D1 including the new sharpness result | 9,584 | 10,442 |
| Irreducible proof E | 19,456 | 15,397 |
| Exceptional case E §7 | 7,188 | 2,915 |

The two shorter arguments within §3 make room for the common section law and an explicit corollary. The full §3 has almost the same length. The extra argument in D1 is self-contained after its first three sections. The required calculations now run in Python alone.

## Source comparison

The following measurements cover every Lean source in `lean/ClockSpectra/` and the root `lean/ClockSpectra.lean`. Lines include comments, whitespace and data. Byte counts use the files as stored. Counts include shared lemmas, both adapters, all affected lists of witnesses, routing tests, declaration reports and the new results. No typesetting sources or build products enter these measurements.

| Group | Lines before | Lines after | Change in lines | Change in bytes |
|---|---:|---:|---:|---:|
| Structural proof | 2,816 | 2,479 | −337 | −7,380 |
| Growth, adapters and routing | 677 | 601 | −76 | −2,457 |
| Exceptional case, including positive identity | 80 | 214 | +134 | +4,904 |
| Section counts | 534 | 490 | −44 | −789 |
| Signed checks and data | 586 | 175 | −411 | −64,037 |
| Finite depth in D1 §4 | 0 | 883 | +883 | +35,004 |
| Additional results in S1 §8 | 0 | 530 | +530 | +22,837 |
| Finite criterion in S1 §9 | 94 | 831 | +737 | +32,244 |
| Prescribed periods, tree actions and shared interleaving in S1 §§10–11 | 242 | 812 | +570 | +23,473 |
| Short programs and maximal classes in S1 §§2, 12–13 | 394 | 2,039 | +1,645 | +74,076 |
| Root module and reports | 107 | 225 | +118 | +5,548 |
| 287 other unchanged modules | 33,230 | 33,230 | 0 | 0 |
| **All sources** | **38,760** | **42,509** | **+3,749** | **+123,423** |

The original development has 321 files and 1,582,797 bytes. The revision has 346 files and 1,706,220 bytes. The first five groups together save 734 lines and 69,759 bytes, counting the complete routing modules. The five groups of additional results use 4,365 more lines and 187,634 more bytes. Proof size, manuscript length and runtime are different measures. Signed tests trade a large explicit witness for kernel computation.

The next table fixes the Lean entry points instead of grouping the edits by topic. Each row counts every source it imports, directly or indirectly, just once. The rows overlap. They exclude the root file that collects imports and prints reports. The last row restores the earlier 34,304-token identity, now checked separately in `Second`. The small differences from the topic groups above include shared source files and new helpers imported by the old entry points.

| Entry points | Lines before | Lines after | Change in lines | Change in bytes |
|---|---:|---:|---:|---:|
| `Classification` | 4,145 | 3,808 | −337 | −7,396 |
| `Total` for unrestricted recognition | 37,301 | 36,108 | −1,193 | −81,088 |
| `Eraser` | 13,543 | 13,197 | −346 | −7,547 |
| `Threshold` | 5,318 | 4,981 | −337 | −7,404 |
| All original imports | 38,653 | 37,471 | −1,182 | −80,456 |
| All original imports plus `Second` | 38,653 | 37,920 | −733 | −69,705 |

## Reproduce the comparison

After `lake build ClockSpectra` at topic level, run the following from this edition.

```sh
python3 -B compare_edition.py
python3 -B compare_lean.py
python3 -B check_growth.py
python3 -B check_primitive.py
python3 -B check_periods.py
python3 -B check_counts.py
python3 -B check_trace.py
python3 -B check_maximal.py --cap 6
python3 -B check_alternating.py
python3 -B check_walks.py --lean
python3 -B check_actions.py
```

The first command compares Lean's printed types with [the pre-revision transcript](v2-statements.txt). It covers the 34 declarations in the second edition, the entries printed by its root and six supporting lemmas, with duplicates removed. It checks the revised inventory separately. To regenerate the reference independently and reproduce the size comparison, add `--previous PATH` pointing to an already-built copy of the original topic with the same toolchain. The local reference is a snapshot at the start of the revision. The script verifies the numbers in the manuscript table and, with `--previous`, in both Lean tables. The v2 edition metadata identifies the corresponding public proof revision.

A matching printed type checks the statement as rendered. It cannot by itself establish equivalence of two implementations of a function named in that statement. The second command compares the finite decisions, exact growth witnesses and all 308 signed states. The third also uses a separate permutation test. The fourth compares the local-law algorithm with the original classifier on 1,051 qualifying tables among 64,229 at cap three and checks all 12,320 instances of the four-letter forms at cap seven. The fifth tests prescribed periods by direct sweeps, computes independent lower bounds from the prefix permutations through period three, and checks all 32,768 depth-four actions against breadth-first search. Next, `check_counts.py` checks E and eight D1 examples. The constructive `check_trace.py` verifies odd products for 24,150 same-stripe tables and uses an independent permutation calculation for the upper bound. The next two commands compare all 762,482 grouped candidates at cap six with the general classifier and exercise all 4,226 alternating forms through cap ten up to renaming. The walk comparison checks both boundedness criteria on small sum systems and all 16,702 valid laws at cap three. The last command tests the common-length formula on all 198 abstract sets of generators allowed by the character argument. It checks 61,374 actions on actual tables by comparing lengths and closing all resulting programs. The unrestricted correctness claims rest on proofs in Lean and the arguments in the paper.

ChatGPT and Codex did most of the research work.
