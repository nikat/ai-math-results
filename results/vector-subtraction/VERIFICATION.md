# Verification of the periodicity and boundary theorems

## Scope

[GrundyPeriodicity.lean](GrundyPeriodicity.lean) proves the two period identities for $b=4m+1$ and every $m\ge 1$. It also gives the original conjectured bounds as a corollary and proves necessary and sufficient conditions on the two lower thresholds. The natural-coordinate interface quantifies over every function satisfying the mex rule on legal moves.

The reduction in [Reduction.lean](Reduction.lean) specializes Theorem 12 of [Chakrawar](https://hexagonmath.org/pdf/2611.01142v1). The proof here uses an integer recursion with an outside marker. The window in move coordinates, the insertion argument and the finite certificates are proved in this project. The build imports only the pinned Lean distribution and local modules.

The following finite inputs are theorems in the project.

| Checked input | Proposition | Proof declaration |
|---|---|---|
| Insertion from 49 to 51 | `Expand game 49` | `Grundy.Cert.checked` |
| Both window identities | `SmallWindows` | `Grundy.Cert.finite_windows` |
| All four witness values | `SmallSharp` | `Grundy.Cert.finite_sharp` |

The file [GrundyInsertion.lean](GrundyInsertion.lean) also proves the separate gap-six counterexample. Its two game values come from the same certified boards.

## Why a generated table needs no trust

For $L=2m+1$, write $b=2L-1$, $I=i+10$ and $J=j+10$. Each row fixes $I$. Its bit number $X+dY+d^2J$ corresponds to one cell. Normally $d=b$. At $L=49$, the pitch is 101 to align the offsets with the target board at $L=51$. All theorem hypotheses still restrict offsets to $0\le X,Y<b$. No game values are inferred from the extra slots.

The elaborator in [Generate.lean](Generate.lean) computes candidate rows, encodes them as a binary tree of natural-number literals, and inserts that data into the proof. It can propose any values. Each board has a separate kernel proof of its local recurrence on the entire window.

| Value | First plane | Second plane | Legal mask |
|---|---|---|---|
| 0 | 1 | 0 | 1 |
| 1 | 0 | 1 | 1 |
| 2 | 1 | 1 | 1 |
| 3 | 0 | 0 | 1 |
| Outside, sentinel 4 | 0 | 0 | 0 |

With three options, only membership of 0, 1 and 2 matters to mex. The two planes distinguish these three membership tests. A separate legality mask distinguishes 3 from the outside marker when reading a value. The planes for the three predecessors come from the previous row and shifted copies of the current and previous rows.

- [Bits.lean](Bits.lean) and [Masks.lean](Masks.lean) prove the indexing and mask identities. [Rows.lean](Rows.lean) derives the Boolean update from mex.
- [Sound.lean](Sound.lean) proves by induction that a successful local test forces each in-domain decoded value to equal the original recursive game value. This deals explicitly with the artificial lower boundary.
- [WinCheck.lean](WinCheck.lean) and [Certified.lean](Certified.lean) prove that the packed comparisons imply the required window predicates and the four witnesses.
- [GapCheck.lean](GapCheck.lean) aligns the two board sizes. Each insertion cut assigns each of four marks to one side. For a fixed choice of sides, several cuts may give the same comparison. The checker unions their masks. [GapSound.lean](GapSound.lean) and [GapProof.lean](GapProof.lean) prove coverage of every admissible cut, including negative indices and block boundaries.
- [Bulk.lean](Bulk.lean) submits the term `Eq.refl true` with the type `batch f start count = true` to Lean for each batch. The kernel must reduce the left side to true. A proved concatenation lemma combines the batches. The final types fix the start and length, leaving no unchecked tail. The small instance checks and individual witness lookups also use kernel reduction.

The mathematical chain does not depend on the generator, its compiler, external data files or a solver as an oracle. As usual it relies on Lean's kernel, including its implementations of natural-number arithmetic and bit operations. Reported axioms of the final proofs are `propext`, `Classical.choice` and `Quot.sound`.

## What the counts mean

For each odd $3\le L\le51$ there are $b^2 w^2$ indexed cells, where $w=\max(6L+10,4L+20)$. The first 24 boards provide the window and sharpness bases. The last board participates in the insertion proof.

| Quantity | Count |
|---|---:|
| Indexed cells, including outside markers | 5,773,839,680 |
| Packed slots, including alignment padding | 5,847,033,152 |
| Legal cell representations | 5,466,798,640 |
| Distinct legal positions, counted separately per game | 5,463,342,772 |
| Comparisons for the first shift | 998,079,730 |
| Comparisons for the diagonal shift | 1,406,388,012 |
| Insertion comparisons by distinct partitions of the marks | 2,453,421,884 |

The last three rows count comparisons on those positions. They count the predicates of the mathematical checks, independently of word size. The optional [counting script](scripts/count.py) counts them without running the recurrence. It also accounts for duplicate representations. Inverting the move matrix bounds each index difference between two representations of one point by $(b-1)/(b-2)<2$. The only possible nonzero pair, up to sign, is $(1,-1)$. Counting it in that orientation removes each duplicate exactly once.

## Reproduction

Run the following from this topic directory. The toolchain is pinned in [lean-toolchain](lean-toolchain). Use a Linux host with a 64-bit Lean distribution. No network access is required after the toolchain is installed.

```sh
lake build
make check
make replay
```

The two chains of table modules limit concurrent work. The insertion comparison starts after both chains finish. Run the build, tests and replay sequentially, particularly on machines with limited RAM. The generated build directory takes about 1.4 GiB. No precompiled objects are shipped.

[Regression.lean](Regression.lean) flips one bit at a time to test detection of an invalid local update, both invalid shifts, an incorrect boundary witness and a failed insertion. None of the negative tests is a premise of the main theorems.

[Replay.lean](Replay.lean) uses the Lean 4.19.0 distribution's `Lean.Environment.replay` API. It collects the dependencies of the unconditional results in a separate process, rejects new axioms and unsafe or partial dependencies, and checks those declarations again in an environment initialized only with Init and Std. It requires all 25 board proofs and the insertion comparison to be present. The tree generator and its elaborator are outside the proof dependency closure.
