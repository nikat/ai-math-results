# Verification of sharp periodicity in vector subtraction games

## Scope

[GrundyPeriodicity.lean](GrundyPeriodicity.lean) proves both sharp translations in $T(2,4m+1)$ for every $m\ge1$. Its main new declaration, `Grundy.diagonal_thresholds`, gives a necessary and sufficient condition for the diagonal identity on **every** band $x\ge X_0$, $0\le y-x\le D$, with arbitrary natural $X_0,D$. The quantity $D$ is the largest allowed difference, so the band contains $D+1$ integer differences.

[Bands.lean](Bands.lean) defines `diagonalStart` with natural-number subtraction. It uses $k=(D-1)/(4m-1)$ and $n=(k-1)/(4m)$ with truncated subtraction and integer division. At $D=0$ or $1\le D\le4m-1$ both quotients vanish. For $k>0$, the remainder $a=k-4mn$ lies between 1 and $4m$ inclusive. This convention puts the endpoint $k=4m$ in the first period. The separate arithmetic theorem `diagonalStart_period` requires $D>0$.

The natural statements apply to every function satisfying `IsSG` on legal moves. [NatGame.lean](NatGame.lean) proves existence and uniqueness using the explicit integer recursion from [Game.lean](Game.lean). Only the integer interface extends the values by 4 outside the quadrant.

## Reproduction

Use the pinned [Lean 4.19.0](lean-toolchain) distribution on a 64-bit host and Python 3.10 or later. There are no external Lake dependencies. From the topic directory run

```sh
make check
make replay
```

`make check` starts with `lake build`. The two chains of board modules limit concurrent work. The insertion check runs after both finish. A fresh build here took about 644 MiB in the build directory. Run the build and replay sequentially. No precompiled objects or external data files are needed.

[Example.lean](Example.lean) checks applications of the general theorems, including the exact threshold 31 for $b=5$ and $D=16$. [Regression.lean](Regression.lean) tests nine corruptions covering the recurrence, both shifts, all three diagonal radii, two suppressed failures, a sharpness value and an insertion. The examples and negative controls supply no inputs to the proof.

## Two boundary tests

Use $L=2m+1$ and $b=2L-1$. In the square $-10\le i,j\le6L$ each record represents $(X,Y)+i(2,b)+j(b,2)$ for $0\le X,Y<b$. The moves decrement one or both indices. [Global.lean](Global.lean) proves `two_edges` for every $L\ge3$ assuming only the two tests, with no failure hypotheses.

| Comparison | Test domain |
|---|---|
| Slanted, adding $(2L,2)$ to the indices | Legal records with $y-x\ge2$, $i\le4L$, and either $j\le0$ or $i-j\le2$ |
| Diagonal, adding $2L+2$ to each index | $0\le j\le4$ and $0\le i-j<R(j)$, where $R(0)=2$, $R(1)=L$ and $R(j)=2L$ for $j\ge2$ |

The induction uses the sum of the two indices at the translated record. The diagonal comparison goes first at each rank. It includes the auxiliary case $i-j=2L$, $j\ge5$. This permits the slanted comparison at the same rank. A saturation bound handles the physical wall $x<b+2$.

For sharpness `Window` also requires the diagonal comparison to fail at offsets $b-1,2$ on rows $j=0,\ 2\le i<L$ and $j=1,\ L+1\le i\le2L$. The theorem `first_failure` converts these records into a failure immediately below every positive threshold of the first period. The lemma `carry_iff` transports both successes and failures by the slanted shift. `band_steps` gives the full sequence, and `diagonal_spec` chooses the step containing each width.

The three-strip theorem from the first edition is retained in [Reduction.lean](Reduction.lean). The new proof uses the elementary definitions and symmetry there. Replay disallows `Grundy.reduceD` as a dependency.

## Contraction and transfer between sizes

The four marks of a record are $L-\lfloor X/2\rfloor$, $L-\lfloor Y/2\rfloor$ and the two index residues modulo $L$. Negative indices have mark zero and retain their signed values. The endpoint $6L$ belongs to block six with residue zero. A cut is eligible when the open interval between its endpoints contains no mark.

[Insertion.lean](Insertion.lean) proves `contraction_of_base` for a score satisfying the local mex and outside rules and the insertion comparison at 41. A single strong induction uses $L+(i+10)+(j+10)$ on the larger record. A contraction and each predecessor strictly decrease this rank. [GrundyInsertion.lean](GrundyInsertion.lean) instantiates this theorem with the game and discharges the finite hypothesis. Every free interval of length nine contracts by two for odd $L\ge43$, and insertion is valid at length seven for odd starting sizes at least 41. The pair in `gap_six_all` proves the two shorter lengths fail at every corresponding size.

| Obligation | Lean declarations in the Grundy namespace |
|---|---|
| Keep the offsets and index bounds and invert the operations | `Axis.lift_ok`, `Axis.lift_gap`, `Axis.drop_ok` |
| Preserve legality and the outside marker 4 | `legal_lift`, `game_law` |
| Compare all predecessors at smaller rank | `legal.predecessors`, `Axis.prev_drop` |
| Find a cut for the predecessors among 35 candidates | `find_cut`, `reserve_window` |
| Compare both orders of deletion or identify coincident effects | `Axis.two_drops`, `Axis.same_drop`, `rank_drop` |
| Find a common cut for both sides of a test among 29 candidates | `near_residues`, `gap_for_all` |
| Carry both tests and their failures to every odd size | `transfer`, `witness_step`, `all_windows`, `all_witnesses` |

For the first search each offset mark blocks eight integers and each residue blocks nine, leaving a cut among $0,\ldots,34$. For the second search one residue is at most four or the residues are within two. Avoiding the two offset intervals and an interval for the larger residue excludes at most $8+8+12$ of the integers from 6 through 34. This gives space for both indices to advance by two, including a wrap.

## Finite certificates

| Checked input | Proposition | Proof declaration |
|---|---|---|
| Insertion from 41 to 43 | `Expand game 41` | `Grundy.Cert.checked` |
| Both boundary tests and all step failures | `SmallWindows` | `Grundy.Cert.finite_windows` |
| Four individual threshold values | `SmallSharp` | `Grundy.Cert.finite_sharp` |
| Shorter gap failure at 41 | Two values 3 and 2 | `Grundy.gap_six_base` |

Set $I=i+10$ and $J=j+10$. Each row fixes $I$. Its bit number $X+dY+d^2J$ is one cell. Normally $d=b$. At $L=41$, the pitch is 85 to align the offsets with the target board at $L=43$. All theorem hypotheses still restrict offsets to $0\le X,Y<b$.

The elaborator in [Generate.lean](Generate.lean) proposes rows as a binary tree of natural-number literals. The kernel verifies the local rule independently over the whole square.

| Value | First plane | Second plane | Legal mask |
|---|---|---|---|
| 0 | 1 | 0 | 1 |
| 1 | 0 | 1 | 1 |
| 2 | 1 | 1 | 1 |
| 3 | 0 | 0 | 1 |
| Outside, sentinel 4 | 0 | 0 | 0 |

Only membership of 0, 1 and 2 among the three options matters to mex. The legality mask distinguishes 3 from the outside marker when reading a value. The previous row and shifted copies of the current and previous rows supply all three predecessors.

- [Bits.lean](Bits.lean), [Masks.lean](Masks.lean) and [Rows.lean](Rows.lean) establish the mask and mex identities.
- [Sound.lean](Sound.lean) proves that a successful local check forces every decoded value to equal the original recursive game value.
- [WinCheck.lean](WinCheck.lean) and [Certified.lean](Certified.lean) prove that the packed checks imply both boundary tests, the failures at each step and the four individual values.
- [GapCheck.lean](GapCheck.lean) aligns the two board sizes. It unions the masks of all cuts that assign the four marks to the same sides. [GapSound.lean](GapSound.lean) and [GapProof.lean](GapProof.lean) prove coverage of every admissible cut.
- [Bulk.lean](Bulk.lean) submits `Eq.refl true` at the type `batch f start count = true` for each batch. The kernel must reduce the left side to true. A concatenation lemma fixes the total range. Individual witness lookups also use kernel reduction.

## Counts and independent computation

`make quick` runs [scripts/count.py](scripts/count.py) without evaluating the game. Each odd $3\le L\le43$ contributes $b^2(6L+11)^2$ indexed cells. Only the first 20 boards supply boundary tests and threshold values. The final board participates in insertion and the gap counterexample.

| Quantity | Count |
|---|---:|
| Indexed cells including outside markers | 2,550,147,509 |
| Packed slots including alignment padding | 2,594,004,045 |
| Legal cell representations | 2,392,374,929 |
| Distinct legal positions counted separately per game | 2,390,248,801 |
| Slanted comparisons | 33,129,840 |
| Diagonal comparisons required to match | 10,631,360 |
| Diagonal comparisons required to differ | 840 |
| Insertion comparisons by distinct partitions of the marks | 1,084,031,709 |

Inverting the move matrix bounds the absolute index differences between two representations of one point by $(b-1)/(b-2)<2$. The only possible nonzero pair up to sign is $(1,-1)$. Counting it in that orientation removes each duplicate once.

[scripts/contraction.py](scripts/contraction.py) computes the recurrence afresh for both sizes in each comparison. It enumerates eligible cuts on the larger board and merges those giving the same effect. The count must agree with an independent forward count by the largest mark on the left.

| Larger to smaller board | Distinct contractions of indexed records | Of which outside |
|---|---:|---:|
| $43\to41$ | 1,084,031,709 | 55,380,696 |
| $45\to43$ | 1,353,660,029 | 65,567,608 |

[scripts/bands.py](scripts/bands.py) uses the original physical moves on an ordinary array. It compares the formula with the observed last failure over $0\le x\le4p+b+2$ for all caps from zero through $3W+2s+1$ in each of the six games $b=5,9,13,17,21,25$. This checks 4,284 finite bands. None of the Python results are used by Lean.

## Replay and trust

[Replay.lean](Replay.lean) checks nine conclusions individually for a path through contraction, its inverse and the certified base. It also requires all five periodicity conclusions to depend on the two boundary tests. It rejects the previous three-strip reduction, the earlier double induction, placeholders, native Boolean reduction, unsafe or partial declarations, new axioms and the table generator.

The script replays the combined dependencies in a fresh environment over Init and Std with `Lean.Environment.replay`. It checks that all 21 board proofs, the complete insertion comparison and the final statements are present. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The trust boundary includes the kernel implementations of natural-number arithmetic and bit operations.
