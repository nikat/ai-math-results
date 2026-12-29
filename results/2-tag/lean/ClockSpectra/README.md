# Bounded XOR clocks in 2-tag systems

Lean 4.37.1, using only the standard library. This development accompanies the second edition of *The four-symbol threshold for bounded XOR clocks in 2-tag systems*. See the [binary correction](BinaryCorrection.md) and the [explicit second lift](SecondLift.md).

## Replay

From the directory containing `lean-toolchain` and `lakefile.toml`, run

```sh
export LEAN_NUM_THREADS=2
lake build ClockSpectra
lake env leanchecker --verbose ClockSpectra
```

The [root module](../ClockSpectra.lean) prints the axiom dependencies of the principal statements. The development uses no custom axioms, admitted proofs, native decision procedures or trusted external calculations. All names below live in `ClockSpectra`.

The root imports 320 supporting modules. Its 91 axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The [regression examples](DecisionExamples.lean) include the inverse case with rules A → ACCBC, B → BCCCCA and C → C, which has class II.

## Scope

| Article claim | Lean status | Entry points |
| --- | --- | --- |
| Seven spectra and sharp alphabet minima | Proved for all nonempty alphabets of size at most three | [classification](Classification.lean), [class_exists_iff](Minimum.lean), [Examples.sharpness_three](Examples.lean) |
| Compute the class and decide mask membership | Proved for all tables on one to three letters, with arbitrary finite productions | [Decision.classify_correct, Decision.classifyFinite_correct, Decision.named_correct, Decision.accepts_correct](Total.lean) |
| Worst-case shortest program with an eraser | Exact for every cap, with attainment | [Cost.exact_costs](Eraser.lean) |
| Four-symbol spectrum and optimum for each mask | Proved, including the example of length 25 | [Four.four_symbols](Four.lean), [Four.dyadic_iff](Dyadic.lean), [Four.lights_unique](Independence.lean), [Four.optimal25](Threshold.lean) |

## Model and classification

[Defs](Defs.lean) defines a table with arbitrary finite right-hand sides, including empty words. A sweep selects positions of one parity, starting at zero for `false`. A word realizes a mask when one bound works over **all** input histories and its parity after each history equals the corresponding bit. [Streams](Streams.lean) proves equivalence with the stream XOR specification. [Model](Model.lean) establishes closure and the factor bounds. [Interleaving](Interleaving.lean) proves the exact two-stripe length criterion and the gcd criterion for a nonzero spectrum.

For every table the theorem `classification` gives a unique label whose recurrence holds exactly on its spectrum. The quantifier in `HasClass` ranges over **all** functions from natural numbers to bits. No ultimate periodicity hypothesis is imposed. [Spaces](Spaces.lean) converts the three maximal recurrences into the seven possibilities, with duplicate-free lists of masks. The following equations hold for every index n.

| Label | Equation | Masks | Least alphabet |
| --- | --- | ---: | ---: |
| I | m(n) = 0 | 1 | 1 |
| II | m(n+1) = 0 | 2 | 1 |
| III | m(n+2) = 0 | 4 | 2 |
| IV | m(n+2) = m(n+1) | 4 | 2 |
| V | m(n+3) = 0 | 8 | 3 |
| VI | m(n+3) = m(n+2) | 8 | 3 |
| VII | m(n+3) = m(n+1) | 8 | 3 |

`at_most_eight` bounds one spectrum. `union_sixteen` lists the exact union over all three-letter tables. The named-alphabet form `classification_named` accepts an explicit bijection.

The structural proof is independent of the decision procedure. [Characters](Characters.lean) and [Third](Third.lean) reduce the possible recurrences. [Restricted](Restricted.lean), [Signature](Signature.lean), [Rigidity](Rigidity.lean) and [Primitive](Primitive.lean) exclude the primitive period-three obstruction. A [weight proof](WeightArgument.md) replaces part of the argument in the appendices. [Marks](Marks.lean), [Lower](Lower.lean), [Delay](Delay.lean), [Sandwich](Sandwich.lean), [Fourth](Fourth.lean) and [TwoMarks](TwoMarks.lean) handle the diagonal obstruction.

## Computing the class

Use [Decision.classify](Total.lean) to obtain the label of a three-letter table. `classifyFinite` covers one through three letters and `named` transports the computation along an explicit enumeration. The older [Decision.recognize](Cap3.lean) interface returns an optional label. The theorem `Decision.recognize_eq` proves it always returns the computed label. `Decision.accepts` decides membership for a [finite prefix and nonempty period](MaskInput.lean) and `accepts_correct` relates that answer to the infinite stream.

```lean
import ClockSpectra
open ClockSpectra

-- A → A, B → ABC, C → BC
#eval Decision.classify (Pump.table ([0], [0,1,2], [1,2]))  -- IV
#eval Decision.accepts (Pump.table ([0], [0,1,2], [1,2]))
  ⟨[false], [true], by decide⟩  -- true
```

### Main branches

| Input | Main result |
| --- | --- |
| Unary or binary, arbitrary lengths | [Binary.unary_correct](BinaryEven.lean) and [Binary.binary_correct](Binary.lean) |
| A ternary table with any empty rule | [Eraser.withEraser_correct](Eraser.lean), including a witness budget |
| All ternary tables at cap three | [Decision.classifyThree_correct](Cap3.lean) |
| Strongly connected ternary table | [Decision.classifyConnected_correct](Decision.lean) |
| A closed doubling letter | [NonErase.closedSingleton_correct](ClosedSingleton.lean) |
| A closed irreducible critical pair | [NonErase.closedCheck_complete](NoneraseClosed.lean) and its soundness theorem |

[Prune](Prune.lean) handles deletion, global parity, all-even tables and determinant tests. [Stages](Stages.lean) records necessary conditions after failure. The search for a cycle in the presence of a doubling letter uses [projection](Padding.lean) and a [termination proof](CycleSearch.lean). [Singleton](Singleton.lean), [Extra](Extra.lean), [OddSink](OddSink.lean), [Trace](Trace.lean), [TraceSplit](TraceSplit.lean), [EqualSplit](EqualSplit.lean) and [Mixed](Mixed.lean) cover additional nonclosed components. The [mixed-stripe proof](MixedStripes.md) divides an integer statistic and two coefficients by two until an odd coefficient forces an exclusion.

### Two exhaustive finite checks

For a residual irreducible table, [WeightList](WeightList.lean) derives the five possible unequal weight vectors. [Coverage](Coverage.lean) checks all 371 ordered candidates against the [238 representatives](Ledger.lean) up to relabeling. Every entry has an exact class proof.

| Argument | Representatives |
| --- | ---: |
| [Parity](PruneParity.lean) | 82 |
| [Growth](Pump.lean) and [growth of repeated pairs](PairPump.lean) | 88 + 6 |
| [Signed prefix actions](Lift.lean) | 15 |
| [Stationary counts and count lattices](Stationary.lean) | 18 |
| [Closed witnesses and finite exclusions](PhysicalTest.lean) | 27 |
| [Explicit second lift](SecondLift.md) and reversal | 2 |

The second lift gives a positive identity of length 34,304. Together with the identity of length five it provides a finite proof of the pulse. The proof uses no upper limit on search depth to infer an exclusion.

For cap three, any table left by the initial stages must have a rule of length three and a rule of length two. Rename those letters first. The [kernel check](Cap3CoverCheck.lean) now ranges over 27 × 9 × 39 = 9,477 tables. [Cap3Cover](Cap3Cover.lean) leaves at most 31 representatives. The [remaining lookups](Cap3Names.lean) include the [short affine](AffineThree.lean) and [radix cases](RadixThree.lean). [Cap3](Cap3.lean) proves the returned label correct for every ordering of the input letters.

### Unrestricted rule lengths

[SingletonCover](SingletonCover.lean) dispatches a rule containing two copies of its own letter. The lower pair is handled by [odd determinant exclusion](OddGeneral.lean), the [radix obstruction](RadixGeneral.lean), or the [graded source test](PeriodSource.lean) together with the earlier stages. [Decision.feeding_only](Cap3.lean) reduces the remaining inputs to a critical pair and a copying letter.

[Feeding](Feeding.lean) orders the two rows by their incidence counts. Four cases remain.

| Pair | Proof |
| --- | --- |
| One row has one self-copy, the other has none | [Trace.trace_odd](TraceOdd.lean) |
| One and four opposite copies | [Trace.Four.classify_correct](TraceFourSolve.lean) |
| Two opposite copies in each row | [DoubleLump.recognize_complete](DoubleLump.lean) |
| Each row contains both source letters once | [EqualLump](EqualLump.lean) and [EqualLink](EqualLink.lean) |

The two equal-incidence rules feed a copier, so their total number of copying letters is positive. For concentrated rows, [half_mark](EqualLumpMark.lean) proves exact halving of two signed quantities. For two separated rows of different parity, [EqualAffine.odd_complete](EqualAffine.lean) uses the [affine obstruction](EqualAffineRestriction.lean) and the [inverse theorem](EqualAffineFull.lean). In the inverse branch the argument lifts a [central element](EqualAffineCentral.lean), establishes [nilpotence](EqualAffineNilpotent.lean), and [sums the operator identities](KModuleBalance.lean) before [converting back to positive words](EqualAffineEnd.lean).

[Periodic recognition](PeriodClass.lean) uses [finite charts](PeriodTable.lean) with shifts in thirds. It computes [weighted paths](PeriodFast.lean) over reachable states, including the signed length difference of two independent identities. [Binary carries](PeriodCarry.lean) decide membership in the resulting semilinear sets. This proves termination without a search cutoff. Large positive instances can require substantial time and memory. The argument supplies no practical complexity bound.

### The binary divisibility argument

For A → A, B → BAAABA, both copies of B occur on the same stripe, yet the entire orbit of B has 26 states and maximum length 20. This rules out an earlier argument by growth. Section 4 of Recognition now uses divisibility. The [counterexample](BinaryCorrection.lean) and the [replacement proof](BinaryCorrection.md) establish the corrected argument by divisibility of identity lengths. The binary classification is unchanged.

## Exact length with an eraser

For ternary tables with a designated eraser and production cap L, let F(L) be the largest shortest initial program over realizable masks and tables. [Cost.exact_costs](Eraser.lean) proves

$$
F(0)=1,\quad F(1)=7,\quad F(2)=9,\qquad F(L)=\max(19,2L-3)\quad(L\ge 3).
$$

[Extremum](Extremum.lean) proves attainment. [SmallCaps](SmallCaps.lean) and [SmallExamples](SmallExamples.lean) give the small cases. [Nine](Nine.lean) and [Reflection](Reflection.lean) supply both large-cap lower bounds. The upper estimate uses [coupled profiles](Coupled.lean) and the triangular reduction in [Eraser](Eraser.lean), including the [one-copy](OneCopy.lean), [opposite-stripe](GeneralReflect.lean) and [same-stripe](GeneralSame.lean) cases. Renaming transports the bound to any erasing letter.

## Four letters

[Periodicity](Periodicity.lean) gives an explicit per-word bound on preperiod plus period over finite alphabets. [FourDefs](FourDefs.lean) fixes the four rules and encodes Laurent sums by integer lists. [Powers](Powers.lean) works with differences and prefix sums of bits. [FourAction](FourAction.lean) proves the token action and boundedness. [Independence](Independence.lean) gives uniqueness of supports up to permutation. [Walk](Walk.lean) proves the lower bound and an attaining walk. [Dyadic](Dyadic.lean) identifies finite supports with masks eventually periodic with a power-of-two period.

For a first bit a and suffix with distinct sites A, the minimum is a + 2|A| + 4R, where R is the width of the interval spanned by A and zero. [Four](Four.lean) proves minimality among arbitrary initial words and attainment. [Threshold](Threshold.lean) verifies the word (DDzz)⁴I⁸e for the periodic signal 1000, its exact optimum of 25, its exclusion below four symbols, infinitely many masks and unbounded eventual periods.

This development proves the mathematical statements on the domains described above. Some formal arguments replace the corresponding companion proofs. The v2 Python implementation has no formal equivalence proof.

ChatGPT and Codex did most of the research work.
