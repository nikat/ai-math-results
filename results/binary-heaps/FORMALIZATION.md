# Formalization of the adaptive construction

Both main theorems of the second edition are proved without premises in [AdaptiveRate](HeapBounds/AdaptiveRate.lean). The comparison model allows one deterministic program per size. Every comparison on a run counts. There is no bound on the resources needed to generate the trees.

## Finite certificates and the sharper coefficient

- `finite_certificate_v2` identifies the optimum with a true limit. The [cut and replication argument](HeapBounds/Replication.lean) gives the elementary bound on all sizes. [PackBound](HeapBounds/PackBound.lean) reduces the correction by grouping copies, sorting the cut keys and placing dominated heaps below a perfect tree in preorder. [SiftRate](HeapBounds/SiftRate.lean) replaces the coarser perfect-size allowance $2(k+1)$ of [Main](HeapBounds/Main.lean) by $k+\lceil\log_2(k+1)\rceil+2$. The height is the number of levels.
- `adaptive_v2` uses the same concrete coefficient as the earlier existence proof. [ShortGrid](HeapBounds/ShortGrid.lean) bounds the missing first moment of the word length, then the loss of the four retained groups. The resulting enclosure gives the slope 1.518976305915 on every size. The historical interval and declarations below remain valid.
- [Bias](HeapBounds/Bias.lean) bounds the bias and the second moment of the normalized frequencies. At perfect sizes [PerfectCost](HeapBounds/PerfectCost.lean) gives a saving of the edge height up to a bounded error. In [SiftAll](HeapBounds/SiftAll.lean) these savings pay for the child comparisons on the incomplete path. The extra cost per level is bounded by a constant plus the number of bits in the height.
- The [two-height estimate](HeapBounds/TwoHeights.lean) bounds the error of an extrapolation of two successive exact sums. Numerical evaluation of that extrapolation is separate. The [digital correction](HeapBounds/ShapeCost.lean) has sharp bounds in Lean. Applying the full digital formula to actual heaps with one common population on unequal sides requires the additional paper argument.

## Reading the Lean statements

- `HeapBounds.adaptive_heaps` is the conclusion of `from_lower` with no premises. The witness has a limiting mean per key in [1.518976305912613, 1.518976305944523]. The optimal limsup is at most that limit. A separate construction achieves 1.518977 n + O(1). The lower endpoint applies only to the exhibited family.
- `HeapBounds.adaptive_coefficient` names the limit as `Truncation.Concrete.coefficient`. The proof fixes orders on four finite state alphabets using equivalences with initial segments of the natural numbers.
- [NumericalLimit](HeapBounds/NumericalLimit.lean) proves the independent numerical enclosure for the specified kernels. Its conditional `from_run` and the earlier `from_lower` remain useful interfaces. The final proof uses [PairingLimit](HeapBounds/PairingLimit.lean) to derive the same conclusion from the eight charges directly. It does not require a `LowerRun` argument.

### How the program and the numerical calculation meet

[PairingConcrete](HeapBounds/PairingConcrete.lean) defines the three policies, their physical inputs and the inventories for the next pass. [PairingReach](HeapBounds/PairingReach.lean) proves that the inputs carry the required residual forest and have the right sizes. [PairingPropagation](HeapBounds/PairingPropagation.lean) conditions on all earlier outputs. This establishes the law of each batch even though the preceding history determines the pairs.

[PairingAchieved](HeapBounds/PairingAchieved.lean) supplies both population updates and identifies the three-pass premium on the original permutations. [NavLaunch](HeapBounds/NavLaunch.lean) constructs the complete comparison program, including all deferred merges, and establishes its exact mean in terms of that premium. [PairingSpent](HeapBounds/PairingSpent.lean) proves `ConcreteRun.spent` for the identical plans, closing the last of the three premises of [from_passes](HeapBounds/PairingFinal.lean). [PairingLimit](HeapBounds/PairingLimit.lean) then proves that the actual normalized means converge to the series value. [Spine](HeapBounds/Spine.lean) extends the family to all sizes.

**Scope.** The Lean witness uses deterministic product quotas at all three upper passes. The second edition uses these quotas. The sorted pairing procedure in the first edition and its Python implementation are separate. The Lean theorem proves the existence statement with the displayed interval by its own verified construction.

[PairingRates](HeapBounds/PairingRates.lean) verifies the six coefficients for formation and first visits under the three supply laws. [PairingProgramme](HeapBounds/PairingProgramme.lean) proves the first supply law and combines all six prices, including the height-six acceptance factor. [PairingCriterion](HeapBounds/PairingCriterion.lean) takes limits of the individual bills. The proof bypasses intermediate ledgers and needs no outgoing population law after the 511-key pass.

[PhysicalStart](HeapBounds/PhysicalStart.lean) supplies the full history of the 63-key session. [PhysicalLaunch](HeapBounds/PhysicalLaunch.lean) attaches any correctly priced continuation to a comparison program on the original input. In [PhysicalAudit](HeapBounds/PhysicalAudit.lean) a test for one specified permutation proves the reverse inclusion for the posterior support. This auxiliary test is used only in the proof.

[SortingTotal](HeapBounds/SortingTotal.lean) defines the pairing on every list, including histories never reached. [SortingCount5](HeapBounds/SortingCount5.lean) proves its input counts at the first pass. [PairingExpense](HeapBounds/PairingExpense.lean) and [PairingObserve](HeapBounds/PairingObserve.lean) give the exact correction and the conditional expected counts of all three outgoing roles for a valid pass. [SortingUpdate](HeapBounds/SortingUpdate.lean) turns a conditional product law into a bounded orthogonal error. [NavRule](HeapBounds/NavRule.lean) implements a pass with its future price specified on a list of marks.

### The exact number in the price model

Write S(n) for `kernels.series.sum n`. [CoefficientError](HeapBounds/CoefficientError.lean) defines the coefficient as its limit and proves

    ρ = S(0) + ∑_{n ≥ 0} (S(n+1) − S(n)).

The series converges absolutely. For every n ≥ 50 the full sum has error at most (n + 168) / 2^n. This tail bound does not include deleting words or rounding finite tables. The separate enclosure theorem includes those errors. A compatible run must approach this same number by `ledger_limit`.

### From finite programs to the price model

[RoutedSchedule](HeapBounds/RoutedSchedule.lean) constructs `LowerRun` from a common family of programs and ledgers, their inventory steps and formation charges, and eight finite bill identities with forecasts. [RoutedGuard](HeapBounds/RoutedGuard.lean) proves that all six upper corrections split into a sum of two one-child prices. This remains true after arbitrarily many ordinary ancestors. Joint independence of sorted neighbors is unnecessary. [RoutedAverage](HeapBounds/RoutedAverage.lean) proves the uniform bound in height and commutes finite averaging with routing.

[PartnerRecord](HeapBounds/PartnerRecord.lean) transfers disjoint 31-key sessions and a census to a record of normalized labels and charges. [SortingFinal](HeapBounds/SortingFinal.lean) turns such a record, event data and selection batches into population steps and proves the formation charge rule from an observation. [UpperDriver](HeapBounds/UpperDriver.lean) lifts a correct comparison driver through a level with no pending child states. [UpperChoice](HeapBounds/UpperChoice.lean) verifies formation with either comparison order. Applying these reduction theorems requires constructing compatible runs and their observations.

### Fixed tests and physical inventories

[RoutedProjection](HeapBounds/RoutedProjection.lean) gives a finite elimination argument. Suppose a table of empirical weights gives the predicted average for a family of functions, with convergence in mean absolute deviation. The table can be replaced by signed weights with a forecast at every coordinate, preserving every successful test exactly on each input. [RoutedWords](HeapBounds/RoutedWords.lean) shows that fixed-word tests propagate through all numbers of ordinary ancestors. [RoutedFixed](HeapBounds/RoutedFixed.lean) consequently needs only these tests for the eight terms. The new coefficients need not count actual blocks.

[PartnerBuild](HeapBounds/PartnerBuild.lean) supplies an actual disjoint 31-key schedule, its exact number of blocks, its forecast for the build cost and the law of its normalized labels in any fixed order of the finite alphabet. [SortingCalendar](HeapBounds/SortingCalendar.lean) assigns the observed blocks to slots for 63-key merges. It accounts for leftover pairs explicitly. [SortingDraw](HeapBounds/SortingDraw.lean) checks invariance under the allowed changes of child order when deciding a first visit.

[UpperConcrete](HeapBounds/UpperConcrete.lean) constructs the comparison drivers and verifies their local expected prices for all eight levels from 3 to 511 keys. [UpperOutput](HeapBounds/UpperOutput.lean) proves the terminal heap and completion price for a labeled block under its forest condition. These are local specifications. The construction above supplies these conditions and composes the programs.

### Arbitrary ordinary heights and a variant for pairing

[NavFlat](HeapBounds/NavFlat.lean) gives a correct comparison program for a forest of 2^d equal groups and 2^d − 1 fresh roots, under the indicated forest law. It joins the groups, completes every remaining block and gives the exact sum of shifted continuation prices and fixed navigation costs. [NavFixed](HeapBounds/NavFixed.lean) proves the identity with `fixed` for every height. The proof tracks the length and last letter of the incoming word.

[PhysicalRows](HeapBounds/PhysicalRows.lean) recovers the scheduled 31-key marks from physical groups. [SortingTrace](HeapBounds/SortingTrace.lean) proves the law of the 63-key rows from local conditional observations. This step alone does not supply the observations.

[PairingPlan](HeapBounds/PairingPlan.lean) implements a variant of the upper schedule for the existence proof. It uses the product quotas in all three active pools. The manuscript specifies sorted matching in some of them. The variant uses deterministic proportional cuts, a triangular table in each ordinary pool and ordinary merges on all leftovers. Every physical input is assigned once. [PairingPrice](HeapBounds/PairingPrice.lean) proves the bill identity for the three active pools. [PairingFive](HeapBounds/PairingFive.lean) gives the input laws at the 63-key boundary from the normalized 63-key histogram. The later transitions and their realization give the coefficient identity in `ConcreteRun.exact_limit`.

### Local history and repeated selection

[PhysicalReverse](HeapBounds/PhysicalReverse.lean) proves the reverse implications from the resulting local order to the comparison logs in the two 31-key branches. [SortingMerger](HeapBounds/SortingMerger.lean) verifies the guarded and ordinary physical 63-key merges. [SortingProbe](HeapBounds/SortingProbe.lean) extracts mark probabilities by comparing continuation programs on a fixed forest. [SortingReserve](HeapBounds/SortingReserve.lean) weights the first-visit decision conditionally, so an unused flag does not require performing the decision comparisons. [SortingTariff](HeapBounds/SortingTariff.lean) gives an unconditional formation price forecast for the predictable tariff.

[PairingStage](HeapBounds/PairingStage.lean) derives the predicted prices of the left, right, continuing and reserved classes for a single pass from the input histogram laws. The observed prices are invariant under normalization, including swapped plain children. [NavShelf](HeapBounds/NavShelf.lean) carries active, waiting and retired groups through arbitrary subsequent ordinary merges. [SortingOutput](HeapBounds/SortingOutput.lean) and [PairingFamily](HeapBounds/PairingFamily.lean) turn these predictions into simultaneous updates on the original ranks.

### The 63-key boundary on the original random inputs

[PhysicalSupport](HeapBounds/PhysicalSupport.lean) identifies the fibre of the entire list of 31-key rows with the ranks satisfying the residual forest. [PhysicalPartition](HeapBounds/PhysicalPartition.lean) proves that all original labels occur exactly once. [SortingConditional](HeapBounds/SortingConditional.lean) conditions a slot on earlier observations. [SortingActual](HeapBounds/SortingActual.lean) now supplies the normalized 63-key law and `Routed.Initial base63 first63` for the concrete session, for any fixed linear order of the 31-key states. In particular these forecasts no longer have a local-law hypothesis.

[PairingChain](HeapBounds/PairingChain.lean) gives the successive laws for 127 and 255 key inputs from per-label updates. [PairingHigh](HeapBounds/PairingHigh.lean) proves the high-letter event required at the final pass. [NavReserve](HeapBounds/NavReserve.lean) accounts for the flag at height five, including expiry without a visit. They enter a single program through [NavLaunch](HeapBounds/NavLaunch.lean).

## Reduction of the finite price calculations

[HighExact](HeapBounds/HighExact.lean) proves an affine price for every positive number of high visits. [HighSteady](HeapBounds/HighSteady.lean) establishes the corresponding identity within any word. The proof uses stability of the full output, so the suffix may examine the entire state. [AdaptiveReduced](HeapBounds/AdaptiveReduced.lean) supplies every retained high-only adaptive and control price.

[PairLaw](HeapBounds/PairLaw.lean) and [PairAdaptive](HeapBounds/PairAdaptive.lean) move the two child integrations inside a sum of separable functions. Conditional independence is used only within the specified component of a mixture. [EdgeSubset](HeapBounds/EdgeSubset.lean) reduces 582 endpoints to 178 distinct triples of source, word and price, then to 97 checks. [Mixed](HeapBounds/Mixed.lean) proves equivalence with 213 ordinary, 173 paired adaptive and 97 source-specific rows. The proof of equivalence does not evaluate the remaining rows.

### Erasing an internal run

[Erase.remove](HeapBounds/EraseLaw.lean) proves for any initial distribution and words a and b that

    P(a H^k L b) = P(a L b) + k (P(a H H) − P(a H)).

The proof combines the conditional fee and the price of the continuation before comparing the means. It covers the guarded branch, pending states and settlement at 63 keys. [ReduceShortProof](HeapBounds/ReduceShortProof.lean) propagates this identity in both price columns. [OpenEndpoints](HeapBounds/OpenEndpoints.lean) covers a single low visit surrounded by high visits. [EdgeDerived](HeapBounds/EdgeDerived.lean) supplies the dependent sources. [Terminal.iff_checks](HeapBounds/Terminal.lean) proves equivalence of the original endpoint tests with 106 scalar values.

### An alternative proof using one-child moments

[from_moments](HeapBounds/MomentTests.lean) uses the same construction. [OrdinaryAll](HeapBounds/OrdinaryAll.lean) and [SerialAll](HeapBounds/SerialAll.lean) certify the integer arithmetic for all long ordinary and paired rows, including the auxiliary adaptive row of weight zero. [OrdinaryIdentity](HeapBounds/OrdinaryIdentity.lean) removes the part of the first call already charged to the join. The two input tables contain nine observations at each of nine ages for three ordinary and four adaptive measures. The downstream tests do not by themselves prove that the tables represent those measures. The subsequent proofs supply all the table identities and the single-source values.

### Building the tables

[SmallAges.sound](HeapBounds/SmallAges.lean) verifies 34,560 entries for fifteen-key states. Each of 240 indices has sixteen observations at ages zero through eight. The proof recovers each digit from the packed recurrence with a bound that rules out carries. [HistLaw](HeapBounds/HistLaw.lean) identifies the seven weighted lists of thirty-one-key states. [RollPrepared](HeapBounds/RollPrepared.lean) checks the fourteen sparse lists obtained from those inputs. [FirstComplete](HeapBounds/FirstComplete.lean) computes the initial measurements and the guard charges. [RollComplete](HeapBounds/RollComplete.lean) certifies 441 observations for seven groups at nine positive ages. [RollMatch](HeapBounds/RollMatch.lean) reconstructs the two tables including the deferred charges and checks 567 integer equalities. [FromSources](HeapBounds/FromSources.lean) supplies both moment hypotheses without additional assumptions.

[EdgePrices](HeapBounds/EdgePrices.lean) gives a test for the last 50 prices. Three unexposed sources may use dependent joint moments. Five exposed sources need only one-coordinate expectations. [SourceProd](HeapBounds/SourceProd.lean) expresses the moments as weighted products within the two formation components. [DirectedValid](HeapBounds/DirectedValid.lean) supplies the directed case.

[ScoreRoll](HeapBounds/ScoreRoll.lean) proves all 1,188 observations of the four marginal score distributions for ages zero through two. [FreeCheck](HeapBounds/FreeCheck.lean) checks the thirty prices from the three unexposed sources. [FaceAll](HeapBounds/FaceAll.lean) certifies 880 focused entries including the bin for scores of ten or more, which is evaluated on the original weighted population. [EdgeTwenty](HeapBounds/EdgeTwenty.lean) accounts for the final twenty prices. [NumericalLimit](HeapBounds/NumericalLimit.lean) combines them with the previously checked tables, the signed expansions and the routing and rounding proofs.

## Two checks on the interpretation of states

The delayed rule when entering a deferred child at Q starts at **parent edge height four**. Its child has size 2^h − 1 at parent height h. [delayAtQ_height](HeapBounds/VisitLevels.lean) establishes the threshold 15 on that child size. Earlier Lean revisions used 7, so their Q transitions at fifteen keys cannot be used as a certificate of the manuscript rule. The manuscript and the numerical calculation already used height four. [Cutoff.fees](HeapBounds/Cutoff.lean) and [the regression test](checks/pending_cutoff.py) compare high, low and completion prices for the same fifteen-key example. Testing completion alone misses the discrepancy.

A separate issue concerns the order in which siblings are stored. [code13_counterexample](HeapBounds/HeldOrderMarks.lean) gives a reachable selected 2/2 merge with a code-13 partner where literal equality of oriented output laws fails. The physical orientation of a pair with unknown winner is observable to an arbitrary test. [SwapLaw](HeapBounds/SwapLaw.lean) propagates a relation allowing such exchanges through the kernels. [StoredLaw](HeapBounds/StoredLaw.lean) treats class observations and reduces equality for invariant continuations to a posterior calculation at the cut. The counterexample rules out the stronger proof strategy. It does not exhibit a difference in comparison counts.

[HeldSelected](HeapBounds/HeldSelected.lean) proves the required agreement for a selected 2/2 pair. On each reached, prepared transcript, the conditional expected fee agrees exactly and both output laws give the same expectation for every continuation invariant under the specified exchanges. [PartnerLaw](HeapBounds/PartnerLaw.lean) treats the prepared partner. [HeldLower](HeapBounds/HeldLower.lean) treats the lower held case. [PartnerPrices](HeapBounds/PartnerPrices.lean) supplies the ordinary case. [PartnerWeights](HeapBounds/PartnerWeights.lean) proves weighted identities for a fixed embedding into the ambient ranks. [PartnerWeighted](HeapBounds/PartnerWeighted.lean) handles stability of the exterior information in the matching pass.

## Comparison histories and the lower layers

- [Shuffle](HeapBounds/Shuffle.lean) proves the split of linear extensions after a comparison prefix with separated sides. It gives the probability of a root win and the conditional mean after removing that winner. Further comparisons between unfinished groups require checking which separation and conditioning properties still hold.
- [Program](HeapBounds/Program.lean) constructs a valid seven-key comparison program with 35,760 tests summed over 5,040 input orders. Its mean is 149/21. [LowerQuota](HeapBounds/LowerQuota.lean) derives disjoint-block decorrelation, the limiting pair quotas and the held fraction. The early saving calculation depends on the corresponding interleaving model.
- [Census](HeapBounds/Census.lean) gives a stable allocation using actual array indices. At most four pairs cross run boundaries. At normalization by the number of 31-key groups the error is at most 128 divided by 2^k. [Allocation](HeapBounds/Allocation.lean) shows that resampling a selected pair while preserving its two kinds leaves the other selected observations unchanged.
- [Sites](HeapBounds/Sites.lean) and [LocalOrder](HeapBounds/LocalOrder.lean) identify the fifteen positions and show that their observations use only the fifteen local ranks. [LocalAverage](HeapBounds/LocalAverage.lean) and [Resampling](HeapBounds/Resampling.lean) lift an identity on these ranks through adaptive selection. [Counts](HeapBounds/Counts.lean) reduces the identity to 1,024 integer tests.
- [Winner](HeapBounds/Winner.lean) checks the winning directions and leaf rank sums for every ordered mark on the seven-key inputs. [Grouped](HeapBounds/Grouped.lean) checks all 1,024 **grouped** integer identities by kernel reduction. [Cardinalities](HeapBounds/Cardinalities.lean) proves that the expected counts follow from the observed counts. [Deal](HeapBounds/Deal.lean) now constructs the bijection with permutations of fifteen ranks. [Outcome](HeapBounds/Outcome.lean) proves preservation of the actual marks and comparison path. [Position](HeapBounds/Position.lean) determines the mean placement of each rank by rotating gaps. [Inserts](HeapBounds/Inserts.lean) counts the possible free ranks in each case, and [Profile](HeapBounds/Profile.lean) sums over the two sevens. Consequently [FifteenProof](HeapBounds/FifteenProof.lean) proves `cardinalities`, `fresh` and `actual_matching` without additional assumptions. [FifteenReplay](checks/FifteenReplay.lean) verifies the grouped calculation by enumerating placements. Its 480 positive classes have total multiplicity 1,307,674,368,000.
- [ReadyFees](HeapBounds/ReadyFees.lean) and [Initial](HeapBounds/Initial.lean) derive the comparison charge and ready inventory on the same ambient permutations. The expected charge per eventual 31-key group tends to 304/9 before the held groups are matched. This includes 214/63 for the nonheld fifteen-key fills after their root comparisons. The result applies to every real price function of a ready code.
- [Guard](HeapBounds/Guard.lean) derives signed marginal prices from the specified local transitions. [Regroup](HeapBounds/Regroup.lean) treats accounting conditional on histories. [Schedule](HeapBounds/Schedule.lean) and [Replacement](HeapBounds/Replacement.lean) derive frequency and mean-price limits from local population hypotheses.

## From ready fifteens to the four populations

There are two separate questions here. What do the price formulas give when applied to the actual inventory of ready fifteens? Do the later comparisons, conditional on everything already observed, realize those prices? The local calculations below and the composition above answer both questions.

[Partners](HeapBounds/Partners.lean) accounts for the greedy bookings and the alignment of the sorted residual pairs. Every held block has a partner. The fraction of ordinary pairs outside the two principal classes tends to zero. The proof allows an arbitrary uniformly bounded charge for each such pair.

[EarlyLaw](HeapBounds/EarlyLaw.lean) counts interleavings of the held block, its partner and the free key. [HeldOrder](HeapBounds/HeldOrder.lean) proves that a comparison history satisfying the stated separation, untouched-key and maximum conditions has the required support. On such histories the mean saving is 1/58. [EarlyProgram](HeapBounds/EarlyProgram.lean) implements the reordered comparisons, proves pointwise output equality and transfers admissibility. It also proves equality of the fibres of complete transcripts under the two programs, even with continuations. [EarlyAmbient](HeapBounds/EarlyAmbient.lean) transfers the saving to a separated cut with the specified projection of local orders. [MarkedBuild](HeapBounds/MarkedBuild.lean) and [MarkedReady](HeapBounds/MarkedReady.lean) retain the actual labels and marks of the two kinds of input. [HeldProgram](HeapBounds/HeldProgram.lean) derives the two maxima, the untouched keys and separation at the local cut. [HeldVisit](HeapBounds/HeldVisit.lean) implements the branches including the skipped inspection, delayed triples, guarded returns and final insertion. [HeldCut](HeapBounds/HeldCut.lean) partitions by the complete build transcript and derives the expected saving for any selection rule on the staged marks.

[HeldSites](HeapBounds/HeldSites.lean) constructs an injection of 31 labels for any reserved and ordinary allocation rows with a fresh key. It proves the ordinary row's actual code and cost, the held marks on the compressed assignment and the conditional saving of 1/58 on that local transcript. A proof for the global matching pass must account for all other comparisons in its observed history. [SevenPrices](HeapBounds/SevenPrices.lean) evaluates the two visit prices on the original seven-key orders with both settings of the delay flag.

[Deferred](HeapBounds/Deferred.lean) through [HeldFill](HeapBounds/HeldFill.lean) establish an admissible 31-key comparison program on each inventory with the required labels. [HeldTrace](HeapBounds/HeldTrace.lean) bounds the two insertions by 16 comparisons. [HeldEncoding](HeapBounds/HeldEncoding.lean) splits the actual total at the marked build and includes exactly one comparison per outstanding deferred triple in the final price. [HeldJoint](HeapBounds/HeldJoint.lean) proves equality of the full marked endpoint and the 1/58 saving on reachable build histories. The scheduled comparisons use the invariant tests described above.

[GuardLaw](HeapBounds/GuardLaw.lean) identifies the local changes by inserting a fresh key at every rank and averaging over a split history. [GuardPrice](HeapBounds/GuardPrice.lean) specializes these calculations to the selected prefixes. In the second guard branch the open side is on the right. Its open low price is (31L−H)/30 and its open high price is H−1. The result requires the relevant history splits and exposed second keys.

[Prices31](HeapBounds/Prices31.lean), [Ordinary63](HeapBounds/Ordinary63.lean) and [Top63](HeapBounds/Top63.lean) derive the rational formation prices. [Frontier](HeapBounds/Frontier.lean) proves convergence in mean for the corresponding predictions on the actual lower inventories. The stricter left supply implies that omitting any subset of a right subclass, up to the number of unused right blocks, has vanishing effect on the normalized price.

| Prediction | Limit |
| --- | --- |
| Formation per 31-key block | 8679843293 / 212388750 |
| Left and right fractions at 31 | 64 / 9765 and 2 / 315 |
| Formation per 63-key block | 10169638651601 / 116601423750 |
| X, score at most eight | 2176245913784 / 141846978515625 |
| Y, prefix DDDD | 379 / 29295 |
| Z, score nine | 15877277258732 / 1390100389453125 |
| T, unreserved U | 198292 / 205065 |

[Probe](HeapBounds/Probe.lean) gives Y and T using the two high-visit prefix tests. [Score](HeapBounds/Score.lean) evaluates two generating functions for the residual children before and after a low visit. Each has its original weight per 31-key block. Infinite scores are excluded. [Coefficient](HeapBounds/Coefficient.lean) and [Collect](HeapBounds/Collect.lean) transfer each coefficient through the linear matching price. [QuotaSum](HeapBounds/QuotaSum.lean) and [Supply](HeapBounds/Supply.lean) convolve the two histograms with factor (62/63)/(311/315) and prove `four_means`. Clipping keeps finite predictions bounded when a pool is empty. The bounds proved at the limiting frequencies leave the retained coefficients unchanged.

[ExtraCharge](HeapBounds/ExtraCharge.lean) inserts a forecast as one additional term in a price representation. [Synthesis](HeapBounds/Synthesis.lean) uses this with factor 1/64. Its `from_lower` reaches the same conclusion as `from_entries`. The later implication in [GridJoin](HeapBounds/GridJoin.lean) supplies the routing tests, and derives the calculations from labeled prices. Its third input, `LowerRun L p`, separates the actual formation charge from subsequent navigation and visits. For the charge and each of X, Y, Z, T it requires an update from the corresponding prediction. This includes a forecast of zero for the finite adjustment, a covariance bound for the fluctuation and a rounding bound. The final route via `ConcreteRun.bills` avoids this particular intermediate structure. No theorem identifies an arbitrary predicted fee with a count of comparisons in an implementation.

[The projection test](checks/lower_projection.py) verifies these fractions and both histograms against the full rational block laws in `bound.py`. It also checks all 33 finite scores on the 63-key mixture by conditioning on the component and convolving the two child laws. This is a regression test external to Lean.

### Weighted comparisons and finite allocations

[PartnerWeighted](HeapBounds/PartnerWeighted.lean) transfers the 31-key laws to scheduled pairs. The weight must respect the observed seven-key types and ordinary codes. The output test must respect unresolved swaps. [SortingShares](HeapBounds/SortingShares.lean) and [SortingMatrix](HeapBounds/SortingMatrix.lean) control the cumulative floors, product quotas and residual counts. [SortingSteps](HeapBounds/SortingSteps.lean) derives the four event updates and formation adjustment given the histogram and local observation laws. [PhysicalStart](HeapBounds/PhysicalStart.lean) provides the compatible histories.

[PosteriorRace](HeapBounds/PosteriorRace.lean) counts the two outcomes of comparing component maxima in a forest of ordered groups. [PosteriorMix](HeapBounds/PosteriorMix.lean) and [PosteriorCrown](HeapBounds/PosteriorCrown.lean) lift this split to program costs with a surrounding history. The recursive heap program is a separate construction.

## Sequential updates above the 63-key layer

[Sequential](HeapBounds/Sequential.lean) derives the cross-moment bound from an observed history at each trial. When the next charge has the conditional price assigned to it and each previous error is readable from that history, distinct errors have zero cross moment. The argument admits adaptive choices of the next pair. A separate lemma turns a bijection with equiprobable choices and a sum identity on each fibre into the conditional price identity.

[Retention](HeapBounds/Retention.lean) counts placements of a fresh label among two shuffled families of lengths m−1 and m after removing the maximum. There is one highest slot. The fraction below it is 2m/(2m+1). The fraction below it and also below the next selected maximum is

\[
\frac{2m}{2m+1}\frac{m-1}{m}.
\]

[Selection](HeapBounds/Selection.lean) uses these counts with m equal to 63 and 127. Its `Batches.steps` supplies all six upper updates for [Supply](HeapBounds/Supply.lean) from local history data and the four lower updates. In particular no separate covariance estimate is needed for a batch. The final proof instead applies the list product law in [SortingProjected](HeapBounds/SortingProjected.lean) and the realized updates of [SortingOutput](HeapBounds/SortingOutput.lean).

## Concrete transition laws

[VisitKernel](HeapBounds/VisitKernel.lean) controls successive charges and final completion for arbitrary words. [VisitLevels](HeapBounds/VisitLevels.lean) treats a vacant call as a low call less one highest-slot comparison in expectation, including future prices. [VisitSystem](HeapBounds/VisitSystem.lean) constructs the levels from triples to groups of 511 keys. [VisitPrice](HeapBounds/VisitPrice.lean) and [VisitExpansion](HeapBounds/VisitExpansion.lean) identify the recursion above height five with the signed scatter to the two children, preserving the joint law until both marginal prices have been identified.

[VisitBoundary](HeapBounds/VisitBoundary.lean) starts with the limiting ready-code frequencies. [Class31](HeapBounds/Class31.lean) and [Right31](HeapBounds/Right31.lean) compute the two selection probabilities directly from the output states. [Conserve31](HeapBounds/Conserve31.lean) proves for every real observable that the input law is the sum of the two matched classes, each of weight 2/315, and the residual law of weight 311/315. In particular the residual sampling weight 2/9641 of the left class follows from the two computed probabilities.

[FormationFee](HeapBounds/FormationFee.lean) uses the same transitions with charges attached, including the early saving and the inspection of a partner. [Paid31](HeapBounds/Paid31.lean) proves that adding any future observable to the formation cost gives 8679843293/212388750 plus its expectation under the concrete output law. This is a statement about the probabilistic transitions. The implementation on input permutations uses the conditional prices proved above.

[Marginal31](HeapBounds/Marginal31.lean), [Chart31](HeapBounds/Chart31.lean), [Tally31](HeapBounds/Tally31.lean) and [Pools63](HeapBounds/Pools63.lean) prove the probabilities of Y and T directly from the 63-key mixture. [Accepted](HeapBounds/Accepted.lean) performs the joint conditioning on the three admitted pairs of classes. It proves both marginal prices and the probability of acceptance given the four class frequencies before conditioning.

[VisitPopulation](HeapBounds/VisitPopulation.lean) defines a particular family `Boundary.kernels` of eight cost functions. Its `no_first_charge` supplies the empty-word equality. Its `six` proves the six uncut changes at heights six through eight in terms of the corresponding one-level child laws. [ScoreKernel](HeapBounds/ScoreKernel.lean) through [ScoreResidual](HeapBounds/ScoreResidual.lean) derive both residual generating functions from the same transitions. [ScoreJoin](HeapBounds/ScoreJoin.lean) proves that the selected pairs give zero finite score mass and computes the product on the residual pairs. [ScoreClasses](HeapBounds/ScoreClasses.lean) proves the probabilities of X, Z and the continuing pool V by coefficient extraction. The word prices and the realization on a single comparison history enter the final theorem through separate lemmas.

## Verified routing and rational inputs

[Radix](HeapBounds/Radix.lean) stores two nonnegative integers at each output prefix, one per current direction. Each state is split with integer division before the corresponding contributions are added. [RadixRows](HeapBounds/RadixRows.lean) proves uniqueness of the keys. [RadixMove](HeapBounds/RadixMove.lean) proves the equality of weighted histograms after every letter and then after a whole word. [RadixClose](HeapBounds/RadixClose.lean) removes the direction after applying the per-direction threshold. [RadixBridge](HeapBounds/RadixBridge.lean) moves the last length cutoff past aggregation because length depends only on the output word.

The [generator](checks/render_radix.py) suggests intermediate trees. Ten modules from [Grid50](HeapBounds/Grid50.lean) to [Grid6](HeapBounds/Grid6.lean) prove all 45 transitions by kernel reduction. Large transitions are split at disjoint input prefixes. [GridProof](HeapBounds/GridProof.lean) proves `Fast.tested : allTests = true`. Together with [Sparse](HeapBounds/Sparse.lean) this accounts for the integer coordinates of the original real-valued routing tables. [GridJoin](HeapBounds/GridJoin.lean) also proves that all 270 and 211 word-weight pairs of the two height-five grids agree up to permutation with [ChargeGrid](HeapBounds/ChargeGrid.lean).

[FixedCharge](HeapBounds/FixedCharge.lean) evaluates the fixed navigation charge as a finite sum. [ChargeProof](HeapBounds/ChargeProof.lean) uses signed integer cross multiplication to prove rounding bounds. [ChargeBase](HeapBounds/ChargeBase.lean), [ChargeAdaptive](HeapBounds/ChargeAdaptive.lean), [ChargeMerges](HeapBounds/ChargeMerges.lean) and [ChargeFirst](HeapBounds/ChargeFirst.lean) verify 272, 630, 363 and 227 terms against the supplied exact rational inputs. The [input generator](experiments/average-case/render_payload.py) uses the Python evaluator. The price and population identifications supply the semantic link to the construction. The [intermediate hypotheses](HeapBounds/ChargeCertificate.lean) specify word prices, labeled endpoint matches, signed reductions and clipping budgets.

[TraceCompile](HeapBounds/TraceCompile.lean) compiles terminating adaptive executions on the finite permutation space to comparison programs, preserving costs and transcripts. It derives the run requirement given two compatible phases with the specified local laws, dominance witnesses and accounting. [FifteenProgram](HeapBounds/FifteenProgram.lean) constructs a marked fifteen-key program with exact mean 128/7 for a fixed pair of sevens. This mean includes the types set aside by the adaptive rule. The module also gives pointwise costs at selected sites.

[PrefixAtom](HeapBounds/PrefixAtom.lean) represents a collected coefficient by a two-point signed measure on a word and its immediate prefix. [PrefixPack](HeapBounds/PrefixPack.lean) compiles lists of such measures into plans. [PrefixSchedule](HeapBounds/PrefixSchedule.lean) and [PrefixLabels](HeapBounds/PrefixLabels.lean) identify the exact retained words and both multipliers of each edge. [PrefixTables](HeapBounds/PrefixTables.lean) verifies the six clipping budgets for any price book satisfying the variation bound. The ten bases have 5,646 entries before clipping. Across the schedules there are 291 retained edges and eight root terms. [PrefixMarginal](HeapBounds/PrefixMarginal.lean) derives the quotas and signed mixtures from the six unscaled identities, including the dependent first-visit selection at height six.

[BoundaryPrices](HeapBounds/BoundaryPrices.lean) builds the ten entries of the book from the concrete state laws. The absolute price change per last letter is at most 57 for these entries. The schedules still use the looser common allowance of 274. The formation marginals at height six follow from the product distribution. The right input at the next reductions can be recovered from the masses of the three score classes using the proved partition identity.

## Signed reductions from the concrete laws

[ReflectGrid](HeapBounds/ReflectGrid.lean) and [ReflectWalk](HeapBounds/ReflectWalk.lean) identify the integer calculation on the checked input grids with the signed transition law. [ReflectSixProof](HeapBounds/ReflectSixProof.lean) proves the height-six identities for arbitrary price functions. [ReflectHigher](HeapBounds/ReflectHigher.lean) and [ReflectPrices](HeapBounds/ReflectPrices.lean) carry out the remaining reductions. The two intermediate values generated by the elaborator in [ReflectLiteral](HeapBounds/ReflectLiteral.lean) are witnesses. [ReflectEight](HeapBounds/ReflectEight.lean) verifies equality with the recursive computations in the kernel.

[Descent](HeapBounds/Descent.lean) proves that constants from already charged visits disappear from the signed changes. [Survive](HeapBounds/Survive.lean) identifies the discarded D outputs with the highest slot at sizes 63 and 127, including deferred returns. [Siblings](HeapBounds/Siblings.lean) and [Ancestors](HeapBounds/Ancestors.lean) project the unknown, oriented and high-visit pairs to their children. [PriceLinks](HeapBounds/PriceLinks.lean) applies these results to all higher pools. The theorem `linkPrices` has no hypotheses. With the four frequencies proved below, the six complete signed expansions for the concrete book have no outstanding hypotheses. No signed grid calculation or prefix identity is an input.

## Exact rational evaluation

[JoinKernel](HeapBounds/JoinKernel.lean) through [JoinGuard](HeapBounds/JoinGuard.lean) derive the ordinary marginal and the two guarded prices on the law of 31-key states. [JoinStage](HeapBounds/JoinStage.lean) accounts for the two matched sides and the residual pairs. [Paid63](HeapBounds/Paid63.lean) combines their formation costs at the inventory mean. For any additive child observable and arbitrary continuation on the full 63-key state, the resulting expression is the formation price plus twice the mean child observable plus the expectation of the continuation. Its `word_price` includes the whole ordinary visit ledger. This does not identify the finite cost on an array with its limiting inventory model.

[FrequencyExact](HeapBounds/FrequencyExact.lean), [FrequencyLayer](HeapBounds/FrequencyLayer.lean) and [FrequencyLaw](HeapBounds/FrequencyLaw.lean) realize the finite lotteries by pairs of natural numbers with a positive denominator. [FrequencyFold](HeapBounds/FrequencyFold.lean) reduces the four class probabilities to integer tests after collecting the eleven possible score thresholds of a residual side. The [independent audit](experiments/average-case/audit_visit_classes.py) uses exact fractions outside Lean.

[ExactFee](HeapBounds/ExactFee.lean) associates the charges and final completion with the same transitions. [ExactPopulation](HeapBounds/ExactPopulation.lean) covers both lower populations and all ten sources, including normalization at each filter. [ExactEndpoints](HeapBounds/ExactEndpoints.lean) proves that the stated finite integer tests imply `EndpointPrices`. These checks are different from the already verified rounding of 1,492 supplied fractions. The direct evaluation grows rapidly because of nested conditional draws. [CloseSide](HeapBounds/CloseSide.lean) separates the two children in the empty-word calculation, including the deferred return.

[CloseGuard](HeapBounds/CloseGuard.lean) proves that the right side acquires no additional completion charge in the guarded case. The left increments for the guarded and ordinary visits are 244/315 and 16/21. By [CloseBalance](HeapBounds/CloseBalance.lean), the empty ordinary price is the expected completion when the same 31-key state is used twice, minus 16/6615. This reduction uses marginal conservation and does not assume independence between the two copies.

[Stake](HeapBounds/Stake.lean) represents the same lotteries by exact partitions of an integer. [StakeFirst](HeapBounds/StakeFirst.lean) checks a cumulative table with eleven cutoffs and five counters per cutoff. [StakeRange](HeapBounds/StakeRange.lean) and [StakeSecond](HeapBounds/StakeSecond.lean) divide the second computation into eight intervals of input codes and add their contributions. [StakeDone](HeapBounds/StakeDone.lean) proves all four equalities in `Count.tests`, so `Stake.classes` supplies the entire `VisitClasses` argument of `from_boundary`.

[FiniteLaw](HeapBounds/FiniteLaw.lean) places the case distinctions on ready codes inside the evaluator. [CloseTwin](HeapBounds/CloseTwin.lean) checks the projected mean on all 17 held codes and both ordinary pair types. It obtains 6074336/3075975 before the correction and 6066896/3075975 afterwards. [ConcreteTests](HeapBounds/ConcreteTests.lean) removes the first entry from the outstanding price checks and applies the same numerical theorem.

## Numerical calculation

[Contraction](HeapBounds/Contraction.lean), [Visit](HeapBounds/Visit.lean), [Fixed](HeapBounds/Fixed.lean) and [Layers](HeapBounds/Layers.lean) bound the drift as the height increases. The inputs include visit and completion budgets. [Truncation](HeapBounds/Truncation.lean) turns the tail, missing probability and variation bounds into allowances for the four rows. [Prefix](HeapBounds/Prefix.lean) collects the nonempty prefixes of a zero-mass signed law and bounds the clipping error by 274 times the omitted variation.

[Itemized](HeapBounds/Itemized.lean) specifies the ordinary and first-change charges on the sparse word table. [Plans](HeapBounds/Plans.lean) uses weighted prefix endpoints for the other changes. Each retained nonzero charge is rounded down in units of 10^(-32). The four generated lists contain 272, 630, 363 and 227 integers. Their sums, allowing one unit of rounding error per charge, fit strictly within the required upper endpoints at scale 10^19. These integer inequalities are checked by the kernel. The semantic identifications above link these arithmetic bounds to the realized comparison costs.

## Reproduction

Run from this directory with the pinned toolchain and dependencies. The [verification overview](VERIFICATION.md) also lists the original checks.

| Command | Scope |
| --- | --- |
| `make check` | Build Lean, check the short rational calculations, run the grid and fifteen-key replays and the lower projection test. |
| `make radix` | Regenerate the integer routing checkpoints in a temporary directory and compare them with the proof sources. |
| `make prefixes` | Regenerate the ten prefix bases and the schedules and compare them with the proof sources. |
| `make payload` | Regenerate the unrounded rational input modules and compare them with the proof sources. |
| `make kernel` | Replay the project declarations in the Lean kernel. The largest signed reductions, class passes, joint moments and focused calculations use separate processes. The final declarations themselves have no hypotheses. |
| `make deficits` | Execute the actual Boolean in [Mass](HeapBounds/Mass.lean) with the Lean interpreter. This is an optional executable cross-check of the kernel proof. |
| `make sparse` | Faster Linux check using generated C from this Lake build and the pinned dependency sources. Compares the five row counts and deficits to the reference values. |
| `make charges` | Recompute signed rational terms and compare each generated Lean file byte for byte. Uses the same cost evaluator as the rational audit. |
| `make replay` and `make audit` | Exercise the comparison program, local path checks, variation caps and rational row calculations. |

The executable checks do not export proofs or axioms into Lean. ChatGPT and Codex developed and reviewed these proofs and tests under the direction of Nikita Miropolskiy. External review has not been claimed.
