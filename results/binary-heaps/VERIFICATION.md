# Verification scope

## Mathematical statements

Let C(n) be the minimum mean comparison count over finite deterministic comparison programs for n distinct keys in uniform random order. The program may depend on n. The height parameter k in the formalization counts levels, so perfect trees have 2^k − 1 keys. The algorithm analysis uses edge heights starting at 0.

| Declaration in HeapBounds | What is checked |
| --- | --- |
| [finite_certificate_v2](HeapBounds/AdaptiveRate.lean) | Theorem 1. Convergence of the all-size optimum, a decreasing sequence with the binary insertion reserve, both infimum formulas, the all-size inequality and both strict tests. |
| [adaptive_v2](HeapBounds/AdaptiveRate.lean) | Theorem 2. The explicit coefficient lies between 1.5189763059147676622 and 1.5189763059149868007. For every sufficiently large k, a perfect program passes the test at 1.518976305915 and a family for all n has additive term 2^k. |
| [Sift.insert_spec](HeapBounds/Sift.lean), [Sift.reuse](HeapBounds/SiftFinite.lean) | Agreement with the usual sift on each input and the all-size transfer with one remainder. |
| [optCost_path_lower](HeapBounds/PackBound.lean) | Cut and repack groups of copies to turn a program on any complete size into a certificate. |
| [Compressed.eight](HeapBounds/Compression.lean), [ShortGrid.enclosure](HeapBounds/ShortGrid.lean) | The eight-term identity and the independent enclosure using the mass and first moment of the discarded terms. |
| [PerfectCost.second_term](HeapBounds/PerfectCost.lean), [Sift.all_sizes](HeapBounds/SiftAll.lean) | The second term on perfect inputs and a uniform all-size bound with height times binary length as the leading overhead. |
| [TwoHeights.accelerated](HeapBounds/TwoHeights.lean) | The error of the two-height approximation. Extra digits from explicit evaluations use rational arithmetic outside Lean. |
| [ShapeTransfer.mean](HeapBounds/ShapeTransfer.lean), [SparseBudget](HeapBounds/SparseBudget.lean) | Supplementary estimates conditional on the stated cost and inventory hypotheses. The placement on unequal sides and the concrete accounting hypotheses for 189 and 215 levels use additional paper arguments. |
| [adaptive_heaps](HeapBounds/AdaptiveConstruction.lean) | The first-edition bound without premises. The limiting mean of a deterministic family of admissible programs lies in [1.518976305912613, 1.518976305944523]. The optimum has limsup at most this rate. The slope 1.518977 is achievable with a uniform additive constant. |
| [adaptive_coefficient](HeapBounds/AdaptiveConstruction.lean) | Identifies the attained limit with the exact coefficient in [CoefficientError](HeapBounds/CoefficientError.lean). |
| [ConcreteRun.spent](HeapBounds/PairingSpent.lean), [ConcreteRun.exact_limit](HeapBounds/PairingLimit.lean) | Perfect programs with the prescribed total mean at every sufficiently large height and convergence of their ledger to the stated coefficient. |
| [ConcreteRun.second_supply and third_supply](HeapBounds/PairingAchieved.lean) | Both per-label updates for the plans used to build those same comparison programs. |
| [optCost_min](HeapBounds/Limit.lean) | The finite optimum is attained. The underlying total cost is a natural number. |
| [binary_heaps](HeapBounds/Main.lean) | The sequence (C(2^k−1)+2(k+1))/2^k decreases weakly. Its limit is both the perfect-size limit per key and the limsup over all sizes. It equals the infimum of the slopes achievable with a fixed additive constant. |
| [finite_criterion](HeapBounds/Main.lean) | The limsup is strictly below b exactly when one perfect program has mean plus 2(k+1) strictly below b times 2^k. |
| [embed_perfect_eq](HeapBounds/Relabel.lean) | Deterministic relabeling into an arbitrary larger permutation preserves the exact mean. There is no independence premise for siblings. |
| [lift_all](HeapBounds/Transfer.lean) | A uniform perfect-block budget gives a complete-tree budget with additive constant 2(k+1)2^(k+1). [Sifting](HeapBounds/Merge.lean), [shapes](HeapBounds/Shape.lean) and the [cost model](HeapBounds/Model.lean) are part of the proof. |
| [Seven.exactLaw](HeapBounds/Seven.lean) | The seven-key module checks coverage and uniqueness of the 5040 orders, valid output for distinct keys, five frequencies, total 35760, and mean 149/21. The early comparison gain uses the interleaving model. |
| [Pricing.supply and Pricing.price_bound](HeapBounds/Pricing.lean) | Availability inequalities and propagation of explicit bounds for the six conditional prices. |
| [certified_application](HeapBounds/Certificate.lean) | Given LocalLaws and Rows, the four integer enclosures imply the stated interval for the perfect construction, an upper bound for the optimal limsup and the achievable slope 1.518977. |
| [bound_151898](HeapBounds/Accounting.lean) | Given LocalLaws and relaxed price bounds, all sufficiently large inputs admit a correct program of mean less than 1.51898 n. |
| [Seven.program_exists](HeapBounds/Program.lean) | A concrete admissible comparison tree has mean 149/21 on seven keys. |
| [Allocation.cardinalities and Allocation.actual_matching](HeapBounds/FifteenProof.lean) | Exact counts on all permutations of fifteen keys, with adaptive allocation and limiting matching frequencies. Both results are unconditional. |
| [Allocation.ready_convergence](HeapBounds/Initial.lean) | The expected cost through ready fifteens tends to 304/9 per 31-key group. Ready-code prices converge to their finite weighted sums. |
| [Allocation.forecast_match](HeapBounds/Partners.lean) | Greedy matching on the realized ready codes and integer-aligned residual pairs gives the stated price forecast. |
| [Frame.rank_gain](HeapBounds/HeldOrder.lean) | The early saving is 1/58 on histories satisfying the structural conditions of a held merge. |
| [PriceLaw.formation_by_shuffles](HeapBounds/GuardPrice.lean) | The two guard prices and right subclasses give the 63-key formation price on the specified local shuffle instances. |
| [ThirtyOne.converges31 and converges63](HeapBounds/Frontier.lean) | The predicted charges on empirical lower inventories have the exact rational limits of the lower-inventory proposition. |
| [Score.four_means](HeapBounds/Supply.lean) | Unconditional limits of the four predicted populations X, Y, Z, T. The realized 63-key session supplies the updates. |
| [Stream.orthogonal](HeapBounds/Sequential.lean) | The conditional mean identity and observability of previous errors imply zero cross moments. |
| [Retention.two_losses](HeapBounds/Retention.lean) | Exact two-stage survival probability by counting insertions into a shuffle of lengths m−1 and m. |
| [Selection.Batches.steps](HeapBounds/Selection.lean) | The six upper updates follow from the stated local trial and bookkeeping data. |
| [OrdinaryFifteen.exists_program](HeapBounds/FifteenProgram.lean) | The ordinary marked program on a fixed pair of sevens has mean 128/7. |
| [Adaptive.Implementation.runs](HeapBounds/TraceCompile.lean) | Two terminating adaptive phases with the specified output and conditional charges give valid runs. |
| [Boundary.conserve](HeapBounds/Conserve31.lean) | The 31-key law splits into the two selected sides and the residual law, for every real observable. |
| [Paid.joint_price](HeapBounds/Paid31.lean) | The charged 31-key transitions give the forecast price plus the expectation of any continuation on the same output states. |
| [Paid63.word_price](HeapBounds/Paid63.lean) | The formation price and any ordinary visit word on the 63-key output are charged on the same law. |
| [Count.Execute.prices_of_checks](HeapBounds/ExactEndpoints.lean) | Soundness of the finite rational price tests. Their truth is an additional obligation. |
| [Count.from_tests](HeapBounds/FrequencyFold.lean) | Four exact tests on the finite lotteries suffice for the first-visit class frequencies. |
| [Boundary.inventory_t_y](HeapBounds/Pools63.lean) | The concrete 63-key law gives the forecast probabilities T and Y. |
| [Boundary.visit_prices](HeapBounds/Accepted.lean) | The joint test gives the claimed first-visit marginal prices at height six given the four input frequencies. |
| [Boundary.six](HeapBounds/VisitPopulation.lean) | Each of the six changes at heights six to eight is the root charge plus two signed one-level child prices, before clipping. |
| [EarlyProgram.ambient_gain](HeapBounds/EarlyAmbient.lean) | Concrete reordered tests save 1/58 in mean on the compatible ambient cut. |
| [HeldVisit.Policy.gain](HeapBounds/HeldCut.lean) | Choosing the early comparison by a policy on the staged state saves the probability of selection divided by 58. |
| [HeldSites.matched_gain](HeapBounds/HeldSites.lean) | A reserved row, an ordinary row and the last key give the local 31-label injection and the exact saving on the projected transcript. |
| [Boundary.extension](HeapBounds/BoundaryPrices.lean) | The last letter of any word changes each price in the concrete book by at most 57. |
| [Marginals.scaled](HeapBounds/PrefixMarginal.lean) | Unscaled marginal identities give the six schedules. Clipping budgets and signed factors are checked internally. |
| [from_schedules](HeapBounds/PrefixCertificate.lean) | The numerical theorem given the six expansions, unweighted prices and a compatible LowerRun. |
| [Fast.tested](HeapBounds/GridProof.lean) | All five height-50 integer routing computations by kernel reduction. |
| [base_grid and adaptive_grid](HeapBounds/GridJoin.lean) | Both lower routing tables equal the supplied rational input tables up to permutation of word-weight pairs. |
| [Realizes.calculations](HeapBounds/ChargeCertificate.lean) | All 1,492 brackets are verified for the displayed rational inputs. Identification of those inputs with the actual prices and signed expansions is separate. |
| [Boundary.inventory_x_z_v](HeapBounds/ScoreClasses.lean) | Both score classes and the continuing fraction at 63 keys have the forecast probabilities. |
| [Reflect.formation8](HeapBounds/ReflectPrices.lean) | The signed root value and collected prefix coefficients at height eight agree with the complete reduction on the checked grid, for arbitrary child prices. |
| [Boundary.linkPrices](HeapBounds/PriceLinks.lean) | The four higher pairs of marginal prices agree with their recursive reductions up to constants that cancel. |
| [from_boundary](HeapBounds/Concrete.lean) | Fixed concrete kernels and ten price sources. Remaining inputs are the four class frequencies, the unweighted endpoint equalities and a compatible LowerRun. |
| [HeldVisit.admissible](HeapBounds/HeldFill.lean) and [joint_rebate](HeapBounds/HeldJoint.lean) | Correctness of a complete marked 31-key program and the 1/58 saving for arbitrary prices of the marked endpoint on reachable local histories. |
| [Stake.classes](HeapBounds/StakeDone.lean) | The four conditional class frequencies used by the height-six selection are proved from the concrete lotteries. |
| [Closing.ordinary_empty](HeapBounds/CloseTwin.lean) | The first unweighted price is 6066896/3075975. The calculation includes the correction of 16/6615 for the reserved pairs. |
| [delayAtQ_height](HeapBounds/VisitLevels.lean) and [Cutoff.fees](HeapBounds/Cutoff.lean) | Parent height four translates to fifteen keys in the child. A Q state on fifteen keys has visit fees 5 and 7/2 and completion price 17/7. |
| [code13_counterexample](HeapBounds/HeldOrderMarks.lean) and [equivalent_iff](HeapBounds/StoredLaw.lean) | Literal oriented laws can disagree. For tests respecting swaps at unknown winners, the required equality is equivalent to zero posterior discrepancy. |
| [High.all_high](HeapBounds/HighExact.lean) and [Adaptive.all_high](HeapBounds/AdaptiveReduced.lean) | The ordinary price is affine for all positive high-only lengths. The adaptive and control high-only rows pass the exact tests. |
| [Erase.remove](HeapBounds/EraseLaw.lean) | The cost of a high run immediately preceding a low call is independent of the suffix after that low call, after subtracting the price without the high run. |
| [from_short](HeapBounds/Terminal.lean) | The full endpoint tests are equivalent to 20 ordinary, 18 paired and 50 single-source checks. |
| [Small.sound](HeapBounds/SmallAges.lean) | Packed arithmetic verifies all 240 × 9 × 16 observations from the fifteen-key kernel. |
| [preparedExact](HeapBounds/RollPrepared.lean) | The two sparse projections for each of seven input measures agree with the histogram transformation. |
| [Physical.support](HeapBounds/PhysicalSupport.lean), [Physical.perm](HeapBounds/PhysicalPartition.lean) and [Physical.enough_initial](HeapBounds/SortingActual.lean) | Exact forest fibres and construction of the first two empirical price representations for the actual 63-key session. |
| [launch63](HeapBounds/PhysicalLaunch.lean), [history63](HeapBounds/PhysicalStart.lean) | Actual lower program and exact forest of consistent ranks at the first adaptive pass. The continuation must satisfy its price contract. |
| [rate_sum](HeapBounds/PairingExpense.lean), [keep_count](HeapBounds/PairingObserve.lean) and [update_of_prediction](HeapBounds/SortingUpdate.lean) | The correction and three role frequencies for one scheduled pass. The transfer requires the conditional law of the observed list. |
| [initial_supply](HeapBounds/PairingProgramme.lean) and [from_passes](HeapBounds/PairingFinal.lean) | The first physical supply is unconditional. Theorem 2 follows given two subsequent plans with their finite updates and the expenditure witness for the combined program. |
| [book_price](HeapBounds/NavWaiting.lean) and [finish](HeapBounds/NavForce.lean) | A pending reservation contributes its routed signed price. A deferred group can be executed correctly with the assigned cost. |
| [atSeven and atEight](HeapBounds/PairingChain.lean) | Propagation of normalized supply laws assuming per-label updates. |
| [PhysicalReverse](HeapBounds/PhysicalReverse.lean) and [Physical.merge63_ok](HeapBounds/SortingMerger.lean) | Reverse replay of 31-key logs and local posterior price of the physical 63-key merge. |
| [Trace63.start](HeapBounds/SortingReserve.lean) and [Series.adjustment](HeapBounds/SortingTariff.lean) | Conditional first reservation bill and predicted formation tariff. |
| [Stage.kept](HeapBounds/PairingStage.lean) and [Shelf.conclude](HeapBounds/NavShelf.lean) | One-step selection forecasts from input laws and ordinary completion including unspent reservations. |
| [Upper.Band.price](HeapBounds/NavFlat.lean) | Ordinary comparison program for all higher levels, completion and exact total price under the labeled forest law. |
| [Pairing.Plan.slots](HeapBounds/PairingPlan.lean), [invoice](HeapBounds/PairingPrice.lean) and [atFive](HeapBounds/PairingFive.lean) | Product-quota variant for upper layers. Exact physical allocation and expected price decomposition, with the four input laws derived at height five. |
| [Observed.table](HeapBounds/RoutedWords.lean) and [UpperTests.enough](HeapBounds/RoutedFixed.lean) | One collection of signed coefficients represents all routed bills exactly, given fixed-word forecasts. |
| [Matching.record](HeapBounds/PartnerBuild.lean) | Uses a concrete disjoint matching. The 31-key population and build price have the required forecasts. |
| [Realization.sound8](HeapBounds/UpperConcrete.lean) and [Realization.price8](HeapBounds/UpperOutput.lean) | Local comparison programs with conditional cost and final heap postcondition under the labeled forest law. |
| [Routed.build](HeapBounds/RoutedSchedule.lean) | Reduces the finite run hypothesis to programs, population steps, formation charges and eight price identities with forecasts. The six upper prices need only two marginal laws per change. |
| [Series.record](HeapBounds/PartnerRecord.lean) and [Events.from_record](HeapBounds/SortingFinal.lean) | Charge and mark transfer from disjoint 31-key sessions, followed by the four population steps given selection batches and events. |
| [Sound.raised](HeapBounds/UpperDriver.lean) and [Sound.form_ok](HeapBounds/UpperChoice.lean) | Composition of ordinary drivers above pending-free states and verification of the two formation orders. |
| [series_value](HeapBounds/CoefficientError.lean) | Absolute convergence of the telescoping series for the price coefficient and the tail bound (n+168)/2^n for n ≥ 50. |
| [numerical_limit](HeapBounds/NumericalLimit.lean) | Unconditional convergence and enclosure of the sum of the eight concrete price sequences. All 50 single-source prices are verified. |
| [from_run](HeapBounds/NumericalLimit.lean) | The claimed family of programs and asymptotic upper bound follow from LowerRun for the concrete kernels. The final proof avoids this intermediate premise. |
| [from_sources](HeapBounds/FromSources.lean) | The ordinary and adaptive price tables are derived from the measured laws. The remaining assumptions are 50 source prices and a compatible LowerRun. |
| [from_moments](HeapBounds/MomentTests.lean) | The integer recurrences for long words pass. This implication takes both moment identities, the 50 single-source checks and a compatible LowerRun as hypotheses. |
| [Exact.selected](HeapBounds/HeldSelected.lean) | At a reached, prepared, selected 2/2 transcript, the exact expected fee and all invariant output expectations agree with the canonical kernel. |
| [Edge.joint](HeapBounds/SourceProd.lean) | Conditional joint moments at all eight sources are expressed as weighted products. The directed instance is verified in [DirectedValid](HeapBounds/DirectedValid.lean). |
| [Posterior.remaining_iff](HeapBounds/GuardReduction.lean) | The upper branches with the held pair have zero discrepancy for all continuation prices invariant under the relevant swaps. |
| [from_mixed](HeapBounds/Mixed.lean) | A reduced set of endpoint checks is equivalent to the full price tests. A compatible LowerRun is also required. |
| [from_evaluations](HeapBounds/ConcreteTests.lean) | The full statement follows from the remaining price evaluations and a compatible LowerRun. The four class frequencies and the first ordinary price are included. |
| [from_prices](HeapBounds/GridJoin.lean) | The full numerical statement follows given the semantic identifications, reductions and a compatible LowerRun. |
| [from_lower](HeapBounds/Synthesis.lean) | Incorporates the formation and population forecasts into the conditional numerical theorem. It requires tests, calculations and a compatible LowerRun. |
| [all_sizes](HeapBounds/Spine.lean) | Given convergence for realizable perfect-size costs, a family on every input size attains the same limiting coefficient. |
| [from_entries](HeapBounds/Entries.lean) | Given the routing tests, a price calculation and a compatible program decomposition, the full conclusion of Theorem 2 follows. |

**Both main statements are unconditional in Lean.** The [formalization report](FORMALIZATION.md) explains the final route through the realized program and the numerical enclosure. The assumptions listed for intermediate implications are local to those declarations. The program uses product quotas in all upper pools. The second edition uses these same quotas. The Python implementation illustrates the separate sorted pairing schedule of the first edition. The theorem concerns a deterministic family of finite comparison trees, with no bound on the cost of generating them.

## Reproduction

Use the pinned Lean 4.37.1 and Mathlib revision in the Lake files. Python 3.11 or newer needs only the standard library. Keep assertions enabled. From this topic directory run

```sh
lake exe cache get
make check
make radix
make payload
make replay
make audit
make charges
make recompute
```

The cache step is optional. A first build needs access to the dependencies. [HeapBounds.lean](HeapBounds.lean) and the imported modules print axiom dependencies. All audited declarations use at most propext, Classical.choice and Quot.sound. The seven-key enumeration, grouped fifteen-key checks, routing grids, integer rounding brackets and row enclosures use kernel reduction. The grid and placement replays and [lower inventory test](checks/lower_projection.py) run in `make check` as executable tests.

The [arbitrary-size wrapper](experiments/average-case/complete.py) applies [the builder](experiments/average-case/builder.py) on perfect inputs. Its default mode uses maximal perfect subtrees. A positive number of levels selects the fixed-size construction. The transfer theorem uses only perfect inputs to the builder.

The [symbolic audit](experiments/average-case/audit_local.py) explores 96,632 terminal comparison paths across specified transition classes. Its [log](experiments/average-case/audit_local.log) lists the families and two inventory checks. It is not an exhaustive check of every nested completion history.

The [integer certificate](experiments/average-case/audit_numbers.py) rebuilds the rounded word distributions and computes four rows without reading saved numerical answers. It shares the local rational kernels with the [main calculation](experiments/average-case/refine.py). The [refined output](experiments/average-case/refined.log) encloses the constructed algorithm's limit. Its lower endpoint does not bound the optimum from below.

ChatGPT and Codex did most of the research and verification. The checks are internal. No external review or release is claimed.
