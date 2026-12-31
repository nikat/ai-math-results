import ClockSpectra.Total
import ClockSpectra.Second
import ClockSpectra.Classification
import ClockSpectra.TraceExact
import ClockSpectra.ThreeCycle
import ClockSpectra.SectionBound
import ClockSpectra.AlternatingForms
import ClockSpectra.MaximalSharp
import ClockSpectra.LocalActions
import ClockSpectra.MaximalPrice
import ClockSpectra.PrescribedPeriod
import ClockSpectra.LevelActivity
import ClockSpectra.Interleaving
import ClockSpectra.MaskInput
import ClockSpectra.Threshold
import ClockSpectra.Periodicity
import ClockSpectra.Nine
import ClockSpectra.Costs
import ClockSpectra.Eraser
import ClockSpectra.BinaryCorrection
import ClockSpectra.OneCopy
import ClockSpectra.Prune
import ClockSpectra.DecisionExamples

/-! Theorem and certificate audit for bounded XOR clocks. -/
#print axioms ClockSpectra.stream_iff
#print axioms ClockSpectra.interleaving
#print axioms ClockSpectra.nonzero_iff_gcd_one
#print axioms ClockSpectra.minimum_with_eraser
#print axioms ClockSpectra.BlockAction.tails
#print axioms ClockSpectra.BlockAction.trail_sound
#print axioms ClockSpectra.BlockAction.copy_count
#print axioms ClockSpectra.BlockAction.pairs_sound
#print axioms ClockSpectra.peak_support
#print axioms ClockSpectra.Diagonal.independent
#print axioms ClockSpectra.shear_coefficients
#print axioms ClockSpectra.FullProjection.law
#print axioms ClockSpectra.SectionLaw.product
#print axioms ClockSpectra.SectionLaw.translation
#print axioms ClockSpectra.Primitive.saturated_labels
#print axioms ClockSpectra.Primitive.four_labels
#print axioms ClockSpectra.Primitive.eraser
#print axioms ClockSpectra.Primitive.spectrum_iff
#print axioms ClockSpectra.Primitive.minimum_length
#print axioms ClockSpectra.Primitive.trichotomy
#print axioms ClockSpectra.SumSystem.criterion
#print axioms ClockSpectra.SumSystem.pump_iff
#print axioms ClockSpectra.SumSystem.test_iff
#print axioms ClockSpectra.SumSystem.bound
#print axioms ClockSpectra.Primitive.single_iff
#print axioms ClockSpectra.Primitive.pulse_iff_bounded
#print axioms ClockSpectra.SectionLaw.graph_iff
#print axioms ClockSpectra.SectionLaw.pump_iff
#print axioms ClockSpectra.SectionLaw.token_bound
#print axioms ClockSpectra.SectionLaw.tokenTest_iff
#print axioms ClockSpectra.SectionLaw.available_iff
#print axioms ClockSpectra.SectionLaw.pulse_iff
#print axioms ClockSpectra.odd_program_iff
#print axioms ClockSpectra.TokenCover.bound_iff
#print axioms ClockSpectra.Maximal.first_cover
#print axioms ClockSpectra.SectionLaw.translating_token
#print axioms ClockSpectra.SectionLaw.marked
#print axioms ClockSpectra.SectionLaw.unmarked
#print axioms ClockSpectra.SectionLaw.all_long
#print axioms ClockSpectra.SectionLaw.nine
#print axioms ClockSpectra.SectionLaw.five
#print axioms ClockSpectra.SectionLaw.token_action
#print axioms ClockSpectra.SectionLaw.reprice
#print axioms ClockSpectra.SectionLaw.read_action
#print axioms ClockSpectra.SectionLaw.unique_action
#print axioms ClockSpectra.SectionLaw.action_length_iff
#print axioms ClockSpectra.SectionLaw.program
#print axioms ClockSpectra.SectionLaw.full_actions
#print axioms ClockSpectra.Maximal.sharp_five
#print axioms ClockSpectra.Maximal.worst_flat
#print axioms ClockSpectra.Maximal.worst_mixed
#print axioms ClockSpectra.Maximal.worst_odd
#print axioms ClockSpectra.Maximal.worst_even
#print axioms ClockSpectra.Maximal.exact_price
#print axioms ClockSpectra.recurrent_support
#print axioms ClockSpectra.Maximal.full_iff
#print axioms ClockSpectra.Maximal.class_iff
#print axioms ClockSpectra.Maximal.mem_powers
#print axioms ClockSpectra.Maximal.length_iff
#print axioms ClockSpectra.Maximal.all_long
#print axioms ClockSpectra.Maximal.nine
#print axioms ClockSpectra.Maximal.saturated
#print axioms ClockSpectra.Maximal.marks_odd
#print axioms ClockSpectra.Maximal.seven
#print axioms ClockSpectra.Maximal.sharp_nine
#print axioms ClockSpectra.Maximal.sharp_seven
#print axioms ClockSpectra.Primitive.live_stripe
#print axioms ClockSpectra.Alternating.normal_forms
#print axioms ClockSpectra.Alternating.cycle_iff
#print axioms ClockSpectra.Primitive.exclude
#print axioms ClockSpectra.Flat.no_primitive
#print axioms ClockSpectra.Fourth.lift_add
#print axioms ClockSpectra.Fourth.lift_filter
#print axioms ClockSpectra.Fourth.correction_zero
#print axioms ClockSpectra.diagonal_lower
#print axioms ClockSpectra.Marked.exclude
#print axioms ClockSpectra.ThreeCycle.normal_forms
#print axioms ClockSpectra.ThreeCycle.up_to_renaming
#print axioms ClockSpectra.ThreeCycle.Form.minimum
#print axioms ClockSpectra.ThreeCycle.shape
#print axioms ClockSpectra.ThreeCycle.both_minima
#print axioms ClockSpectra.ThreeCycle.spectrum_iff
#print axioms ClockSpectra.ThreeCycle.minimum_length
#print axioms ClockSpectra.LevelActivity.alphabet_bound
#print axioms ClockSpectra.PrescribedPeriod.bounded
#print axioms ClockSpectra.PrescribedPeriod.trace_continues
#print axioms ClockSpectra.PrescribedPeriod.determined
#print axioms ClockSpectra.PrescribedPeriod.prefix_minimum
#print axioms ClockSpectra.PrescribedPeriod.action_length_iff
#print axioms ClockSpectra.PrescribedPeriod.spectrum_iff
#print axioms ClockSpectra.PrescribedPeriod.minimum_length
#print axioms ClockSpectra.PrescribedPeriod.length_iff
#print axioms ClockSpectra.classification
#print axioms ClockSpectra.classification_named
#print axioms ClockSpectra.class_exists_iff
#print axioms ClockSpectra.Examples.sharpness_three
#print axioms ClockSpectra.at_most_eight
#print axioms ClockSpectra.union_sixteen
#print axioms ClockSpectra.MaskInput.contains_iff_spectrum
#print axioms ClockSpectra.Four.four_symbols
#print axioms ClockSpectra.Four.dyadic_iff
#print axioms ClockSpectra.Four.infinite_spectrum
#print axioms ClockSpectra.Four.word25_correct
#print axioms ClockSpectra.Four.optimal25
#print axioms ClockSpectra.Four.small_exclusion
#print axioms ClockSpectra.spectrum_eventually_periodic
#print axioms ClockSpectra.Four.unbounded_period
#print axioms ClockSpectra.Nine.short_product_iff
#print axioms ClockSpectra.Nine.minimum19
#print axioms ClockSpectra.Nine.shortest18_iff
#print axioms ClockSpectra.Reflect.minimum_linear
#print axioms ClockSpectra.Cost.exists_max
#print axioms ClockSpectra.Cost.worst_zero
#print axioms ClockSpectra.Cost.worst_lower
#print axioms ClockSpectra.SmallExamples.minimum7
#print axioms ClockSpectra.SmallExamples.minimum9
#print axioms ClockSpectra.Cost.recognize_sound
#print axioms ClockSpectra.Cost.checked_small
#print axioms ClockSpectra.Cost.classifySmall_correct
#print axioms ClockSpectra.Cost.small_and_lower
#print axioms ClockSpectra.Binary.classify_correct
#print axioms ClockSpectra.Binary.Correction.correction
#print axioms ClockSpectra.Prune.remaining
#print axioms ClockSpectra.OneCopy.settled
#print axioms ClockSpectra.Profile.coupled_correct
#print axioms ClockSpectra.Opposite.analyze_sound
#print axioms ClockSpectra.Same.analyze_sound
#print axioms ClockSpectra.Eraser.withEraser_correct
#print axioms ClockSpectra.Cost.exact_costs
#print axioms ClockSpectra.NonErase.classify_correct
#print axioms ClockSpectra.NonErase.closedSingleton_correct
#print axioms ClockSpectra.NonErase.closedCheck_complete
#print axioms ClockSpectra.Singleton.analyze_complete
#print axioms ClockSpectra.Trace.trace_odd
#print axioms ClockSpectra.Extra.check_sound
#print axioms ClockSpectra.Stationary.descent
#print axioms ClockSpectra.Trace.parity_descent
#print axioms ClockSpectra.Trace.fixes_iff
#print axioms ClockSpectra.Trace.finite_even
#print axioms ClockSpectra.Trace.depth_sharp
#print axioms ClockSpectra.Trace.depth_witness
#print axioms ClockSpectra.Trace.depth_exact
#print axioms ClockSpectra.Trace.uniform_bound
#print axioms ClockSpectra.Exceptional.fixed_color
#print axioms ClockSpectra.Exceptional.positive_verified
#print axioms ClockSpectra.Exceptional.positive_length
#print axioms ClockSpectra.Exceptional.positive_pulse
#print axioms ClockSpectra.Exceptional.positive_class
#print axioms ClockSpectra.Exceptional.second
#print axioms ClockSpectra.Exceptional.size
#print axioms ClockSpectra.Lift.even
#print axioms ClockSpectra.Lift.Cert.sound
#print axioms ClockSpectra.Lift.liftCases_ok
#print axioms ClockSpectra.Lift.shortCases_ok
#print axioms ClockSpectra.Decision.ledger_sound
#print axioms ClockSpectra.Decision.coverage
#print axioms ClockSpectra.Decision.classifyConnected_correct
#print axioms ClockSpectra.Decision.solve_sound
#print axioms ClockSpectra.Decision.unresolved
#print axioms ClockSpectra.Decision.contains_correct
#print axioms ClockSpectra.Trace.Mixed.test_sound
#print axioms ClockSpectra.Trace.SplitDouble.recognize_sound
#print axioms ClockSpectra.EqualSplit.recognize_sound
#print axioms ClockSpectra.OddSink.check_sound
#print axioms ClockSpectra.Decision.Cap3.cover
#print axioms ClockSpectra.Decision.recognize_sound
#print axioms ClockSpectra.Decision.classifyThree_correct
#print axioms ClockSpectra.Decision.member_correct
#print axioms ClockSpectra.Decision.remaining
#print axioms ClockSpectra.Decision.affine_example

#print axioms ClockSpectra.OddGeneral.check_sound
#print axioms ClockSpectra.RadixGeneral.check_sound
#print axioms ClockSpectra.EqualAffine.recognize_sound
#print axioms ClockSpectra.Linear.check_iff
#print axioms ClockSpectra.Linear.hit_paths
#print axioms ClockSpectra.PeriodTable.build3
#print axioms ClockSpectra.PeriodTable.ShiftChart.classify_correct
#print axioms ClockSpectra.PeriodSource.complete
#print axioms ClockSpectra.Decision.classifySource_correct
#print axioms ClockSpectra.Decision.feeding_only
#print axioms ClockSpectra.Trace.Four.classify_correct
#print axioms ClockSpectra.DoubleLump.recognize_complete
#print axioms ClockSpectra.EqualLump.half_mark
#print axioms ClockSpectra.EqualLump.classify_correct
#print axioms ClockSpectra.Decision.pair_complete_of
#print axioms ClockSpectra.Profile.growth_counts
#print axioms ClockSpectra.Decision.pair_route
#print axioms ClockSpectra.Decision.ledger_unique
#print axioms ClockSpectra.Decision.total_of_odd
#print axioms ClockSpectra.EqualAffine.Relation.Z_true
#print axioms ClockSpectra.EqualAffine.Relation.square_zero
#print axioms ClockSpectra.EqualAffine.Relation.full
#print axioms ClockSpectra.EqualAffine.odd_complete
#print axioms ClockSpectra.Decision.total
#print axioms ClockSpectra.Decision.classify_correct
#print axioms ClockSpectra.Decision.accepts_correct
#print axioms ClockSpectra.Decision.classifyFinite_correct
#print axioms ClockSpectra.Decision.named_correct
#print axioms ClockSpectra.Decision.inverse_example
