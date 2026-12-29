import ClockSpectra.Total
import ClockSpectra.Classification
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
#print axioms ClockSpectra.Exceptional.second
#print axioms ClockSpectra.Exceptional.size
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
