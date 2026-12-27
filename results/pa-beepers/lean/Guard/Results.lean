import Guard.Projection

/-!
# Guard25 and Guard26

The two independent sentences refer to different events. Guard25 tests state 22
and bit 0 before the move. Guard26 tests entry into state 25 after the move.
Both are indexed by the same zero-based transition number.
-/
set_option autoImplicit false

namespace Guard
open BeeperPA

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem guard25_closed : (markedBeepsInfinitelyOftenForm M25 22 false).freeVars = [] := by
  decide +kernel
theorem guard26_closed : (Spec.beepsInfinitelyOftenForm M26 25).freeVars = [] := by
  decide +kernel

end

theorem guard25_infinite : MarkedBeepsInfinitelyOften M25 22 false :=
  marked_padded_worm_beeps_infinitely_often sim25

theorem guard25_true :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M25 22 false) :=
  marked_padded_worm_infinitely_often_sentence_true sim25

theorem guard25_independent :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M25 22 false) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M25 22 false)) :=
  marked_padded_worm_pa_independent_infinitely_often sim25

theorem guard26_infinite : Spec.BeepsInfinitelyOften M26 25 :=
  padded_worm_beeps_infinitely_often sim26

theorem guard26_true :
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyOftenForm M26 25) :=
  padded_worm_infinitely_often_sentence_true sim26

theorem guard26_independent :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M26 25) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M26 25)) :=
  padded_worm_pa_independent_infinitely_often sim26

/-- Both results with the two literal inputs, state counts, totality and event equivalence. -/
theorem certificate :
    Spec.parseMachine (include_str "../Guard25.tm") = some M25 ∧
    Spec.parseMachine (include_str "../Guard26.tm") = some M26 ∧
    M25.table.length = 25 ∧ M26.table.length = 26 ∧
    IsTotalMachine M25 ∧ IsTotalMachine M26 ∧
    (markedBeepsInfinitelyOftenForm M25 22 false).freeVars = [] ∧
    (Spec.beepsInfinitelyOftenForm M26 25).freeVars = [] ∧
    (∀ t, Spec.BeepAt M26 25 t ↔ MarkedBeepAt M25 22 false t) ∧
    MarkedBeepsInfinitelyOften M25 22 false ∧
    Spec.BeepsInfinitelyOften M26 25 ∧
    Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M25 22 false) ∧
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyOftenForm M26 25) ∧
    (¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M25 22 false) ∧
     ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M25 22 false))) ∧
    (¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M26 25) ∧
     ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M26 25))) := by
  exact ⟨parse_machine25, parse_machine26, m25_numStates, m26_numStates,
    total25, total26, guard25_closed, guard26_closed, beepAt_iff_marked, guard25_infinite, guard26_infinite,
    guard25_true, guard26_true, guard25_independent, guard26_independent⟩

end Guard
