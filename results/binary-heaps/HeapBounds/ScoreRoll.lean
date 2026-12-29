import HeapBounds.ScoreRollMatch
import HeapBounds.ScoreRollAll
import HeapBounds.ScoreRollBegin
import HeapBounds.ScoreRollEnd

/-! The complete one-coordinate moment table, including all scores at
least ten in the last bin. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


theorem below (c : Kind) (i a : ℕ) (hi : i < 10) (ha : a ≤ 2) (z : Tag) :
    (table c i a z : ℝ) = denom * source c i (advance (Serial.value z) a) := by
  cases a with
  | zero => exact begin_ok c i hi z (baseCheck c i hi)
  | succ m => exact positive_ok c i hi z m (by omega) (laterCheck c i hi)

theorem exact (c : Kind) (i a : ℕ) (hi : i ≤ 10) (ha : a ≤ 2) (z : Tag) :
    (table c i a z : ℝ) = denom * source c i (advance (Serial.value z) a) := by
  rcases hi.eq_or_lt with h|h
  · subst i
    have e := sum_ok c a ha z
    have m : (∑ i ∈ Finset.range 10, (table c i a z:ℝ)) =
        (denom:ℝ) * ∑ i ∈ Finset.range 10, source c i (advance (Serial.value z) a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => below c i a (Finset.mem_range.mp hi) ha z
    rw [Finset.sum_range_succ _ 10,Finset.sum_range_succ _ 10,m,mul_add] at e
    exact add_left_cancel e
  · exact below c i a h ha z

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll.exact
