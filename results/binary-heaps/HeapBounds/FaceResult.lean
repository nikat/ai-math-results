import HeapBounds.FaceBatch

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open ScoreRoll (Kind source group afterLow seen)

theorem result (s : Source) (c : Kind) (i : ℕ) (hi : i ≤ 10) (z : Col)
    (h : matchesAt s c i = true) :
    (items s c i z : ℝ) = Hist.size (group c) * source c i (focus s (value (tag z))) := by
  have w := of_decide_eq_true h
  have nz : (one:ℝ) ≠ 0 := by norm_num [one,Roll.Small.scale]
  apply mul_left_cancel₀ nz
  change (one:ℝ)*val z (tally s c i) = _
  rw [← mul_ok]
  unfold scan at w
  split at w
  · rename_i e
    rw [batch_ok (view s) (focus s (value (tag z))) z (fun x n => view_ok s x n z) _ w,
      ScoreRoll.filtered c i e]
  · rename_i e
    have a : i = 10 := by omega
    subst i
    have eq : source c 10 (focus s (value (tag z))) =
        Hist.value (group c) (seen (afterLow c) 10 (focus s (value (tag z)))) := by
      cases c <;> rfl
    rw [eq,Hist.formula]
    exact batch_ok _ _ _ (fun x n => take_ok s (afterLow c) x n z) _ w

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
