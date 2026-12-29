import HeapBounds.RollRows

/-! Unnormalized moments after a positive number of low visits.
The final age for the two high observations is one beyond the table
of user-facing low words. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


abbrev Outcomes := Serial.Hist.Group → Field → ℕ → ℤ

def Settled (v : Outcomes) (d : ℤ) := ∀ g z i, i ≤ 8 →
  (v g z i : ℝ) = d * Serial.Hist.eval (Serial.advance (observe z) (i+1)) (Serial.Hist.rows g)

end
end HeapBounds.Truncation.Concrete.Count.Roll

