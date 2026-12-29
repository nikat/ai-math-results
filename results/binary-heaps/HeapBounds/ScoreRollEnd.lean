import HeapBounds.ScoreRollPanel

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


set_option maxRecDepth 120000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 8192

theorem laterleft : (List.range 10).all (all1 .left) = true := by decide +kernel
theorem laterrest : (List.range 10).all (all1 .rest) = true := by decide +kernel
theorem laterrightLow : (List.range 10).all (all1 .rightLow) = true := by decide +kernel
theorem laterrestLow : (List.range 10).all (all1 .restLow) = true := by decide +kernel

theorem laterCheck (c : Kind) (i : ℕ) (hi : i < 10) : all1 c i = true := by
  have e : (List.range 10).all (all1 c) = true := by
    cases c
    · exact laterleft
    · exact laterrest
    · exact laterrightLow
    · exact laterrestLow
  exact List.all_eq_true.mp e i (List.mem_range.mpr hi)

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
