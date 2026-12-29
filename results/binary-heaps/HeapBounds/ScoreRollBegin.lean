import HeapBounds.ScoreRollFiltered

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


set_option maxRecDepth 100000
set_option maxHeartbeats 55000000

theorem baseleft : (List.range 10).all (all0 .left) = true := by decide +kernel
theorem baserest : (List.range 10).all (all0 .rest) = true := by decide +kernel
theorem baserightLow : (List.range 10).all (all0 .rightLow) = true := by decide +kernel
theorem baserestLow : (List.range 10).all (all0 .restLow) = true := by decide +kernel

theorem baseCheck (c : Kind) (i : ℕ) (hi : i < 10) : all0 c i = true := by
  have e : (List.range 10).all (all0 c) = true := by
    cases c
    · exact baseleft
    · exact baserest
    · exact baserightLow
    · exact baserestLow
  exact List.all_eq_true.mp e i (List.mem_range.mpr hi)

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
