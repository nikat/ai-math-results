import HeapBounds.ScoreRollCut

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
theorem shortLeft : check .left = true := by decide +kernel
theorem shortRest : check .rest = true := by decide +kernel
theorem shortRightLow : check .rightLow = true := by decide +kernel
theorem shortRestLow : check .restLow = true := by decide +kernel

theorem checked (c : Kind) : check c = true := by
  cases c
  · exact shortLeft
  · exact shortRest
  · exact shortRightLow
  · exact shortRestLow

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
