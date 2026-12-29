import HeapBounds.FaceBatch

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 170000

theorem right1left : (List.range 11).all (matchesAt .right1 .left) = true := by decide +kernel

theorem right1rest : (List.range 11).all (matchesAt .right1 .rest) = true := by decide +kernel

theorem right1rightLow : (List.range 11).all (matchesAt .right1 .rightLow) = true := by decide +kernel

theorem right1restLow : (List.range 11).all (matchesAt .right1 .restLow) = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
