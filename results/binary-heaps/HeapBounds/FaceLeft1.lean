import HeapBounds.FaceBatch

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 170000

theorem left1left : (List.range 11).all (matchesAt .left1 .left) = true := by decide +kernel

theorem left1rest : (List.range 11).all (matchesAt .left1 .rest) = true := by decide +kernel

theorem left1rightLow : (List.range 11).all (matchesAt .left1 .rightLow) = true := by decide +kernel

theorem left1restLow : (List.range 11).all (matchesAt .left1 .restLow) = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
