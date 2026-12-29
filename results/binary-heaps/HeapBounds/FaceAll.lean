import HeapBounds.FaceLeft0
import HeapBounds.FaceLeft1
import HeapBounds.FaceRight0
import HeapBounds.FaceRight1
import HeapBounds.FaceResult
import HeapBounds.FaceContract

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false


theorem checks (s : Source) (h : exposed s = true) (c : ScoreRoll.Kind) :
    (List.range 11).all (matchesAt s c) = true := by
  cases s <;> try contradiction
  all_goals cases c
  · exact left0left
  · exact left0rest
  · exact left0rightLow
  · exact left0restLow
  · exact left1left
  · exact left1rest
  · exact left1rightLow
  · exact left1restLow
  · exact right0left
  · exact right0rest
  · exact right0rightLow
  · exact right0restLow
  · exact right1left
  · exact right1rest
  · exact right1rightLow
  · exact right1restLow

theorem items_ok : ItemsOk := by
  intro s h c i hi z
  exact result s c i hi z (List.all_eq_true.mp (checks s h c) i (List.mem_range.mpr (by omega)))


end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face.items_ok
