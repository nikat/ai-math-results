import HeapBounds.SerialCheck

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Every retained entry, including the zero-weight auxiliary row,
is checked against the adaptive and control integer recurrences. -/
set_option maxRecDepth 90000
set_option maxHeartbeats 30000000

theorem verified : Reduce.Short.normalizedRows.all test = true := by decide +kernel

theorem normalized (h : Valid table denominator) : Reduce.Short.normalized = true :=
  List.all_eq_true.mpr fun e he => of_test h e (List.all_eq_true.mp verified e he)

theorem adaptive (h : Valid table denominator) : Execute.adaptiveCheck = true :=
  let g := Reduce.Short.twice Erase.one
  (Reduce.Short.alt_iff Erase.one g Adaptive.all_high).mpr
    (Reduce.Short.restore Erase.one g (normalized h))

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.adaptive

end
end HeapBounds.Truncation.Concrete.Count.Serial
