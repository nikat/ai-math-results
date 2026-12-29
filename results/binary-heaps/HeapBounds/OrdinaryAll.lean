import HeapBounds.OrdinaryCheck
import HeapBounds.OrdinaryLedger

namespace HeapBounds.Truncation.Concrete.Count.Serial.Plain
open Boundary
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 45000000
set_option Elab.async false

theorem verified : Reduce.Short.ordinaryRows.all (test table denominator) = true := by
  decide +kernel

theorem ordinary (h : Valid table denominator) : Execute.ordinaryCheck = true := by
  apply (Reduce.Short.base_iff Erase.one (Reduce.Short.twice Erase.one)).mpr
  exact List.all_eq_true.mpr fun e he => h.of_test e (List.all_eq_true.mp verified e he)

end
end HeapBounds.Truncation.Concrete.Count.Serial.Plain

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Plain.ordinary
