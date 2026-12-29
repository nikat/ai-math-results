import HeapBounds.HighChecks

/-! # Normalization of the high comparison anchor -/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Execute
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem anchor_one : up 1 Closing.fixed = 7 := by
  have e := value_check (upValue 1 Closing.fixed) (i := 7) (j := 1) (by decide) (by decide +kernel)
  norm_num at e
  exact e

theorem anchor_two : up 2 Closing.fixed = 12 := by
  have e := value_check (upValue 2 Closing.fixed) (i := 12) (j := 1) (by decide) (by decide +kernel)
  norm_num at e
  exact e

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.sound
#print axioms HeapBounds.Truncation.Concrete.Count.High.anchor_two
