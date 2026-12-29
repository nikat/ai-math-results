import HeapBounds.RollTest

/-! Integer replay for the right population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem right_fee : check .right .fee = true := by decide +kernel
theorem right_reg : check .right .reg = true := by decide +kernel
theorem right_h0 : check .right .h0 = true := by decide +kernel
theorem right_h1 : check .right .h1 = true := by decide +kernel
theorem right_h2 : check .right .h2 = true := by decide +kernel
theorem right_a1 : check .right .a1 = true := by decide +kernel
theorem right_a2 : check .right .a2 = true := by decide +kernel

theorem right_ok (z : Field) : check .right z = true := by
  cases z
  · exact right_fee
  · exact right_reg
  · exact right_h0
  · exact right_h1
  · exact right_h2
  · exact right_a1
  · exact right_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

