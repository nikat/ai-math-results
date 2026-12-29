import HeapBounds.RollTest

/-! Integer replay for the picked population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem picked_fee : check .picked .fee = true := by decide +kernel
theorem picked_reg : check .picked .reg = true := by decide +kernel
theorem picked_h0 : check .picked .h0 = true := by decide +kernel
theorem picked_h1 : check .picked .h1 = true := by decide +kernel
theorem picked_h2 : check .picked .h2 = true := by decide +kernel
theorem picked_a1 : check .picked .a1 = true := by decide +kernel
theorem picked_a2 : check .picked .a2 = true := by decide +kernel

theorem picked_ok (z : Field) : check .picked z = true := by
  cases z
  · exact picked_fee
  · exact picked_reg
  · exact picked_h0
  · exact picked_h1
  · exact picked_h2
  · exact picked_a1
  · exact picked_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

