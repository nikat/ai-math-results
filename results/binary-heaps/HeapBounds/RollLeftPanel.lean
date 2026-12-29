import HeapBounds.RollTest

/-! Integer replay for the left population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem left_fee : check .left .fee = true := by decide +kernel
theorem left_reg : check .left .reg = true := by decide +kernel
theorem left_h0 : check .left .h0 = true := by decide +kernel
theorem left_h1 : check .left .h1 = true := by decide +kernel
theorem left_h2 : check .left .h2 = true := by decide +kernel
theorem left_a1 : check .left .a1 = true := by decide +kernel
theorem left_a2 : check .left .a2 = true := by decide +kernel

theorem left_ok (z : Field) : check .left z = true := by
  cases z
  · exact left_fee
  · exact left_reg
  · exact left_h0
  · exact left_h1
  · exact left_h2
  · exact left_a1
  · exact left_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

