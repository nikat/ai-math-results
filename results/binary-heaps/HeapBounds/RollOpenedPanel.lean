import HeapBounds.RollTest

/-! Integer replay for the opened population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem opened_fee : check .opened .fee = true := by decide +kernel
theorem opened_reg : check .opened .reg = true := by decide +kernel
theorem opened_h0 : check .opened .h0 = true := by decide +kernel
theorem opened_h1 : check .opened .h1 = true := by decide +kernel
theorem opened_h2 : check .opened .h2 = true := by decide +kernel
theorem opened_a1 : check .opened .a1 = true := by decide +kernel
theorem opened_a2 : check .opened .a2 = true := by decide +kernel

theorem opened_ok (z : Field) : check .opened z = true := by
  cases z
  · exact opened_fee
  · exact opened_reg
  · exact opened_h0
  · exact opened_h1
  · exact opened_h2
  · exact opened_a1
  · exact opened_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

