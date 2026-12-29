import HeapBounds.RollTest

/-! Integer replay for the loser population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem loser_fee : check .loser .fee = true := by decide +kernel
theorem loser_reg : check .loser .reg = true := by decide +kernel
theorem loser_h0 : check .loser .h0 = true := by decide +kernel
theorem loser_h1 : check .loser .h1 = true := by decide +kernel
theorem loser_h2 : check .loser .h2 = true := by decide +kernel
theorem loser_a1 : check .loser .a1 = true := by decide +kernel
theorem loser_a2 : check .loser .a2 = true := by decide +kernel

theorem loser_ok (z : Field) : check .loser z = true := by
  cases z
  · exact loser_fee
  · exact loser_reg
  · exact loser_h0
  · exact loser_h1
  · exact loser_h2
  · exact loser_a1
  · exact loser_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

