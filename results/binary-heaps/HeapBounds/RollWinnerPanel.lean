import HeapBounds.RollTest

/-! Integer replay for the winner population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem winner_fee : check .winner .fee = true := by decide +kernel
theorem winner_reg : check .winner .reg = true := by decide +kernel
theorem winner_h0 : check .winner .h0 = true := by decide +kernel
theorem winner_h1 : check .winner .h1 = true := by decide +kernel
theorem winner_h2 : check .winner .h2 = true := by decide +kernel
theorem winner_a1 : check .winner .a1 = true := by decide +kernel
theorem winner_a2 : check .winner .a2 = true := by decide +kernel

theorem winner_ok (z : Field) : check .winner z = true := by
  cases z
  · exact winner_fee
  · exact winner_reg
  · exact winner_h0
  · exact winner_h1
  · exact winner_h2
  · exact winner_a1
  · exact winner_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

