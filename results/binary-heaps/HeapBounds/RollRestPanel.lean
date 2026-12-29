import HeapBounds.RollTest

/-! Integer replay for the rest population at all nine positive ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 150000
set_option Elab.async false


namespace Wide

theorem rest_fee : check .rest .fee = true := by decide +kernel
theorem rest_reg : check .rest .reg = true := by decide +kernel
theorem rest_h0 : check .rest .h0 = true := by decide +kernel
theorem rest_h1 : check .rest .h1 = true := by decide +kernel
theorem rest_h2 : check .rest .h2 = true := by decide +kernel
theorem rest_a1 : check .rest .a1 = true := by decide +kernel
theorem rest_a2 : check .rest .a2 = true := by decide +kernel

theorem rest_ok (z : Field) : check .rest z = true := by
  cases z
  · exact rest_fee
  · exact rest_reg
  · exact rest_h0
  · exact rest_h1
  · exact rest_h2
  · exact rest_a1
  · exact rest_a2

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

