import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem first9 : (output (.held 9)).eval (projection 1) = 24727261/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 9) 24727261 1699110 (by decide) (by decide +kernel)

theorem first18 : (output (.held 18)).eval (projection 1) = 25888189/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 18) 25888189 1699110 (by decide) (by decide +kernel)

theorem first19 : (output (.held 19)).eval (projection 1) = 25415083/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 19) 25415083 1699110 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
