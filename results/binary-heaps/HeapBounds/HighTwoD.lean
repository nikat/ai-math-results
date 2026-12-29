import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second9 : (output (.held 9)).eval (projection 2) = 39103291/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 9) 39103291 1699110 (by decide) (by decide +kernel)

theorem second18 : (output (.held 18)).eval (projection 2) = 40264219/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 18) 40264219 1699110 (by decide) (by decide +kernel)

theorem second19 : (output (.held 19)).eval (projection 2) = 39791113/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 19) 39791113 1699110 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
