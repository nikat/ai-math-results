import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second24 : (output (.held 24)).eval (projection 2) = 19678013/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 24) 19678013 849555 (by decide) (by decide +kernel)

theorem second25 : (output (.held 25)).eval (projection 2) = 19306523/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 25) 19306523 849555 (by decide) (by decide +kernel)

theorem second28 : (output (.held 28)).eval (projection 2) = 38890141/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 28) 38890141 1699110 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
