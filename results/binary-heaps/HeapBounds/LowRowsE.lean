import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row24 : (output (.held 24)).eval twin = 140004643/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 24) 140004643 17840655 (by decide) (by decide +kernel)

theorem row25 : (output (.held 25)).eval twin = 133313473/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 25) 133313473 17840655 (by decide) (by decide +kernel)

theorem row28 : (output (.held 28)).eval twin = 274638341/35681310 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 28) 274638341 35681310 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
