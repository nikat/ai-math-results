import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row0 : (output (.held 0)).eval twin = 136382833/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 0) 136382833 17840655 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
