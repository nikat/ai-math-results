import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row4 : (output (.held 4)).eval twin = 138193738/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 4) 138193738 17840655 (by decide) (by decide +kernel)

theorem row6 : (output (.held 6)).eval twin = 134697208/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 6) 134697208 17840655 (by decide) (by decide +kernel)

theorem row8 : (output (.held 8)).eval twin = 1730951441/214087860 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 8) 1730951441 214087860 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
