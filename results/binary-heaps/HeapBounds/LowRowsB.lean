import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row1 : (output (.held 1)).eval twin = 271080041/35681310 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 1) 271080041 35681310 (by decide) (by decide +kernel)

theorem row2 : (output (.held 2)).eval twin = 456108634/53521965 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 2) 456108634 53521965 (by decide) (by decide +kernel)

theorem row3 : (output (.held 3)).eval twin = 1741065191/214087860 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 3) 1741065191 214087860 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
