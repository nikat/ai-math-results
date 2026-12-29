import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row9 : (output (.held 9)).eval twin = 274701851/35681310 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 9) 274701851 35681310 (by decide) (by decide +kernel)

theorem row18 : (output (.held 18)).eval twin = 924335353/107043930 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 18) 924335353 107043930 (by decide) (by decide +kernel)

theorem row19 : (output (.held 19)).eval twin = 881384323/107043930 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 19) 881384323 107043930 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
