import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row30 : (output (.held 30)).eval twin = 131713108/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 30) 131713108 17840655 (by decide) (by decide +kernel)

theorem row31 : (output (.held 31)).eval twin = 131627848/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 31) 131627848 17840655 (by decide) (by decide +kernel)

theorem row33 : (output (.held 33)).eval twin = 271437611/35681310 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 33) 271437611 35681310 (by decide) (by decide +kernel)

theorem row34 : (output (.held 34)).eval twin = 133865923/17840655 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value (.held 34) 133865923 17840655 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
