import HeapBounds.HighPrice

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem first1 : (output (.held 1)).eval (projection 1) = 24501931/1699110 := by
  simpa only [Nat.cast_ofNat] using row_value 1 (.held 1) 24501931 1699110 (by decide) (by decide +kernel)

theorem first2 : (output (.held 2)).eval (projection 1) = 2564311/169911 := by
  simpa only [Nat.cast_ofNat] using row_value 1 (.held 2) 2564311 169911 (by decide) (by decide +kernel)

theorem first3 : (output (.held 3)).eval (projection 1) = 50388641/3398220 := by
  simpa only [Nat.cast_ofNat] using row_value 1 (.held 3) 50388641 3398220 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
