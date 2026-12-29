import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second30 : (output (.held 30)).eval (projection 2) = 19279118/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 30) 19279118 849555 (by decide) (by decide +kernel)

theorem second31 : (output (.held 31)).eval (projection 2) = 19279118/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 31) 19279118 849555 (by decide) (by decide +kernel)

theorem second33 : (output (.held 33)).eval (projection 2) = 38835331/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 33) 38835331 1699110 (by decide) (by decide +kernel)

theorem second34 : (output (.held 34)).eval (projection 2) = 19385693/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 34) 19385693 849555 (by decide) (by decide +kernel)

theorem second100 : (output .mixed).eval (projection 2) = 44759/1953 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 .mixed 44759 1953 (by decide) (by decide +kernel)

theorem second101 : (output .same).eval (projection 2) = 45256/1953 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 .same 45256 1953 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
