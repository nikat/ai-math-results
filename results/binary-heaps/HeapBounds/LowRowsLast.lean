import HeapBounds.LowPull

namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem row101 : (output .same).eval twin = 991724/123039 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value .same 991724 123039 (by decide) (by decide +kernel)

theorem row100 : (output .mixed).eval twin = 44963/5859 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value .mixed 44963 5859 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.Low
