import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second4 : (output (.held 4)).eval (projection 2) = 19565348/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 4) 19565348 849555 (by decide) (by decide +kernel)

theorem second6 : (output (.held 6)).eval (projection 2) = 19425278/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 6) 19425278 849555 (by decide) (by decide +kernel)

theorem second8 : (output (.held 8)).eval (projection 2) = 79085891/3398220 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 8) 79085891 3398220 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
