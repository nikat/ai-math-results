import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem first4 : (output (.held 4)).eval (projection 1) = 12377333/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 4) 12377333 849555 (by decide) (by decide +kernel)

theorem first6 : (output (.held 6)).eval (projection 1) = 12237263/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 6) 12237263 849555 (by decide) (by decide +kernel)

theorem first8 : (output (.held 8)).eval (projection 1) = 50333831/3398220 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 8) 50333831 3398220 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
