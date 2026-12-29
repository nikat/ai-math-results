import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second1 : (output (.held 1)).eval (projection 2) = 38877961/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 1) 38877961 1699110 (by decide) (by decide +kernel)

theorem second2 : (output (.held 2)).eval (projection 2) = 18442/783 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 2) 18442 783 (by decide) (by decide +kernel)

theorem second3 : (output (.held 3)).eval (projection 2) = 79140701/3398220 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 1 (.held 3) 79140701 3398220 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
