import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem first24 : (output (.held 24)).eval (projection 1) = 12489998/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 24) 12489998 849555 (by decide) (by decide +kernel)

theorem first25 : (output (.held 25)).eval (projection 1) = 12118508/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 25) 12118508 849555 (by decide) (by decide +kernel)

theorem first28 : (output (.held 28)).eval (projection 1) = 24514111/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 28) 24514111 1699110 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
