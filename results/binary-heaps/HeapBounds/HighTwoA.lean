import HeapBounds.HighPrice

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem second0 : (output (.held 0)).eval (projection 2) = 19452683/849555 := by
  simpa only [Nat.cast_ofNat] using row_value 2 (.held 0) 19452683 849555 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
