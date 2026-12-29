import HeapBounds.HighPull

namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem first30 : (output (.held 30)).eval (projection 1) = 12091103/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 30) 12091103 849555 (by decide) (by decide +kernel)

theorem first31 : (output (.held 31)).eval (projection 1) = 12091103/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 31) 12091103 849555 (by decide) (by decide +kernel)

theorem first33 : (output (.held 33)).eval (projection 1) = 24459301/1699110 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 33) 24459301 1699110 (by decide) (by decide +kernel)

theorem first34 : (output (.held 34)).eval (projection 1) = 12197678/849555 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 (.held 34) 12197678 849555 (by decide) (by decide +kernel)

theorem first100 : (output .mixed).eval (projection 1) = 9412/651 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 .mixed 9412 651 (by decide) (by decide +kernel)

theorem first101 : (output .same).eval (projection 1) = 28733/1953 := by
  simpa only [Nat.cast_ofNat] using Pull.row_value 0 .same 28733 1953 (by decide) (by decide +kernel)

end HeapBounds.Truncation.Concrete.Count.High
