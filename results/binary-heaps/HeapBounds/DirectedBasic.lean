import HeapBounds.DirectedFocus

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 110000
set_option Elab.async false

theorem right_unit : check .right .unit = true := by decide +kernel
theorem right_h0 : check .right .h0 = true := by decide +kernel
theorem right_h1 : check .right .h1 = true := by decide +kernel
theorem right_h2 : check .right .h2 = true := by decide +kernel

theorem rest_unit : check .rest .unit = true := by decide +kernel
theorem rest_h0 : check .rest .h0 = true := by decide +kernel
theorem rest_h1 : check .rest .h1 = true := by decide +kernel
theorem rest_h2 : check .rest .h2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
