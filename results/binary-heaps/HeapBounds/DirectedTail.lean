import HeapBounds.DirectedFocus

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 110000
set_option Elab.async false

theorem right_t0 : check .right .t0 = true := by decide +kernel

theorem rest_t0 : check .rest .t0 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
