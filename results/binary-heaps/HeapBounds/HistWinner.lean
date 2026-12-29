import HeapBounds.HistSmall

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 50000000
set_option maxRecDepth 120000

theorem winner : ok .winner = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
