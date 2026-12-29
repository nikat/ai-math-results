import HeapBounds.HistRows

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def ok (g : Group) := Stake.check (build g) fun r => same r (rows g)

theorem left : ok .left = true := by decide +kernel
theorem right : ok .right = true := by decide +kernel
theorem picked : ok .picked = true := by decide +kernel
theorem opened : ok .opened = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
