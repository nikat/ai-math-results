import HeapBounds.StakeWitness

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem first_correct : first = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Stake
