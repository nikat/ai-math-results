import HeapBounds.AdaptiveWeigh

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open Stake (V Slot)
set_option maxRecDepth 160000
set_option maxHeartbeats 50000000

def winnerV : V := V.scale (scale .winner / 4820500) ⟨3106998,2561778,23509773,39044763,0⟩

theorem winnerV_ok : confirms .winner winnerV = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
