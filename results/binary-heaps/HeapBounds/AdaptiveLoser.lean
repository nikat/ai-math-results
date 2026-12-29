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

def loserV : V := V.scale (scale .loser / 186794375) ⟨2049375,1464277,11711152,21958027,0⟩

theorem loserV_ok : confirms .loser loserV = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
