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

def pickedV : V := V.scale (scale .picked / 1) ⟨1,0,7,12,0⟩

theorem picked_ok : confirms .picked pickedV = true := by decide +kernel

def openedV : V := V.scale (scale .opened / 34836250) ⟨1377500,65221,7180221,14295221,0⟩

theorem opened_ok : confirms .opened openedV = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
