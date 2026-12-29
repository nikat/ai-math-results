import HeapBounds.OpenMatrix

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open Stake (V Slot)
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000

def v2 : V := V.scale (scale .winner / 72307500) ⟨46604970,242061137,475085987,0,0⟩

theorem v2_ok : confirms false .winner v2 = true := by decide +kernel

theorem X00 : X (W 0 0) = 242061137/72307500 := by
  exact certify false v2_ok (.rate false false) 242061137 72307500 (by decide) (by decide +kernel)

theorem X10 : X (W 1 0) = 475085987/72307500 := by
  exact certify false v2_ok (.rate false true) 475085987 72307500 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
