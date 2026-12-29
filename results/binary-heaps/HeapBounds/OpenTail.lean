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

def v4 : V := V.scale (scale .picked / 60) ⟨60,727,1027,1027,1327⟩

theorem v4_ok : confirms true .picked v4 = true := by decide +kernel

theorem L01 : L (W 0 1) = 727/60 := by
  exact certify true v4_ok (.rate false false) 727 60 (by decide) (by decide +kernel)

theorem L02 : L (W 0 2) = 1027/60 := by
  exact certify true v4_ok (.rate false true) 1027 60 (by decide) (by decide +kernel)

theorem L11 : L (W 1 1) = 1027/60 := by
  exact certify true v4_ok (.rate true false) 1027 60 (by decide) (by decide +kernel)

theorem L12 : L (W 1 2) = 1327/60 := by
  exact certify true v4_ok (.rate true true) 1327 60 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
