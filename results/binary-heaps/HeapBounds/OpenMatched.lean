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

def v0 : V := V.scale (scale .picked / 3) ⟨3,14,29,0,0⟩

theorem v0_ok : confirms false .picked v0 = true := by decide +kernel

theorem L00 : L (W 0 0) = 14/3 := by
  exact certify false v0_ok (.rate false false) 14 3 (by decide) (by decide +kernel)

theorem L10 : L (W 1 0) = 29/3 := by
  exact certify false v0_ok (.rate false true) 29 3 (by decide) (by decide +kernel)

def v1 : V := V.scale (scale .opened / 313526250) ⟨12397500,22094939,86129939,0,0⟩

theorem v1_ok : confirms false .opened v1 = true := by decide +kernel

theorem R00 : R (W 0 0) = 22094939/313526250 := by
  exact certify false v1_ok (.rate false false) 22094939 313526250 (by decide) (by decide +kernel)

theorem R10 : R (W 1 0) = 86129939/313526250 := by
  exact certify false v1_ok (.rate false true) 86129939 313526250 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
