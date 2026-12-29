import HeapBounds.OpenParts

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open Stake (V Slot)
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000

def v5 : V := V.scale (scale .winner / 144615000) ⟨93209940,1164158771,1630208471,1630208471,2096258171⟩

def v5_0 : V := V.scale (scale .winner / 5784600000) ⟨570774420,7186311653,10040183753,10040183753,12894055853⟩
theorem v5_part0 : rangeTest true .winner 0 4 v5_0 = true := by decide +kernel

def v5_1 : V := V.scale (scale .winner / 17353800000) ⟨1395136740,17452087721,24427771421,24427771421,31403455121⟩
theorem v5_part1 : rangeTest true .winner 4 18 v5_1 = true := by decide +kernel

def v5_2 : V := V.scale (scale .winner / 17353800000) ⟨3741213630,47040222677,65746290827,65746290827,84452358977⟩
theorem v5_part2 : rangeTest true .winner 18 28 v5_2 = true := by decide +kernel

def v5_3 : V := V.scale (scale .winner / 17353800000) ⟨4336519170,53647807163,75330403013,75330403013,97012998863⟩
theorem v5_part3 : rangeTest true .winner 28 36 v5_3 = true := by decide +kernel

theorem v5_ok : Charged true .winner 0 36 v5 := by
  have e : (V.add (V.add v5_0 v5_1) (V.add v5_2 v5_3)).same v5 = true := by decide +kernel
  have c0 := charge_range _ _ v5_part0
  have c1 := charge_range _ _ v5_part1
  have c2 := charge_range _ _ v5_part2
  have c3 := charge_range _ _ v5_part3
  have c01 := join _ _ (by decide) (by decide) c0 c1
  have c23 := join _ _ (by decide) (by decide) c2 c3
  rw [← V.eq e]
  exact join _ _ (m:=18) (by decide) (by decide) c01 c23


theorem X01 : X (W 0 1) = 1164158771/144615000 := by
  exact tested true .winner v5_ok (.rate false false) 1164158771 144615000 (by decide) (by decide +kernel)

theorem X02 : X (W 0 2) = 1630208471/144615000 := by
  exact tested true .winner v5_ok (.rate false true) 1630208471 144615000 (by decide) (by decide +kernel)

theorem X11 : X (W 1 1) = 1630208471/144615000 := by
  exact tested true .winner v5_ok (.rate true false) 1630208471 144615000 (by decide) (by decide +kernel)

theorem X12 : X (W 1 2) = 2096258171/144615000 := by
  exact tested true .winner v5_ok (.rate true true) 2096258171 144615000 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
