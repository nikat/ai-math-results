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

def v3 : V := V.scale (scale .loser / 186794375) ⟨2049375,5016527,15263402,0,0⟩

def v3_0 : V := V.scale (scale .loser / 7471775000) ⟨16021365,40715501,120822326,0,0⟩
theorem v3_part0 : rangeTest false .loser 0 4 v3_0 = true := by decide +kernel

def v3_1 : V := V.scale (scale .loser / 67245975000) ⟨154350165,384575161,1156325986,0,0⟩
theorem v3_part1 : rangeTest false .loser 4 18 v3_1 = true := by decide +kernel

def v3_2 : V := V.scale (scale .loser / 33622987500) ⟨108677265,273417086,816803411,0,0⟩
theorem v3_part2 : rangeTest false .loser 18 28 v3_2 = true := by decide +kernel

def v3_3 : V := V.scale (scale .loser / 33622987500) ⟨110939010,254050439,808745489,0,0⟩
theorem v3_part3 : rangeTest false .loser 28 36 v3_3 = true := by decide +kernel

theorem v3_ok : Charged false .loser 0 36 v3 := by
  have e : (V.add (V.add v3_0 v3_1) (V.add v3_2 v3_3)).same v3 = true := by decide +kernel
  have c0 := charge_range _ _ v3_part0
  have c1 := charge_range _ _ v3_part1
  have c2 := charge_range _ _ v3_part2
  have c3 := charge_range _ _ v3_part3
  have c01 := join _ _ (by decide) (by decide) c0 c1
  have c23 := join _ _ (by decide) (by decide) c2 c3
  rw [← V.eq e]
  exact join _ _ (m:=18) (by decide) (by decide) c01 c23


theorem Y00 : Y (W 0 0) = 5016527/186794375 := by
  exact tested false .loser v3_ok (.rate false false) 5016527 186794375 (by decide) (by decide +kernel)

theorem Y10 : Y (W 1 0) = 15263402/186794375 := by
  exact tested false .loser v3_ok (.rate false true) 15263402 186794375 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
