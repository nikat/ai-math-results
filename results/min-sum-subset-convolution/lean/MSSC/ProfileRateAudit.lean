import MSSC.ProfileRateCosts

/-! Kernel-checked vertex and tensor certificates for all seven designs. -/

namespace MSSC.Edition2.Profile
open Costs
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem check1 : audited first := by decide +kernel

theorem check2 : audited second := by decide +kernel

theorem check3 : audited third := by decide +kernel

theorem check4 : audited fourth := by decide +kernel

theorem check5 : audited fifth := by decide +kernel

theorem check6 : audited sixth := by decide +kernel

theorem check7 : audited seventh := by decide +kernel

theorem verified {D : Design} (h : D ∈ designs) : audited D := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7

end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.verified
