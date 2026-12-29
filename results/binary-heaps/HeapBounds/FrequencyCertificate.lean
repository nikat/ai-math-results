import HeapBounds.FrequencyCalc

/-! Exact finite tests for the four masses before conditioning. The
same unconditional scale is used for all four observable classes. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

def frequencies :=
  check (result false 0) 4948879257710299 6950501947265625 &&
  check (result false 1) 2141982283703 11120803115625 &&
  check (result true 0) 135655896545568499 333624093468750000 &&
  check (result true 1) 100268871614816837 333624093468750000

theorem frequency {b : Bool} {i a d : ℕ} {q : ℝ}
    (h : check (result b i) a d = true) (hd : 0 < d)
    (hq : (a:ℝ)/d = q * Pricing.v) : classMass b i = q := by
  have hv : 0 < Pricing.v := by norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]
  have hp : 0 < law63.probability scoreV := scoreV_probability.symm ▸ hv
  apply mul_right_cancel₀ hv.ne'
  have e := normalized hp b i
  rw [scoreV_probability,← result_val,checked h hd,hq] at e
  exact e

theorem classes (h : frequencies = true) : VisitClasses := by
  simp only [frequencies,Bool.and_eq_true] at h
  refine ⟨frequency (q:=l₀) h.1.1.1 (by decide) ?_,
    frequency (q:=l₁) h.1.1.2 (by decide) ?_,
    frequency (q:=r₀) h.1.2 (by decide) ?_,
    frequency (q:=r₁) h.2 (by decide) ?_⟩
  all_goals norm_num [l₀,l₁,r₀,r₁,Pricing.v,Pricing.t,Pricing.x,Pricing.z]

end
end HeapBounds.Truncation.Concrete.Count
#print axioms HeapBounds.Truncation.Concrete.Count.classes
