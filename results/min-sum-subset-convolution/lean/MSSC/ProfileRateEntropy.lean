import MSSC.ProfileRateLog

/-! Homogeneous entropy of a profile, with zero coordinates allowed.
All logarithms have base two. Tangent comparison proves superadditivity
and the interpolation estimate also on the boundary of the domain. -/

namespace MSSC.Edition2.Profile
noncomputable section

def H (a b c : ℝ) : ℝ :=
  a*lg ((a+b+c)/a) + b*lg ((a+b+c)/b) + c*lg ((a+b+c)/c)

def tangent (a b c u v w : ℝ) : ℝ :=
  a*lg ((u+v+w)/u) + b*lg ((u+v+w)/v) + c*lg ((u+v+w)/w)

private theorem part {a s u t : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hs : 0 < s) (ht : 0 < t)
    (support : 0 < a → 0 < u) :
    a*lg (s/a) - a*lg (t/u) ≤ (s*u/t - a) / Real.log 2 := by
  rcases ha.eq_or_lt with e|pa
  · rw [← e,zero_mul,zero_mul,sub_zero,sub_zero]
    exact div_nonneg (by positivity) logTwo.le
  have pu := support pa
  have z := Real.log_le_sub_one_of_pos (by positivity : 0 < (s/a)/(t/u))
  rw [Real.log_div (by positivity) (by positivity)] at z
  have k : a*((s/a)/(t/u)-1) = s*u/t-a := by field_simp
  unfold lg
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← mul_sub,← k]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z ha) logTwo.le

theorem H_le_tangent {a b c u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (au : 0 < a → 0 < u) (bv : 0 < b → 0 < v) (cw : 0 < c → 0 < w) :
    H a b c ≤ tangent a b c u v w := by
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0
  · simp [H,tangent,h.1,h.2.1,h.2.2]
  have hs : 0 < a+b+c := by by_contra! bad; exact h ⟨by linarith,by linarith,by linarith⟩
  have ht : 0 < u+v+w := by
    by_contra! bad
    exact h ⟨le_antisymm (le_of_not_gt (fun q => by linarith [au q])) ha,
      le_antisymm (le_of_not_gt (fun q => by linarith [bv q])) hb,
      le_antisymm (le_of_not_gt (fun q => by linarith [cw q])) hc⟩
  have h₁ := part ha hu hs ht au
  have h₂ := part hb hv hs ht bv
  have h₃ := part hc hw hs ht cw
  have z : (a+b+c)*u/(u+v+w)+(a+b+c)*v/(u+v+w)+(a+b+c)*w/(u+v+w) = a+b+c := by
    rw [← add_div,← add_div,← mul_add,← mul_add,mul_div_cancel_right₀ _ ht.ne']
  have e : ((a+b+c)*u/(u+v+w) - a) / Real.log 2 +
      ((a+b+c)*v/(u+v+w) - b) / Real.log 2 +
      ((a+b+c)*w/(u+v+w) - c) / Real.log 2 = 0 := by
    rw [← add_div,← add_div]
    exact div_eq_zero_iff.mpr (.inl (by linarith only [z]))
  unfold H tangent
  linarith only [e,h₁,h₂,h₃]

theorem H_add {a b c u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    H a b c + H u v w ≤ H (a+u) (b+v) (c+w) := by
  have hp := add_nonneg ha hu
  have hq := add_nonneg hb hv
  have hr := add_nonneg hc hw
  refine (add_le_add (H_le_tangent ha hb hc hp hq hr (by intro; linarith)
    (by intro; linarith) (by intro; linarith)) (H_le_tangent hu hv hw hp hq hr
    (by intro; linarith) (by intro; linarith) (by intro; linarith))).trans_eq ?_
  unfold tangent H
  ring

theorem H_scale (k a b c : ℝ) :
    H (k*a) (k*b) (k*c) = k*H a b c := by
  by_cases h : k = 0
  · simp [h,H]
  unfold H
  rw [← mul_add,← mul_add,mul_div_mul_left _ _ h,mul_div_mul_left _ _ h,
    mul_div_mul_left _ _ h]
  ring

end
end MSSC.Edition2.Profile
