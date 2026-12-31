import MSSC.PackRefundPriceMean

/-! The split cover and all three local mean estimates fit under
the original polynomial overhead, including the factor five. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
variable {D : Design} (s : Sample D) {c : ℕ}

theorem five_cuts (hc : 2 ≤ c) :
    5 * (s.cuts.length:ℝ) ≤ s.Q*s.factorPoly c := by
  have minsize : 20 ≤ s.L := (show 20 ≤ scale by decide).trans
    (Nat.le_mul_of_pos_left _ s.hN)
  have h : 5*(4*s.L+2) ≤ s.factorPoly c := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (show 0 < s.L+2 by omega) hc)
    nlinarith
  have a := s.left_pos
  have b := s.right_pos
  have e : 5*s.cuts.length * (s.left*s.right) ≤ s.factorPoly c * s.letter := by
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 5 s.cut_cost)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  rw [Q,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (s.letter:ℝ)]
  exact_mod_cast e

theorem split_weight (hc : 2 ≤ c) {u x : ℕ} {U V W : ℝ}
    (pu : 0 ≤ U) (pv : 0 ≤ V) (pw : 0 ≤ W)
    (h : (x:ℝ) ≤ (2^u-1)*4*(U*V^s.b)) (hv : V ≤ 5*W) :
    (x:ℝ) * (s.cuts.length:ℝ)^s.b ≤
      (2^u-1)*4*(U*W^s.b) * (s.Q^s.b * s.overhead c) := by
  have local_bound : V * (s.cuts.length:ℝ) ≤ W * (s.Q*s.factorPoly c) := by
    apply le_trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
    rw [mul_comm 5,mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.five_cuts hc) pw
  have p : 0 ≤ (2:ℝ)^u-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have e : s.overhead c = (s.factorPoly c)^s.b := Nat.pow_mul ..
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [mul_assoc _ (U * V ^ s.b),mul_assoc U,← mul_pow]
  have le := pow_le_pow_left₀ (by positivity) local_bound s.b
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le pu) (by positivity))
  rw [mul_pow,mul_pow,e,Nat.cast_pow]
  exact le_of_eq (by simp only [mul_assoc])

end
end MSSC.Edition2.Profile.Sample
