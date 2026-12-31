import MSSC.PackRefundPriceWeight

/-! Normalize the integer charge for a Cartesian power, keeping
the missing zero address explicit, and bound the three local means. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mask MSSC.Edition2.Binary

theorem record_mean {n m t b : ℕ} {u : Cost n} {v : Cost m}
    {A : Addr t → Addr (n+m*b)} (h : u.Charge v b A)
    {x : ℕ} (le : (x:ℤ) ≤ nonzero (fun a => (u.pair (v.repeated b)).records (A a))) :
    (x:ℝ) ≤ ((2:ℝ)^t-1) * 4 * (meanCost u * meanCost v^b) := by
  have h₁ := (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_right le (Int.natCast_nonneg (u.scale*v.scale^b)))
    (show (0:ℤ) ≤ 2^(n+m*b) by positivity)).trans h
  have h₂ := Int.cast_le (R:=ℝ) |>.mpr h₁
  push_cast at h₂
  have := u.positive
  have := v.positive
  rw [meanCost,meanCost,div_pow,div_mul_div_comm,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  rw [pow_add,pow_mul] at h₂
  apply le_trans _ h₂
  rw [mul_pow]
  exact le_of_eq (by ring)

private theorem special_mean {n r z : ℕ} (u : Cost n) (v : Cost r)
    (scale : v.scale = u.scale)
    (h : 2^n * v.score.total ≤ (2^r-1)*4*u.score.total + 2^n*↑(z*u.scale : ℕ)) :
    meanCost v ≤ 4*meanCost u + z/2^r := by
  have hx := Int.cast_le (R:=ℝ) |>.mpr h
  push_cast at hx
  have cap := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self ((2:ℝ)^r) zero_le_one)
      (show (0:ℝ) ≤ 4 by norm_num)) (total_pos u).le
  have p := u.positive
  rw [meanCost,meanCost,scale]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^n by positivity)).mp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans (hx.trans (add_le_add_left cap _))
  exact le_of_eq (by field_simp)

theorem right_mean (z : Zone) : meanCost z.R = (5/2)^z.n := by
  have hp : (0:ℝ) < (5/2)^z.n := by positivity
  have eq := (right_log z).trans (lg_pow_real (5/2) z.n).symm
  exact le_antisymm ((lg_le_iff (mean_pos z.R) hp).mp eq.le)
    ((lg_le_iff hp (mean_pos z.R)).mp eq.ge)

namespace Sample
variable {D : Design} (s : Sample D) {c : ℕ}

theorem local_donor_mean (h : s.localChecks c) :
    meanCost (s.localZone.localM s.r) ≤ 5*s.localM := by
  have e : meanCost (s.localZone.localM s.r) ≤ 4*s.localM + s.discounted :=
    special_mean s.localZone.M _ rfl (s.localZone.totals s.r).1
  have p : (1:ℝ) ≤ s.factorPoly c := by exact_mod_cast s.factor_pos c
  have q := (le_mul_of_one_le_right s.discounted_pos.le p).trans h.2.2.1.le
  linarith only [e,q]

theorem local_left_mean (h : s.localChecks c) :
    meanCost (s.localZone.localL s.r) ≤ 5*s.discounted := by
  have e : meanCost (s.localZone.localL s.r) ≤ 4*s.localR + s.discounted :=
    special_mean s.localZone.L _ rfl (s.localZone.totals s.r).2.1
  have p : (1:ℝ) ≤ s.factorPoly c := by exact_mod_cast s.factor_pos c
  have q := (le_mul_of_one_le_right s.localR_pos.le p).trans h.2.1.le
  linarith only [e,q]

theorem local_right_mean :
    meanCost (s.localZone.localR s.r) ≤ 5*(5/2)^s.localZone.n := by
  have e := special_mean s.localZone.R (s.localZone.localR s.r)
    rfl (s.localZone.totals s.r).2.2
  rw [right_mean,Nat.cast_pow,Nat.cast_ofNat] at e
  have q : (2:ℝ)^s.localZone.n / 2^s.r ≤ (5/2)^s.localZone.n :=
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  linarith only [e,q]

end Sample
end
end MSSC.Edition2.Profile
