import MSSC.PackRefundPriceSuffix

/-! The left list uses the discounted local mean. The right list
and the loop over all keys both fit the fifth finite work charge. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering.Quota Masks
variable {D : Design} (s : Sample D) {c u : ℕ} (slots : List ℕ)
    (ok : (List.range s.n).Perm slots)

private theorem full_prefix {t : ℕ} {x a b : ℝ} (hu : u ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ (2^u-1)*4*a*b) : x ≤ 2^t*4*a*b := by
  apply h.trans
  gcongr
  exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hu)

theorem refund_left (hc : 2 ≤ c) (localC : s.localChecks c) (hu : u ≤ s.t) :
    s.A * (s.pattern slots ok u).leftPrice s.localZone ≤
      4 * (s.work3 * s.overhead c) := by
  let x := (s.pattern slots ok u).weight s.localZone Join.sumLeft
  change s.A * (↑(x*s.cuts.length^s.b*ways s.d s.Y*ways (s.d-s.Y) s.X*s.sheet.cuts^s.b):ℝ) ≤ _
  rw [s.refund_reorder,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have h := s.split_weight hc s.R_pos.le (mean_pos _).le s.discounted_pos.le
    (s.left_weight slots ok hu) (s.local_left_mean localC)
  have := s.R_pos
  have := s.discounted_pos
  have := s.Q_pos
  have q := full_prefix hu (by positivity) (by positivity) h
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right q (by positivity)) s.A_pos.le)
  unfold work3 taskCount discounted
  exact le_of_eq (by ring)

theorem refund_right (hc : 2 ≤ c) (hu : u ≤ s.t) :
    s.A * (s.pattern slots ok u).rightPrice s.localZone ≤
      4 * (s.work5 * s.overhead c) := by
  let x := (s.pattern slots ok u).weight s.localZone Join.sumRight
  change s.A * (↑(x*s.cuts.length^s.b*ways s.d s.Y*s.sheet.cuts^s.b):ℝ) ≤ _
  rw [Nat.mul_assoc _ (ways s.d s.Y),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have h := s.split_weight hc (by positivity) (mean_pos _).le (by positivity)
    (s.right_weight slots ok hu) s.local_right_mean
  rw [s.refund_power] at h
  have := s.Q_pos
  have p := Nat.cast_le (α:=ℝ) |>.mpr s.refund_right_suffix
  have q := full_prefix hu (by positivity) (by positivity) h
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul q p (by positivity) (by positivity)) s.A_pos.le)
  rw [work5,taskCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem refund_all_keys (hc : 2 ≤ c) (hu : u ≤ s.t) :
    s.A * (s.pattern slots ok u).keys ≤ s.work5 * s.overhead c := by
  have e : s.overhead c = (s.factorPoly c)^s.b := Nat.pow_mul ..
  have cut := pow_le_pow_left₀ (Nat.cast_nonneg _) (s.cut_bound hc) s.b
  rw [mul_pow,← Nat.cast_pow (s.factorPoly c),← e] at cut
  have a : (↑(2^u-1:ℕ):ℝ) ≤ 2^s.t := by
    exact_mod_cast (Nat.sub_le (2^u) 1).trans (Nat.pow_le_pow_right (by decide) hu)
  have b : (2:ℝ)^s.mp ≤ (5/2)^s.mp := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [s.refund_keys slots ok u,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have := s.Q_pos
  have t := mul_le_mul (mul_le_mul a cut (by positivity) (by positivity)) b
    (by positivity) (by positivity)
  have p := Nat.cast_le (α:=ℝ) |>.mpr s.refund_right_suffix
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul t p (by positivity) (by positivity)) s.A_pos.le)
  rw [work5,taskCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end MSSC.Edition2.Profile.Sample
