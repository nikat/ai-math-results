import MSSC.PackRefundPriceSuffix
import MSSC.PackRoundSchedule

/-! A zero prefix creates no matched pairs. Otherwise, the filter
scale cancels the full factor K from the suffix cuts. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering.Quota Masks
variable {D : Design} (s : Sample D) {c : ℕ}

theorem refund_moving (j : ℕ) :
    (s.K:ℝ) * (2^Rounds.tau s.n s.K s.t j - 1) ≤ 2^s.t * 2 * 2^Rounds.d s.n j := by
  by_cases zero : Rounds.tau s.n s.K s.t j = 0
  · simp only [zero,pow_zero,sub_self,mul_zero]
    positivity
  have h := Rounds.moving (Nat.pos_of_ne_zero zero)
  rw [Nat.pow_add,Nat.pow_succ] at h
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _))
  exact_mod_cast h

theorem refund_pairs (hc : 2 ≤ c) (localC : s.localChecks c)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots) (j : ℕ) :
    let u := Rounds.tau s.n s.K s.t j
    let price := (s.pattern slots ok u).pairPrice s.localZone
    s.A * (↑(price / 2^Rounds.d s.n j:ℕ):ℝ) ≤ 8 * (s.work2 * s.overhead c) := by
  intro u price
  have h := s.split_weight hc s.M_pos.le (mean_pos _).le s.localM_pos.le
    (s.donor_weight slots ok (u:=u) (Rounds.tau_le ..)) (s.local_donor_mean localC)
  have e := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self price (2^Rounds.d s.n j))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^Rounds.d s.n j by positivity)).mp
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left e s.A_pos.le)
  let x := (s.pattern slots ok u).weight s.localZone Join.sumPairs
  change s.A * (↑(x*s.cuts.length^s.b*ways s.d s.Y*ways (s.d-s.Y) s.X*s.sheet.cuts^s.b):ℝ) ≤ _
  rw [s.refund_reorder,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (by positivity)) s.A_pos.le)
  have := s.M_pos
  have := s.localM_pos
  have := s.Q_pos
  have := s.A_pos
  let rest := 4*s.A*(s.M*s.localM^s.b)*(s.Q^s.b*s.overhead c)*s.S
  have pos : 0 ≤ rest := by unfold rest; positivity
  calc
    _ = s.K * ((2:ℝ)^u-1) * rest := by unfold rest;ring
    _ ≤ 2^s.t * 2 * 2^Rounds.d s.n j * rest := mul_le_mul_of_nonneg_right (s.refund_moving j) pos
    _ = _ := by unfold rest work2 taskCount;ring

end
end MSSC.Edition2.Profile.Sample
