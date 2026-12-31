import MSSC.PackRefundPriceBudget

/-! Pay once for the dispatch and the correction on each order,
including scans of the mask and cell arrays and loop setup. -/
namespace MSSC.Edition2.Profile
noncomputable section
variable {D : Design} {c digit k : ℕ}

namespace Sample
variable (s : Sample D)

def passCost (digit : ℕ) := s.dispatchPrice digit + s.refundPrice + 2^s.n + s.C + 1

theorem pass_floor (digit : ℕ) : 2^s.n ≤ s.passCost digit := by unfold passCost; have := Nat.two_pow_pos s.n; omega

theorem pass_dispatch (digit : ℕ) : s.dispatchPrice digit ≤ s.passCost digit := by
  unfold passCost; have := Nat.two_pow_pos s.n; omega

theorem pass_refund (digit : ℕ) : s.refundPrice ≤ s.passCost digit := by
  unfold passCost; have := Nat.two_pow_pos s.n; omega

theorem pass_cells (digit : ℕ) : s.C ≤ s.passCost digit := by unfold passCost; have := Nat.two_pow_pos s.n; omega

theorem menu_C {d : ℕ} (sized : s.Sized c d) (pos : 0 < k)
    (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.C ≤ s.n^s.height k * 2^(s.n/k) * budget D.timeRate d s.n := by
  apply s.menu_charge pos large
  have u : s.A ≤ s.taskCount := le_mul_of_one_le_right s.A_pos.le (one_le_pow₀ s.Q_one)
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans sized.2.2.2.2.2.1.le

end Sample

namespace Fixed
variable (F : Fixed D c digit) {s : Sample D}

theorem menu_price (k : ℕ) (same : s.N = F.base.N) :
    s.n^s.height k * 2^(s.n/k) * budget D.timeRate F.degree s.n ≤ F.dispatchTime k s.n := by
  have ht : s.height k = F.base.height k := by rw [Sample.height,Sample.kind,same]; rfl
  rw [dispatchTime,budget_add,budget_add]
  rw [ht,Nat.pow_add 2,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _))
  rw [Nat.mul_comm (2^(s.n/k)) (budget D.timeRate F.degree s.n),← Nat.mul_assoc]
  apply Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem menu_masks (pos : 0 < k) (same : s.N = F.base.N) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * 2^(s.n+s.k0) ≤ F.dispatchTime k s.n :=
  (s.menu_width (F.sized s same) pos large).trans (F.menu_price k same)

theorem pass_time (hc : 2 ≤ c) (pos : 0 < k) (same : s.N = F.base.N)
    (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.passCost digit ≤ 5*F.dispatchTime k s.n := by
  have t := F.dispatch_time hc pos same large
  have r := F.refund_time hc pos same large
  have u := (s.menu_C (F.sized s same) pos large).trans (F.menu_price k same)
  have x : (s.menu large).count * 2^s.n ≤ F.dispatchTime k s.n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right ..))).trans (F.menu_masks pos same large)
  have one := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans x
  rw [Sample.passCost,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

end Fixed
end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Fixed.pass_time
