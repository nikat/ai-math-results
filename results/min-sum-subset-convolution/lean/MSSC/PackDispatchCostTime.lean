import MSSC.PackDispatchCostRates

/-! Sum the uniform dispatch price over a complete order menu.
The degree increment 11 includes both loop counters. -/
namespace MSSC.Edition2.Profile

theorem budget_add (a d n b : ℕ) :
    budget a (d+b) n = (n+2)^b * budget a d n := by
  rw [budget,budget,Nat.add_comm d b,Nat.pow_add,Nat.mul_assoc]

namespace Sample
noncomputable section
variable {D : Design} (s : Sample D) {c d k : ℕ}

theorem dispatch_polynomial :
    (1+s.rowLoss) + 5*s.rowLoss + 1 ≤ (s.n+2)^11 := by
  have h := Nat.pow_le_pow_left (Nat.add_le_add_right s.m_le 2) 6
  have p : 1 ≤ (s.n+2)^6 := Nat.one_le_pow _ _ (by omega)
  have top : 32 ≤ (s.n+2)^5 := Nat.pow_le_pow_left (show 2 ≤ s.n+2 by omega) 5
  rw [show 11 = 5+6 by rfl,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ top)
  unfold rowLoss
  omega

private theorem sum_three {t x y z : ℕ} (a b : ℕ) (hx : x ≤ t) (hy : y ≤ t) (hz : z ≤ t) :
    a*x + b*y + z ≤ (a+b+1)*t := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)) hz

theorem dispatch_time (hc : 2 ≤ c) (sized : s.Sized c d) (pos : 0 < k)
    (large : s.height k ^ 2 ≤ s.n) (digit : ℕ) :
    (s.menu large).count * s.dispatchPrice digit ≤
      budget D.timeRate (d+s.height k+11) s.n * 2^(s.n/k+dispatchExtra s.n digit) := by
  let m := (s.menu large).count
  rw [dispatchPrice,← Nat.mul_assoc m,Nat.mul_add m,Nat.mul_add m,
    Nat.mul_left_comm m (1+s.rowLoss),Nat.mul_left_comm m (5*s.rowLoss)]
  have cap := sum_three (1+s.rowLoss) (5*s.rowLoss)
    (s.menu_tensor sized pos large) (s.menu_stream sized pos large) (s.menu_cells hc sized pos large)
  apply Nat.le_trans (Nat.mul_le_mul_right _ cap)
  have height := Nat.pow_le_pow_left (Nat.le_add_right s.n 2) (s.height k)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul s.dispatch_polynomial
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ height))))
  rw [budget_add,budget_add,Nat.pow_add]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm (2^(s.n/k))]

end
end Sample
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.dispatch_time
