import MSSC.PackDispatchCost
import MSSC.PackExecute

/-! Absorb the fixed menu, the digit algorithm and any fixed number
of square-root width losses in the allowance used by the full RAM. -/
namespace MSSC.Edition2.Profile

def dispatchLoss (k digit A B n : ℕ) :=
  n/(2*rateUnit) + n/k + 16*(n+1)/digit + (A+B+12)*Rounds.h n + 1

theorem dispatch_allowance {k digit : ℕ} (hk : 128*rateUnit ≤ k)
    (hd : 128*rateUnit ≤ digit) (A B : ℕ) :
    Allowance (dispatchLoss k digit A B) := by
  obtain ⟨K,loss⟩ := loss_bound ((Rounds.sublinear.scale (A+B+12)).scale 4)
  refine ⟨K+rateUnit+1,fun n => ?_⟩
  have half := Nat.mul_div_le n (2*rateUnit)
  have order := (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le n k)
  have bank := (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le (16*(n+1)) digit)
  have small := loss n
  unfold dispatchLoss
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  unfold rateUnit at *
  omega

private theorem budget_floor {a : ℕ} (rate : rateUnit ≤ a) (d n e : ℕ) :
    2^n ≤ budget a d n * 2^e := by
  have h : n ≤ a*n/rateUnit := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < rateUnit)).mpr
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ rate
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < (n+2)^d))
  exact Nat.pow_le_pow_right (by decide) (h.trans (Nat.le_add_right ..))

namespace Fixed
noncomputable section
variable {D : Design} {c digit : ℕ} (F : Fixed D c digit)

theorem dispatchTime_floor (k n : ℕ) : 2^n ≤ F.dispatchTime k n :=
  budget_floor ((show rateUnit ≤ 148451400000 by decide).trans
    (rate_floor D F.base.hd).1) _ _ _

theorem dispatchSpace_floor (n : ℕ) : 2^n ≤ F.dispatchSpace n :=
  budget_floor ((show rateUnit ≤ 124225700000 by decide).trans
    (rate_floor D F.base.hd).2) _ _ _

end
end Fixed
end MSSC.Edition2.Profile
