import MSSC.PackBankRun

/-! Cost of one product on a sparse input and full answer array.
The fixed digit length is chosen before the RAM input. -/
namespace MSSC.Edition2.CyclicBank
open RAM RAM.Flow Kron RAM.Flow.MosaicK FuseK RingK FoldK BankK

variable {I : Type} {S : Scope I} {a₁ b c K J digit : Nat}
    (Z : CyclicBank.Plan a₁ b c K J digit) (p : Task a₁ b)

def charged (digit J : Nat) (p : Task a₁ b) := 2^(p.E+depth p/digit)*J^p.m

def time (digit J : Nat) (p : Task a₁ b) := charged digit J p + p.D

def multiplier (B : Nat) :=
  3*((depth p+(B+B)+2)^(FuseK.degree (a₁^K) (b^K) (c^K) Z.plan.length 0 0 digit)*J^K +
    18+sizeCost (boundK (depth p) (B+B) 0 digit) (p.m/K+1)+42)

private theorem regroup (a b c d : Nat) : a*(b*(c*d)) = a*c*(b*d) := by ac_rfl

theorem time_le (B : Nat) : duration Z p B ≤ multiplier Z p B * (time digit J p+1) := by
  let P := (depth p+(B+B)+2)^(FuseK.degree (a₁^K) (b^K) (c^K) Z.plan.length 0 0 digit)
  have eq : P * (2^(p.E+depth p/digit) * (J^K*J^p.m)) =
      P*J^K*charged digit J p := regroup ..
  unfold duration price multiplier time
  rw [Nat.zero_mul,Nat.pow_zero,Nat.mul_one,eq,Nat.mul_assoc 3]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  unfold P
  omega

def footprint (digit J K : Nat) (p : Task a₁ b) :=
  ((depth p+0+2)^workDegree 0 digit+8*J^K)*charged digit J p

theorem space_le : last Z p ≤ p.base + footprint digit J K p := by
  have t := kernel_rate (β:=0) (n:=depth p) (E:=p.E) (j:=0) p.positive Z.div
    (by unfold depth;omega) (by rw [Nat.pow_zero,Nat.one_mul,p.volume];exact Nat.le_refl _)
  have blk := Nat.le_trans (Nat.le_add_left ..) t
  have need : needed Z.plan 0 p.m p.V ≤ 2^(p.E+depth p/digit)*(J^K*J^p.m) := by
    rw [needed,FuseK.capacity,Nat.zero_mul,Nat.pow_zero,Nat.mul_one,p.volume]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      (padded_volume Z.hk Z.budget Z.hp Z.hq Z.hs Z.fits)
  have high := Nat.le_trans blk (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right (2^(p.E+depth p/digit)) (Nat.pow_pos (n:=p.m) Z.budget)))
  rw [last,origin,Nat.add_assoc,footprint,Nat.add_mul]
  apply Nat.add_le_add_left
  apply Nat.add_le_add high
  apply Nat.le_trans (Nat.mul_le_mul_left 8 need)
  exact Nat.le_of_eq (regroup ..)

end MSSC.Edition2.CyclicBank
