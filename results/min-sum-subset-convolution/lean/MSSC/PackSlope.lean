import MSSC.PackTargets
import MSSC.Schedule

/-! Transfer the logarithmic upper bounds to exact decimal bases.
The comparisons are proved in the kernel by integer exponentiation. -/
namespace MSSC.Edition2
open RAM

private theorem swapPowers (a i j : Nat) : (a ^ i) ^ j = (a ^ j) ^ i := by
  rw [← Nat.pow_mul, Nat.mul_comm i j, Nat.pow_mul]

private theorem absorbPower {x P e n K u v p q : Nat}
    (positive : v ≠ 0)
    (cross : 2 ^ u * q ^ v ≤ p ^ v)
    (slope : e * v ≤ K * v + u * n)
    (cap : x ≤ P * 2 ^ e) :
    x * q ^ n ≤ (P * 2 ^ K) * p ^ n := by
  have raised : (2 ^ e * q ^ n) ^ v ≤ (2 ^ K * p ^ n) ^ v := by
    calc
      (2 ^ e * q ^ n) ^ v = 2 ^ (e * v) * (q ^ v) ^ n := by
        rw [Nat.mul_pow, ← Nat.pow_mul 2 e v, swapPowers q n v]
      _ ≤ 2 ^ (K * v + u * n) * (q ^ v) ^ n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 2 > 0) slope)
      _ = (2 ^ K) ^ v * (2 ^ u * q ^ v) ^ n := by
        rw [Nat.pow_add, Nat.pow_mul 2 K v, Nat.pow_mul 2 u n,
            Nat.mul_assoc, Nat.mul_pow]
      _ ≤ (2 ^ K) ^ v * (p ^ v) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cross n)
      _ = (2 ^ K * p ^ n) ^ v := by
        rw [Nat.mul_pow, swapPowers p v n]
  have unraised : 2 ^ e * q ^ n ≤ 2 ^ K * p ^ n := by
    apply Nat.le_of_not_gt
    intro bad
    exact Nat.not_lt_of_ge raised (Nat.pow_lt_pow_left bad positive)
  calc
    x * q ^ n ≤ (P * 2 ^ e) * q ^ n := Nat.mul_le_mul_right _ cap
    _ = P * (2 ^ e * q ^ n) := Nat.mul_assoc _ _ _
    _ ≤ P * (2 ^ K * p ^ n) := Nat.mul_le_mul_left P unraised
    _ = (P * 2 ^ K) * p ^ n := (Nat.mul_assoc _ _ _).symm

def Slope (a p q : Nat) :=
  ∃ u v : Nat, 0 < v ∧ (a+1)*v ≤ u*rateUnit ∧ 2^u*q^v ≤ p^v

def Design.checked (D : Design) :=
  Slope D.timeRate D.time timeUnit ∧ Slope D.spaceRate D.space spaceUnit

set_option exponentiation.threshold 300000 in
theorem checked_designs (D : Design) (valid : D ∈ designs) : D.checked := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨242903,163159,by decide +kernel⟩,⟨1741,1273,by decide +kernel⟩⟩
  · exact ⟨⟨60811,40847,by decide +kernel⟩,⟨778,569,by decide +kernel⟩⟩
  · exact ⟨⟨44817,30103,by decide +kernel⟩,⟨2519,1846,by decide +kernel⟩⟩
  · exact ⟨⟨21553,14475,by decide +kernel⟩,⟨1021,751,by decide +kernel⟩⟩
  · exact ⟨⟨106721,71657,by decide +kernel⟩,⟨849,628,by decide +kernel⟩⟩
  · exact ⟨⟨19498,13091,by decide +kernel⟩,⟨13658,10117,by decide +kernel⟩⟩
  · exact ⟨⟨22115,14844,by decide +kernel⟩,⟨554,413,by decide +kernel⟩⟩

theorem Slope.absorb {a p q n K e x P : Nat} (h : Slope a p q)
    (small : rateUnit * e ≤ n+K) (cap : x ≤ P * 2^(a*n/rateUnit+e)) :
    x*q^n ≤ (P*2^K)*p^n := by
  obtain ⟨u,v,pos,slack,exactPow⟩ := h
  apply absorbPower (Nat.ne_of_gt pos) exactPow _ cap
  have rate : 0 < rateUnit := by decide
  apply Nat.le_of_mul_le_mul_left _ rate
  have base : rateUnit * (a*n/rateUnit) ≤ a*n := Nat.mul_div_le ..
  have g : (a*n+n)*v ≤ rateUnit*(u*n) := by
    rw [← Nat.succ_mul]
    have m := Nat.mul_le_mul_right n slack
    rw [Nat.mul_right_comm, Nat.mul_comm u, Nat.mul_assoc rateUnit u n] at m
    exact m
  calc
    _ = (rateUnit*(a*n/rateUnit) + rateUnit*e)*v := by rw [← Nat.mul_assoc, Nat.mul_add]
    _ ≤ (a*n+(n+K))*v := Nat.mul_le_mul_right v (Nat.add_le_add base small)
    _ = K*v+(a*n+n)*v := by rw [← Nat.add_mul]; congr 1; omega
    _ ≤ rateUnit*(K*v)+rateUnit*(u*n) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ rate) g
    _ = _ := (Nat.mul_add ..).symm

theorem loss_bound {e : Nat → Nat} (small : Schedule.Sublinear e) :
    ∃ K, ∀ n, rateUnit * e n ≤ n + K := by
  obtain ⟨K,h⟩ := (small.scale rateUnit).uniformLoss
  exact ⟨K,fun n => Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 3000000)) (h n)⟩

end MSSC.Edition2
