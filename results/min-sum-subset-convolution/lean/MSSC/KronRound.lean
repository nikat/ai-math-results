import MSSC.KronStorage

/-!
Pad a word of length m to the next strictly larger multiple of k.
Even a multiple of k receives one extra block. For fixed k and B the
cost estimates below isolate the constant, the linear factor and B^m.
-/
namespace MSSC.Kron

variable {k B p q r : Nat}

theorem round_lengths (hk : 0 < k) (m : Nat) :
    m/k+1 ≤ m+1 ∧ m ≤ k*(m/k+1) ∧ k*(m/k+1) ≤ m+k := by
  rw [Nat.mul_succ]
  have := Nat.div_le_self m k
  have := Nat.div_add_mod m k
  have := Nat.mod_lt m hk
  omega

theorem round_power_exact (hk : 0 < k) (B m : Nat) :
    (B^k)^(m/k+1) = B^(k-m%k)*B^m := by
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_succ]
  have := Nat.div_add_mod m k
  have := Nat.mod_lt m hk
  congr 1
  omega

theorem round_power (hk : 0 < k) (hB : 0 < B) (m : Nat) :
    (B^k)^(m/k+1) ≤ B^k*B^m := by
  rw [round_power_exact hk]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (Nat.sub_le _ _))

theorem round_work (hk : 0 < k) (hB : 0 < B)
    (hp : p ≤ B^k) (hq : q ≤ B^k) (hr : r ≤ B^k) (m : Nat) :
    (2*(m/k+1)*(p+q+r)+1)*(B^k)^(m/k+1) ≤
      (2*(m+1)*(3*B^k)+1)*B^k*B^m := by
  have axes : p+q+r ≤ 3*B^k := by omega
  have size := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (round_lengths hk m).1) axes
  rw [Nat.mul_assoc _ (B^k) (B^m)]
  exact Nat.mul_le_mul (Nat.add_le_add_right size 1) (round_power hk hB m)

theorem round_peak (hk : 0 < k) (hB : 0 < B) (m : Nat) :
    (m/k+1+6)*(B^k)^(m/k+1) ≤ (m+7)*B^k*B^m := by
  rw [Nat.mul_assoc _ (B^k) (B^m)]
  exact Nat.mul_le_mul (Nat.add_le_add_right (round_lengths hk m).1 6) (round_power hk hB m)

theorem round_work_linear (hk : 0 < k) (hB : 0 < B)
    (hp : p ≤ B^k) (hq : q ≤ B^k) (hr : r ≤ B^k) (m : Nat) :
    (2*(m/k+1)*(p+q+r)+1)*(B^k)^(m/k+1) ≤ (6*B^k+1)*B^k*(m+1)*B^m := by
  apply Nat.le_trans (round_work hk hB hp hq hr m)
  rw [Nat.mul_right_comm (6*B^k+1) (B^k) (m+1)]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have eq : 2*(m+1)*(3*B^k) = (2*3)*B^k*(m+1) := by ac_rfl
  rw [eq, Nat.add_mul _ 1 (m+1), Nat.one_mul]
  exact Nat.add_le_add_left (Nat.le_add_left 1 m) _

theorem round_peak_linear (hk : 0 < k) (hB : 0 < B) (m : Nat) :
    (m/k+1+6)*(B^k)^(m/k+1) ≤ 7*B^k*(m+1)*B^m := by
  apply Nat.le_trans (round_peak hk hB m)
  rw [Nat.mul_right_comm 7 (B^k) (m+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end MSSC.Kron
