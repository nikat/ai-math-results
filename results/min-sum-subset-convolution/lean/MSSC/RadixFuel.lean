import MSSC.RadixPower

/-! A counter for the exponent of a packed entry fits in linearly
many bits even though the entry itself can be exponentially wide. -/
namespace MSSC.RAM.Flow.Radix

theorem payload_lt (n k : Nat) : payload n k < 2^(2*n+k+6) := by
  have small : n < 2^n := Nat.lt_two_pow_self
  have a : 2*n+1 < 2^(n+4) := by rw [Nat.pow_add]; omega
  have b : (n+1)*stride k ≤ 2^n*2^(k+2) :=
    Nat.mul_le_mul_right _ small
  have v := Nat.mul_lt_mul_of_pos_right a
    (Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos (k+2)))
  apply Nat.lt_of_lt_of_le v
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [←Nat.pow_add, ←Nat.pow_add,show n+4+(n+(k+2)) = 2*n+k+6 by omega]
  exact Nat.le_refl _

end MSSC.RAM.Flow.Radix
