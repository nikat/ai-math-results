import Std

/-! Interval bounds for binary search for the integer square root.
At every step the lower endpoint is included and the upper endpoint
is excluded. -/
namespace MSSC.RAM.Flow.Root

def mid (a b : Nat) : Nat := (a+b)/2

theorem mid_split {a b h : Nat} (gap : a+1 < b) (size : b-a ≤ 2^(h+1)) :
    a < mid a b ∧ mid a b < b ∧ mid a b - a ≤ 2^h ∧ b - mid a b ≤ 2^h := by
  rw [Nat.pow_succ] at size
  unfold mid
  omega

theorem finish {q a b : Nat} (lo : a*a ≤ q) (hi : q < b*b) (gap : b ≤ a+1) :
    a = q.sqrt := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have step := Nat.mul_self_le_mul_self (show q.sqrt+1 ≤ a from h)
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt q) (Nat.le_trans step lo)
  · apply Nat.le_of_not_gt
    intro h
    have step := Nat.mul_self_le_mul_self (show b ≤ q.sqrt from Nat.le_trans gap h)
    exact Nat.not_le_of_lt hi (Nat.le_trans step (Nat.sqrt_le q))

theorem start {q w : Nat} (small : q < 2^w) :
    q < (q+1)*(q+1) ∧ q+1 ≤ 2^w := by
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self q)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos q)),small⟩

theorem mid_offset (a b : Nat) : ((a : Int) + (b : Int)) / 2 = (mid a b : Int) := by
  unfold mid
  omega

end MSSC.RAM.Flow.Root
