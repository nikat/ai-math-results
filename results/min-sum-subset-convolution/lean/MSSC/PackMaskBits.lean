import MSSC.PackTurn

/-! Boolean set operations on the natural-number masks used by
the RAM. A bit is a number in {0,1}, including at width zero. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix

variable {x y n i : Nat}

theorem binary (x i : Nat) : cell x i = 0 ∨ cell x i = 1 := by unfold cell;omega

theorem outside (h : x < 2^n) (le : n ≤ i) : cell x i = 0 := by
  unfold cell
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))]

theorem ext (hx : x < 2^n) (hy : y < 2^n) (e : ∀ i < n, cell x i = cell y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have k := e i hi
    unfold cell at k
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,k]
  · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt hi)))).trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))).symm

theorem and_bit (x y i : Nat) : cell (x &&& y) i = cell x i * cell y i := by
  have a := Nat.testBit_and x y i
  simp only [Nat.testBit_eq_decide_div_mod_eq] at a
  rcases binary x i with l|l <;> rcases binary y i with r|r <;>
    unfold cell at * <;> simp [l,r] at a ⊢ <;> omega

theorem xor_bit (x y i : Nat) : cell (x ^^^ y) i = (cell x i + cell y i)%2 :=
  xor_digit ..

def Sub (n x y : Nat) := ∀ i < n, cell x i ≤ cell y i
def Apart (n x y : Nat) := ∀ i < n, cell x i + cell y i ≤ 1

theorem sub_iff (h : x < 2^n) : Sub n x y ↔ x &&& y = x := by
  constructor
  · intro on
    apply ext (Nat.lt_of_le_of_lt (Nat.and_le_left ..) h) h
    intro i hi
    rw [and_bit]
    have := on i hi
    rcases binary x i with p|p <;> rcases binary y i with q|q <;> rw [p,q] <;> omega
  · intro e i _
    have b := and_bit x y i
    rw [e] at b
    rcases binary x i with p|p <;> rcases binary y i with q|q <;> rw [p,q] at b <;> omega

theorem ones_le (n x : Nat) : ones n x ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [ones_succ];have := binary x n;omega

theorem ones_mono (x : Nat) (h : i ≤ n) : ones i x ≤ ones n x := by
  induction n with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i=n+1
    · rw [e];exact Nat.le_refl _
    rw [ones_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem last (hx : x < 2^n) (hy : y < 2) : x+2^n*y < 2^(n+1) := by
  rw [Nat.pow_succ]
  have s := Nat.mul_le_mul_left (2^n) hy
  rw [Nat.mul_succ] at s
  omega

theorem high (hx : x < 2^n) (hy : y < 2) : cell (x+2^n*y) n = y := by
  rw [cell,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx,Nat.zero_add,
    Nat.mod_eq_of_lt hy]

theorem low (x y : Nat) (lt : i < n) : cell (x+2^n*y) i = cell x i :=
  mod_cell (d:=n) (by rw [Nat.add_mul_mod_self_left]) i lt

end MSSC.Edition2.Masks
