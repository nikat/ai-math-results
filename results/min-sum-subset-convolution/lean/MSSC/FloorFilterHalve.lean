import MSSC.FloorFilterOffsets

/-! Minimizing the surviving multiplicity one bit at a time. The list
of target residues is a specification. A count procedure with the
same comparisons gives the same choice. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

def tally (xs : List Nat) (m a : Nat) : Nat :=
  xs.countP fun x => x % m == a

theorem tally_zero (xs : List Nat) : tally xs 1 0 = xs.length := by
  simp [tally,Nat.mod_one]

theorem split_residue (x a m : Nat) (h : a < m) :
    x % m = a ↔ x % (m*2) = a ∨ x % (m*2) = a+m := by
  have p : 0 < m := by omega
  have t := Nat.mod_lt x (show 0 < m*2 by omega)
  rw [← Nat.mod_mod_of_dvd x (Nat.dvd_mul_right m 2)]
  by_cases e : x % (m*2) < m
  · rw [Nat.mod_eq_of_lt e]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : m ≤ x % (m*2)),Nat.mod_eq_of_lt (by omega)]
  omega

theorem tally_split (xs : List Nat) {a m : Nat} (h : a < m) :
    tally xs (m*2) a + tally xs (m*2) (a+m) = tally xs m a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := split_residue x a m h
    unfold tally at *
    simp only [List.countP_cons,beq_iff_eq]
    split <;> split <;> split <;> omega

/-- A count query for each candidate lift. On a tie keep the low lift. -/
def choose (score : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let t := choose score k
    if score (2^(k+1)) t ≤ score (2^(k+1)) (t+2^k) then t else t+2^k

theorem choose_lt (score : Nat → Nat → Nat) (k : Nat) : choose score k < 2^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [choose,Nat.pow_succ]
    dsimp
    split <;> omega

theorem choose_price (xs : List Nat) (k : Nat) :
    2^k * tally xs (2^k) (choose (tally xs) k) ≤ xs.length := by
  induction k with
  | zero => simp [choose,tally_zero]
  | succ k ih =>
    have e := tally_split xs (choose_lt (tally xs) k)
    rw [Nat.pow_succ,Nat.mul_assoc,choose]
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) ih
    simp only [Nat.pow_succ]
    by_cases g : tally xs (2^k*2) (choose (tally xs) k) ≤
        tally xs (2^k*2) (choose (tally xs) k + 2^k)
    · simp only [g,↓reduceIte]; omega
    · simp only [g,↓reduceIte]; omega

/-- The same answer is obtained from a compressed score with the
same ordering on the siblings inspected at each depth. -/
theorem choose_congr {a b : Nat → Nat → Nat} (k : Nat)
    (h : ∀ j, j < k → ∀ t, t < 2^j →
      (a (2^(j+1)) t ≤ a (2^(j+1)) (t+2^j) ↔
       b (2^(j+1)) t ≤ b (2^(j+1)) (t+2^j))) :
    choose a k = choose b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [choose]
    simp only [ih (fun j hj => h _ (by omega)),h k (by omega) _ (choose_lt b k)]

end MSSC.FloorFilter.Tags
