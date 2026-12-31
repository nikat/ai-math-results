import MSSC.FloorFilterBitScan

/-! The complete tag vector fits in one register with kn bits.
At step v every higher digit is still zero. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

def unpack (k w : Nat) : Table := fun i => w / (2^k)^i % 2^k

theorem set_high (k w v a : Nat) (hw : w < (2^k)^v) (ha : a < 2^k) :
    w+(2^k)^v*a < (2^k)^(v+1) := by
  have e := Nat.mul_le_mul_left ((2^k)^v) ha
  rw [Nat.mul_succ] at e
  rw [Nat.pow_succ]
  omega

theorem unpack_add (k w v a : Nat) (hw : w < (2^k)^v) (ha : a < 2^k) :
    unpack k (w+(2^k)^v*a) = put (unpack k w) v a := by
  funext i
  have p : 0 < (2^k)^i := Nat.pow_pos (Nat.two_pow_pos _)
  unfold unpack put
  rcases Nat.lt_trichotomy i v with h|h|h
  · rw [ite_eq_right (by omega : i ≠ v)]
    have e : (2^k)^v*a = (2^k)^i * (2^k*((2^k)^(v-(i+1))*a)) := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_succ,← Nat.pow_add,
        show i+1+(v-(i+1))=v by omega]
    rw [e,Nat.add_mul_div_left _ _ p,Nat.add_mul_mod_self_left]
  · subst i
    rw [ite_eq_left rfl,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hw,Nat.zero_add,
      Nat.mod_eq_of_lt ha]
  · rw [ite_eq_right (by omega : i ≠ v)]
    have u := Nat.pow_le_pow_right (Nat.two_pow_pos k) (show v+1 ≤ i by omega)
    have d := Nat.lt_of_lt_of_le (set_high k w v a hw ha) u
    dsimp only
    rw [Nat.div_eq_of_lt d,Nat.div_eq_of_lt (by omega : w < (2^k)^i)]

def book (xs : List Event) (os : List Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => book xs os k v + (2^k)^v * next xs os k v (assign xs os k v)

theorem book_lt (xs : List Event) (os : List Nat) (k n : Nat) :
    book xs os k n < (2^k)^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact set_high _ _ _ _ ih (choose_lt ..)

theorem unpack_book (xs : List Event) (os : List Nat) (k n : Nat) :
    unpack k (book xs os k n) = assign xs os k n := by
  induction n with
  | zero =>
    funext i
    simp [book,unpack,assign]
  | succ n ih =>
    have h : next xs os k n (assign xs os k n) < 2^k := choose_lt ..
    rw [book,unpack_add _ _ _ _ (book_lt ..) h,ih,assign]

end MSSC.FloorFilter.Tags
