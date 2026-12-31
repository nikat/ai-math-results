import MSSC.PackMinimum
import MSSC.BuildColumns
import MSSC.ButterflyMasks

/-! The binary address order used by the column selector coincides
with the order of contiguous RAM offsets, including ties. -/
namespace MSSC.Edition2
open Mask RAM.Flow.Butterfly

def unravel : (w k : Nat) → Addr w
  | 0,_ => .nil
  | w+1,k => if k < 2^w then .cons false (unravel w k)
      else .cons true (unravel w (k-2^w))

theorem offset_unravel {w k : Nat} (lt : k < 2^w) : offset (unravel w k) = k := by
  induction w generalizing k with
  | zero => simp [unravel,offset]; simp at lt; omega
  | succ w ih =>
    rw [Nat.pow_succ] at lt
    rw [unravel]
    split
    · exact ih (by omega)
    · rw [offset,ih (by omega)]
      omega

theorem unravel_offset {w : Nat} (a : Addr w) : unravel w (offset a) = a :=
  ix_injective (Fin.ext (offset_unravel (offset_lt a)))

theorem tally_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ j, j < n → f j = g j) : tally f n = tally g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,tally,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem tally_eq (w : Nat) (f : Addr w → Int) :
    tally (fun j => f (unravel w j)) (2^w) = addressSum w f := by
  induction w with
  | zero => simp [tally,unravel,addressSum]
  | succ w ih =>
    rw [Nat.pow_succ,Nat.mul_two,tally_add,addressSum,←ih,←ih]
    congr 1
    · apply tally_congr
      intro j hj
      rw [unravel,ite_eq_left hj]
    · apply tally_congr
      intro j hj
      rw [unravel,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem min_tie {w : Nat} (f : Addr w → Int) (a : Addr w)
    (le : f a ≤ f (Columns.minimize w f)) :
    offset (Columns.minimize w f) ≤ offset a := by
  induction a with
  | nil => exact Nat.le_refl _
  | @cons n b a ih =>
    let g := fun a : Addr n => f (.cons false a)
    let h := fun a : Addr n => f (.cons true a)
    have L := Columns.min_le g a
    have small := offset_lt (Columns.minimize n g)
    rw [Columns.minimize] at le ⊢
    change f (.cons b a) ≤ f (if g (Columns.minimize n g) ≤ h (Columns.minimize n h)
      then .cons false (Columns.minimize n g) else .cons true (Columns.minimize n h)) at le
    change offset (if g (Columns.minimize n g) ≤ h (Columns.minimize n h)
      then .cons false (Columns.minimize n g) else .cons true (Columns.minimize n h)) ≤ _
    split
    next test =>
      rw [ite_eq_left test] at le
      cases b with
      | false => exact ih g le
      | true => exact Nat.le_trans (Nat.le_of_lt small) (Nat.le_add_right ..)
    next test =>
      rw [ite_eq_right test] at le
      cases b with
      | true => exact Nat.add_le_add_left (ih h le) _
      | false =>
        change g a ≤ h (Columns.minimize n h) at le
        exact False.elim (test (Int.le_trans L le))

theorem best_eq (w : Nat) (f : Addr w → Int) :
    best (fun j => f (unravel w j)) (2^w) = offset (Columns.minimize w f) := by
  let g := fun j => f (unravel w j)
  let b := best g (2^w)
  let m := Columns.minimize w f
  have small : b < 2^w := by
    have h := best_size g (2^w)
    have := Nat.two_pow_pos w
    unfold b
    omega
  have top : g (offset m) = f m := by simp [g,unravel_offset]
  have lower : f m ≤ g b := Columns.min_le f _
  have h : g b < g (offset m) ∨ g b = g (offset m) ∧ b ≤ offset m :=
    best_spec _ _ _ (offset_lt m)
  have le : g b ≤ f m := by omega
  have rule : offset m ≤ offset (unravel w b) := min_tie f _ le
  rw [offset_unravel small] at rule
  change b = offset m
  omega

end MSSC.Edition2
