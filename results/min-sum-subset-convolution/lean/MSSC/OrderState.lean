import MSSC.OrderMath
import MSSC.FlowStep

/-! Two cells per record, stored as an unsigned key and a signed payload.
One pass keeps records in input order. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

abbrev Tape := Scatter.Stream

def Fit (w : Nat) (xs : List Entry) :=
  ∀ e ∈ xs, e.1 ≤ 2^w ∧ e.2.natAbs ≤ 2^w

structure Control (m : Mem) (D v a b r : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  two : m 4 = 2
  divisor : m 5 = D
  want : m 6 = v
  src : m 10 = a
  dst : m 11 = b
  rem : m 12 = r

def Keep (b N : Nat) (m t : Mem) :=
  ∀ j, j < 10 ∨ 19 < j → j < b ∨ b+2*N ≤ j → t j = m j

theorem tape_congr (src : Tape m a xs)
    (same : ∀ j, a ≤ j → j < a+2*xs.length → t j = m j) : Tape t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨key,val⟩ := e
    obtain ⟨h,v,tail⟩ := src
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans h,(same _ (by omega) (by omega)).trans v,
      ih tail (fun j lo hi => same j (by omega) (by omega))⟩

theorem tape_append (left : Tape m a xs) (right : Tape m (a+2*xs.length) ys) :
    Tape m a (xs++ys) := by
  induction xs generalizing a with
  | nil => simpa using right
  | cons e xs ih =>
    obtain ⟨key,val⟩ := e
    obtain ⟨h,v,tail⟩ := left
    rw [List.length_cons,show a+2*(xs.length+1) = a+2+2*xs.length by omega] at right
    exact ⟨h,v,ih tail right⟩

theorem Keep.tape (save : Keep b N m t) (src : Tape m a xs) (lo : 80 ≤ a)
    (sep : a+2*xs.length ≤ b ∨ b+2*N ≤ a) : Tape t a xs :=
  tape_congr src (fun j l h => save j (by omega) (by omega))

end MSSC.RAM.Flow.OrderK
