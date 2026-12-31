import MSSC.OrderState

/-! Raw records for an equality test are independent of the trial
modulus. The third cell is positive on the left and nonpositive on
the right. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W w D r a b c j i k N Q L : Nat} {m t : Mem}

def Raw (m : Mem) (a : Nat) : List (Nat × Int × Int) → Prop
  | [] => True
  | (s,v,d)::xs => m a = s ∧ m (a+1) = v ∧ m (a+2) = d ∧ Raw m (a+3) xs

def Small (w : Nat) (xs : List (Nat × Int × Int)) :=
  ∀ e ∈ xs, e.1 < 2^w ∧ e.2.1.natAbs ≤ 2^w ∧ e.2.2.natAbs ≤ 2^w

theorem raw_congr {xs : List (Nat × Int × Int)} (src : Raw m a xs)
    (same : ∀ j, a ≤ j → j < a+3*xs.length → t j = m j) : Raw t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨s,v,d⟩ := e
    obtain ⟨h,l,r,tail⟩ := src
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans h,(same _ (by omega) (by omega)).trans l,
      (same _ (by omega) (by omega)).trans r,ih tail (fun j lo hi => same j (by omega) (by omega))⟩

structure Cursor (m : Mem) (Q a b r : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 22 = a
  dst : m 20 = b
  rem : m 23 = r
  modulus : m 46 = Q

def spared (j : Nat) := j < 10 ∨ 23 < j

instance (j : Nat) : Decidable (spared j) := by unfold spared; infer_instance

end MSSC.RAM.Flow.OrderK
