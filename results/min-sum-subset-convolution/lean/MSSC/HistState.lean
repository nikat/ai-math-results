import MSSC.FlowPass
import MSSC.RingHistogram
import MSSC.KronIndex

/-! A record has three cells. It stores a word index, a signed key
and a signed weight. No address or residue depends on a precomputed trial. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}

structure Head (m : Mem) (a y P Q r : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  base : m 20 = y
  stride : m 21 = P
  ptr : m 22 = a
  rem : m 23 = r
  modulus : m 46 = Q

def Stream (m : Mem) (a : Nat) : List (Word p n × Int × Int) → Prop
  | [] => True
  | (x,keyIn,weight)::xs => m a = (index x).val ∧ m (a+1) = keyIn ∧ m (a+2) = weight ∧
      Stream m (a+3) xs

theorem stream_congr {xs : List (Word p n × Int × Int)}
    (read : Stream m a xs) (same : ∀ j, a ≤ j → j < a+3*xs.length → t j = m j) :
    Stream t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨x,keyIn,weight⟩ := e
    obtain ⟨idx,keyIn',weight',rest⟩ := read
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans idx,(same _ (by omega) (by omega)).trans keyIn',
      (same _ (by omega) (by omega)).trans weight',
      ih rest (fun j hj hj' => same j (by omega) (by omega))⟩

def Keep (j : Nat) := j < 10 ∨ 19 < j ∧ j ≠ 22 ∧ j ≠ 23

instance (j : Nat) : Decidable (Keep j) := by unfold Keep; infer_instance

theorem Head.next (h : Head m a y P Q (r+1)) (ptr : t 22 = ↑(a+3 : Nat)) (rem : t 23 = r)
    (same : ∀ j, Keep j → j < 80 → t j = m j) : Head t (a+3) y P Q r :=
  ⟨(same _ (by decide) (by decide)).trans h.zero,
    (same _ (by decide) (by decide)).trans h.one,
    (same _ (by decide) (by decide)).trans h.base,
    (same _ (by decide) (by decide)).trans h.stride,ptr,rem,
    (same _ (by decide) (by decide)).trans h.modulus⟩

theorem disjoint (h : y+Q*P ≤ a ∨ a+3*(r+1) ≤ y) (lt : b < Q*P) :
    a+3*(r+1) ≤ y+b ∨ y+b < a := by omega

end MSSC.RAM.Flow.HistK
