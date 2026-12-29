import HeapBounds.PartnerSelect

/-!
# Physical stream of all 31-key decisions

Slots are indexed by their physical top position. The unused indices in
the ambient space are padded with zero contributions.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset
open HeapBounds.Inventory.Lower (Raw norm units aligned capHeld held)
open HeapBounds.Inventory.Lower.Sorting.Runs
open HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners
open HeapBounds.Truncation.Concrete.Boundary hiding ordinary

namespace Matching

variable {k : ℕ} {i j : Fin (2^k)}

theorem enough (h : i.val < 2^k/32) : 5 ≤ k := by
  by_contra! a
  have : 2^k ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def read (k : ℕ) (i : Fin (2^k)) (s : Sample k) : Choice k :=
  if h : i.val < 2^k/32 then some ((sheet (feasible (enough h) s)).atIndex ⟨i,h⟩)
  else none

theorem valid (k : ℕ) (i : Fin (2^k)) : Predictable (read k i) := by
  constructor
  · intro s p d h
    unfold read at h
    split at h
    · have e := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (_,_) = (p,d) from e)
      exact enabled _ _
    · contradiction
  · intro s t h
    unfold read
    split
    · exact congrArg some (stable _ _ (quota_eq h) (pool_eq h) _)
    · rfl

theorem disjoint (ne : i ≠ j) : Separate (read k i) (read k j) := by
  intro s p q d e a b
  unfold read at a b
  split at a <;> [skip;contradiction]
  split at b <;> [skip;contradiction]
  rename_i hi hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (_,_) = (p,d) from Option.some.inj a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (_,_) = (q,e) from Option.some.inj b)
  exact Sheet.disjoint _ (fun w => ne (Fin.ext (congrArg (@Fin.val (2^k/32)) w)))

def physical : Series where
  atSlot := read
  valid := valid
  separate _ _ _ := disjoint

def expand (x : Top k) : Fin (2^k) := ⟨x.val,by have := x.isLt; omega⟩

theorem seen (s : Sample k) (i : Fin (2^k)) :
    i ∈ physical.used k s ↔ i.val < 2^k/32 := by
  rw [Series.used,Finset.mem_filter]
  by_cases h : i.val < 2^k/32 <;> simp [physical,read,h]

theorem count (k : ℕ) (s : Sample k) : (physical.used k s).card = 2^k/32 := by
  rw [← Fintype.card_fin (2^k/32),← card_univ]
  symm
  refine card_bij (fun i _ => expand i) ?_ ?_ ?_
  · exact fun i _ => (seen _ _).mpr i.isLt
  · exact fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (2^k)) h)
  · exact fun i hi => ⟨⟨i,(seen _ _).mp hi⟩,mem_univ _,rfl⟩

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.physical
#print axioms HeapBounds.HeldSites.Calendar.Matching.count
