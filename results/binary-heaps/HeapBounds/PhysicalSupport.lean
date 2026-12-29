import HeapBounds.PhysicalBooks
import HeapBounds.PhysicalLocal

/-! The joint fibre of all allocated groups is exactly their forest
of order constraints together with the untouched labels. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}


theorem seen_all (s : Inventory.Sample k) :
    s ∈ Forest.ranks (2^k-1) (frontier s) := by
  rw [Forest.mem,frontier,Forest.pack_holds]
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [Forest.single,Forest.holds,Forest.keys,Higher]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact meets _ _ _

theorem picked (h : t ∈ Forest.ranks (2^k-1) (frontier s)) (i : Matching.Top k) :
    (l.full (row s i)).holds (value t) := by
  rw [Forest.mem,frontier,Forest.pack_holds] at h
  exact h _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem seen_book (hk : 5 ≤ k) (h : t ∈ Forest.ranks (2^k-1) (frontier s)) : SameBook s t :=
  consistent.book hk (fun i => (readback (chosen_on s i) (picked h i)).1)

theorem seen_row (hk : 5 ≤ k) (h : t ∈ Forest.ranks (2^k-1) (frontier s)) : row t = row s := by
  have b := seen_book hk h
  funext i
  have c : chosen s i = chosen t i := stable _ _ (quota_eq b) (pool_eq b) _
  let p := (chosen s i).1
  let d := (chosen s i).2
  have q : p.output d s = result d (Lower.compress (p.site s) t) :=
    (readback (chosen_on s i) (picked h i)).2
  rw [b.toAlike.places] at q
  change p.output d s = p.output d t at q
  unfold row
  rw [← c]
  change group (labelMap (p.site t)) (p.output d t) = group (labelMap (p.site s)) (p.output d s)
  rw [b.toAlike.places,q]

theorem support (hk : 5 ≤ k) (s : Inventory.Sample k) :
    univ.filter (fun t => row t = row s) = Forest.ranks (2^k-1) (frontier s) := by
  ext t
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨fun h => ?_,seen_row hk⟩
  have a : frontier t = frontier s := by unfold frontier rows; rw [h]
  rw [← a]
  exact seen_all _

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.support
