import HeapBounds.PhysicalSupport

/-! Distinct physical rows occupy disjoint sites and exclude every
unused key above the 31-key level. -/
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


def image (s : Inventory.Sample k) (i : Matching.Top k) :=
  (List.range 31).map (labelMap ((chosen s i).1.site s))

theorem image_eq (s : Inventory.Sample k) (i : Matching.Top k) :
    (l.full (row s i)).keys.Perm (image s i) :=
  (exact_keys (valid_at (chosen s i).1 (chosen s i).2 s) _).trans
    ((perm_at _ _ _).map _)

theorem row_unique (s : Inventory.Sample k) (i : Matching.Top k) :
    (l.full (row s i)).keys.Nodup := by
  refine (image_eq s i).symm.nodup (List.Nodup.map_on ?_ List.nodup_range)
  intro x hx y hy e
  rw [labelMap_apply _ (List.mem_range.mp hx),labelMap_apply _ (List.mem_range.mp hy)] at e
  exact congrArg Fin.val (((chosen s i).1.site s).injective (Fin.ext e))

theorem row_mem {s : Inventory.Sample k} {i : Matching.Top k} {x : ℕ}
    (h : x ∈ (l.full (row s i)).keys) :
    ∃ a : Fin 31, x = ((chosen s i).1.site s a).val := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((image_eq s i).mem_iff.mp h)
  exact ⟨⟨j,List.mem_range.mp hj⟩,labelMap_apply _ _⟩

theorem apart (s : Inventory.Sample k) {i j : Matching.Top k} (ne : i ≠ j) :
    List.Disjoint (l.full (row s i)).keys (l.full (row s j)).keys := by
  rw [List.disjoint_left]
  intro x hi hj
  obtain ⟨a,e⟩ := row_mem hi
  obtain ⟨b,f⟩ := row_mem hj
  have w : Apart (chosen s i).1 (chosen s j).1 :=
    Sheet.disjoint (sheet (feasible (enough (i:=expand i) i.isLt) s)) ne
  exact w.separate s a b (Fin.ext (e.symm.trans f))

theorem outside (p : Slot k) (s : Inventory.Sample k) (a : Fin 31) :
    2^k/32-1 ≤ (p.site s a).val := by
  have h : p.site s a ∈ Set.range (p.site s) := ⟨a,rfl⟩
  rcases place_mem h with m|⟨i,m⟩|⟨j,m⟩
  · rw [m]
    simp only [lastKey]
    omega
  · rw [← m]
    rcases pair_range s p.left i with e|⟨x,_,u,z,e⟩
    · rw [e]; simp only [freeSite]; omega
    · rw [e]
      change _ ≤ Lower.position (2^k/8) (source s x).val z.val
      unfold Lower.position
      split_ifs <;> omega
  · rw [← m]
    rcases pair_range s p.right j with e|⟨x,_,u,z,e⟩
    · rw [e]; simp only [freeSite]; omega
    · rw [e]
      change _ ≤ Lower.position (2^k/8) (source s x).val z.val
      unfold Lower.position
      split_ifs <;> omega

end
end HeapBounds.HeldVisit.Physical
