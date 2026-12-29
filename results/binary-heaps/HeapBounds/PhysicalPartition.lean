import HeapBounds.PhysicalDisjoint

/-! The matched forest and the residual roots cover the input
permutation exactly once. -/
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


def labels (s : Inventory.Sample k) (i : Matching.Top k) := (l.full (row s i)).keys

theorem keys (s : Inventory.Sample k) : (frontier s).keys =
    List.range (2^k/32-1) ++ (List.finRange (2^k/32)).flatMap (labels s) := by
  rw [frontier,Forest.pack_keys,List.flatMap_append,residual,rows,List.ofFn_eq_map,
    List.flatMap_map,List.flatMap_map]
  have h (ns : List ℕ) : ns.flatMap (fun i => (Forest.single i).keys) = ns := by
    induction ns with
    | nil => rfl
    | cons y ys ih => exact congrArg (List.cons y) ih
  rw [h]
  rfl

theorem row_bound (s : Inventory.Sample k) {i : Matching.Top k} {x : ℕ} (h : x ∈ labels s i) :
    2^k/32 - 1 ≤ x ∧ x < 2^k-1 := by
  obtain ⟨a,rfl⟩ := row_mem h
  exact ⟨outside _ _ _,Fin.isLt _⟩

theorem length (s : Inventory.Sample k) (is : List (Matching.Top k)) :
    (is.flatMap (labels s)).length = 31 * is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have e : (labels s i).length = 31 := l.full_size _
    rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons]
    omega

theorem perm (hk : 5 ≤ k) (s : Inventory.Sample k) :
    (frontier s).keys.Perm (List.range (2^k-1)) := by
  rw [keys]
  apply List.Subperm.perm_of_length_le
  · apply List.Nodup.subperm
    · rw [List.nodup_append]
      refine ⟨List.nodup_range,List.nodup_flatMap.mpr ⟨fun i _ => row_unique s i,?_⟩,?_⟩
      · exact List.Pairwise.imp (fun h => apart s h) (List.nodup_finRange _)
      · intro x hx y h e
        subst y
        obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
        exact Nat.not_lt.mpr (row_bound s m).1 (List.mem_range.mp hx)
    · intro x h
      apply List.mem_range.mpr
      rcases List.mem_append.mp h with q|q
      · have := List.mem_range.mp q
        omega
      · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp q
        exact (row_bound s m).2
  · rw [List.length_range,List.length_append,List.length_range,length,List.length_finRange]
    obtain ⟨m,h⟩ := Nat.pow_dvd_pow 2 hk
    omega

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.perm
