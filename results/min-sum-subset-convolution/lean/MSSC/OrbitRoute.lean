import MSSC.OrbitGroup

/-! Routing by a key distributes all occurrences across disjoint groups.
Input labels may repeat. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering GridK MosaicK

variable {n : Nat}

theorem filter_groups_perm {α : Type} (ps : List (List (Index n)))
    (nd : ps.flatten.Nodup) (xs : List α) (key : α → Index n)
    (cover : ∀ x ∈ xs, key x ∈ ps.flatten) :
    (ps.flatMap fun p => xs.filter fun x => decide (key x ∈ p)).Perm xs := by
  induction ps generalizing xs with
  | nil =>
    have empty : xs = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => List.not_mem_nil (cover x hx)
    rw [empty,List.flatMap_nil]
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    obtain ⟨_,nd,dis⟩ := nd
    let here := fun x => decide (key x ∈ p)
    let rest := xs.filter fun x => !here x
    have left (x : α) (hx : x ∈ rest) : key x ∈ ps.flatten := by
      obtain ⟨mem,skip⟩ := List.mem_filter.mp hx
      have hit := cover x mem
      rw [List.flatten_cons,List.mem_append] at hit
      exact hit.resolve_left (by simpa [here] using skip)
    have eq : (ps.flatMap fun q => xs.filter fun x => decide (key x ∈ q)) =
        (ps.flatMap fun q => rest.filter fun x => decide (key x ∈ q)) := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro q hq
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hit : key x ∈ q
      · have miss : key x ∉ p := fun h =>
          dis _ h _ (List.mem_flatten.mpr ⟨q,hq,hit⟩) rfl
        simp [here,hit,miss]
      · simp [hit]
    rw [List.flatMap_cons,eq]
    exact (List.Perm.append_left _ (ih nd rest left)).trans (List.filter_append_perm here xs)

theorem route_perm (F : Fin n → Bool) (D : MapSpec n) (J : Index n) (R m : Nat)
    (labels : List (Join.Label n))
    (right : ∀ l ∈ labels, ∀ j, F j = true → bitsOf J j = bitsOf l.2 j) :
    ((groups F D J R m).flatMap fun p =>
      labels.filter fun l => decide (base F D (shiftFor F D J l) l ∈ p)).Perm labels := by
  apply filter_groups_perm (groups F D J R m) _ labels (fun l => base F D (shiftFor F D J l) l)
  · intro l hl
    rw [groups,pools_flatten]
    exact selected F D J l (right l hl)
  · rw [groups,pools_flatten]
    exact rows_nodup F D J

end MSSC.RAM.Flow.OrbitK
