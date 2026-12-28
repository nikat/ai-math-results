import DualColoring.Bridge

/-!
# Executable degree deletion

At each step scan the surviving vertices in their original order.
Remove the first vertex whose degree is below the fixed color limit.
This implementation favors a transparent specification and recomputes
degrees after each deletion.
-/

namespace DualColoring.Graph

variable (G : Graph) {V : List Nat} {r k : Nat}

private theorem erase_lt {v : Nat} (hv : v ∈ V) : (V.erase v).length < V.length := by
  have h := (List.perm_cons_erase hv).length_eq
  rw [List.length_cons] at h
  omega

def peel (V : List Nat) (r : Nat) : List Nat :=
  match _h : V.find? (fun v => decide (G.degree V v < r)) with
  | none => V
  | some v => peel (V.erase v) r
termination_by V.length
decreasing_by exact erase_lt (List.mem_of_find?_eq_some _h)

theorem peel_correct {V : List Nat} (nd : V.Nodup) (r : Nat) :
    let W := G.peel V r
    W.Sublist V ∧ (G.Colorable V r ↔ G.Colorable W r) ∧
      ∀ x ∈ W, r ≤ G.degree W x := by
  rw [peel]
  split
  next h =>
    refine ⟨List.Sublist.refl _, Iff.rfl, ?_⟩
    intro x hx
    exact Nat.le_of_not_gt (fun lt => List.find?_eq_none.mp h x hx (decide_eq_true lt))
  next v h =>
    have hv := List.mem_of_find?_eq_some h
    have hd : G.degree V v < r := by simpa using List.find?_some h
    have lt := erase_lt hv
    obtain ⟨sub, col, stable⟩ := peel_correct (nd.erase v) r
    exact ⟨sub.trans List.erase_sublist, (G.delete_iff nd hv hd).trans col, stable⟩
termination_by V.length

/-- The computed residual instance has the same decision, with its
vertices indexed by positions and all complementary degrees below t. -/
theorem peel_specification (nd : V.Nodup) (le : k ≤ V.length) :
    let W := G.peel V (V.length-k)
    let t := W.length - (V.length-k)
    W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧ t ≤ k ∧
      (∀ i, i < W.length → (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      (G.Colorable V (V.length-k) ↔
        ∃ P ∈ Circuit.parts (G.relabel W).choices W.length (fun _ => true), gain P = t) := by
  let r := V.length - k
  let W := G.peel V r
  let t := W.length - r
  obtain ⟨sub, col, stable⟩ := G.peel_correct nd r
  have len : W.length ≤ V.length := sub.length_le
  refine ⟨sub.subset, nd.sublist sub, len, ?_, ?_, ?_⟩
  · change t ≤ k
    unfold t r
    omega
  · intro i hi
    have mem : W[i]! ∈ W := by rw [getElem!_pos W i hi]; exact List.getElem_mem _
    have ge : r ≤ (G.relabel W).degree (List.range W.length) i := by
      rw [G.relabel_degree]
      exact stable _ mem
    have bound := (G.relabel W).complement_degree_lt List.nodup_range
      (List.mem_range.mpr hi) ge
    rw [List.length_range] at bound
    exact bound
  · change G.Colorable V r ↔ ∃ P ∈ Circuit.parts (G.relabel W).choices W.length
      (fun _ => true), gain P = t
    have ht : t ≤ (List.range W.length).length := by
      rw [List.length_range]
      exact Nat.sub_le _ _
    rw [col, ← (G.relabel W).range_parts, ← (G.relabel W).dual_iff_exact_gain ht,
      G.relabel_colorable, List.length_range]
    by_cases h : r ≤ W.length
    · have he : W.length - t = r := by unfold t; omega
      rw [he]
    · have empty : W = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro x hx
        have h1 : r ≤ G.degree W x := stable x hx
        have h2 : G.degree W x ≤ W.length := List.length_filter_le _ _
        omega)
      change G.Colorable W r ↔ G.Colorable W (W.length - t)
      rw [empty]
      exact iff_of_true ⟨fun _ => 0, by simp, by simp⟩ ⟨fun _ => 0, by simp, by simp⟩

end DualColoring.Graph
