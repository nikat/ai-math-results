import HeapBounds.PhysicalModel

/-! The exact posterior orders of threes, sevens and fifteens,
with a separate proof for an unresolved order at the bottom. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
variable {ρ : ℕ → ℕ} {a b : Heap} {f g : Forest} {x y : ℕ}

theorem Model.pending (h : Model ρ b g) (r m i j : ℕ) :
    Model ρ (.node r .Q (.node m .D (.tip i) (.tip j)) b)
      (.pair (Forest.insert (ρ m) (top (ρ i) (single (ρ j)))) (top (ρ b.root) g)) := by
  constructor
  · rw [Heap.keys_node,List.map_cons,List.map_append]
    exact (List.Perm.append (List.Perm.refl _) h.keys).cons _
  · intro u
    let a := Forest.insert (ρ m) (top (ρ i) (single (ρ j)))
    let t := top (ρ b.root) g
    change (Higher u (ρ r) (a.keys ++ t.keys) ∧ a.holds u ∧ t.holds u) ↔
      wait _ _ _ ∧ sharp _ b ∧ u (ρ r) > u (ρ b.root)
    rw [higher_append,← h.order]
    have nice : (Higher u (ρ r) a.keys ∧ a.holds u) ↔
        wait (u ∘ ρ) r (.node m .D (.tip i) (.tip j)) := by
      simp [a,Forest.insert,single,Higher,Forest.keys,Forest.holds,wait,fst,snd,Heap.root]
      omega
    constructor
    · rintro ⟨⟨p,q⟩,z,w⟩
      exact ⟨nice.mp ⟨p,z⟩,w,(crown _ _ _ _ w).mp q⟩
    · rintro ⟨p,z,w⟩
      exact ⟨⟨(nice.mpr p).1,(crown _ _ _ _ z).mpr w⟩,(nice.mpr p).2,z⟩

theorem block_model {v : Val} {t : Heap} (h : Valid v 2 t) (ρ : ℕ → ℕ) :
    Model ρ t (sevenLabels.l.body (block ρ t).2) := by
  cases h with
  | @node a b x _ m p q _ _ r =>
    cases m with
    | U => exact (base_model p ρ).fork (base_model q ρ) _
    | D => exact (base_model p ρ).directed (base_model q ρ) _
    | E0 | E1 => have n : 1 = 3 := r.2.2.1; contradiction
    | Q => exact False.elim r
  | @due x a b hp h _ =>
    cases hp
    exact (base_model h ρ).pending _ _ _ _

theorem side_model {v : Val} {t : Heap} (h : Valid v 3 t) (ρ : ℕ → ℕ) :
    Model ρ t (fifteenLabels.l.body (side ρ t).2) := by
  cases h with
  | @node a b x _ m p q _ _ r =>
    cases m with
    | U => exact (block_model p ρ).fork (block_model q ρ) _
    | D => exact (block_model p ρ).directed (block_model q ρ) _
    | E0 | E1 => have n : 2 = 3 := r.2.2.1; contradiction
    | Q => exact False.elim r
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.side_model
