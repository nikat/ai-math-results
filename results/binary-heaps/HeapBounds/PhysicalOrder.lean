import HeapBounds.PhysicalPieces

/-! The second stored comparison at a guard is exactly one
additional edge below the root and its successor. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
variable {ρ : ℕ → ℕ} {a b : Heap} {f g : Forest}

theorem Model.guardZero (h : Model ρ a (top (ρ (fst a).root) f))
    (j : Model ρ b g) (r : ℕ) :
    Model ρ (.node r .E0 a b) (top (ρ a.root) (win (ρ (fst a).root) (ρ b.root) f g)) := by
  let c := (Ctx.hole.above (ρ r)).above (ρ a.root)
  refine ⟨(h.directed j r).keys,fun u => ?_⟩
  refine (c.extend (win_perm _ _ _ _) (win_eq _ _ _ _ u)).trans ?_
  exact (and_congr_left fun _ => (h.directed j r).order u).trans (by
    simp only [sharp,reduceCtorEq,ite_false,directedEdge,Function.comp_apply]; tauto)

theorem Model.guardOne (h : Model ρ a (top (ρ (fst a).root) f))
    (j : Model ρ b g) (r : ℕ) :
    Model ρ (.node r .E1 a b) (top (ρ a.root) (win (ρ b.root) (ρ (fst a).root) g f)) := by
  let c := (Ctx.hole.above (ρ r)).above (ρ a.root)
  let t := top (ρ b.root) g
  let w := top (ρ (fst a).root) f
  have p := (win_perm (ρ b.root) (ρ (fst a).root) g f).trans (Forest.comm t w).perm
  refine ⟨(c.perm p).trans (h.directed j r).keys,fun u => ?_⟩
  have e := (win_eq (ρ b.root) (ρ (fst a).root) g f u).trans
    (and_congr_left fun _ => (Forest.comm t w).iff u)
  refine (c.extend p e).trans ?_
  exact (and_congr_left fun _ => (h.directed j r).order u).trans (by
    simp only [sharp,reduceCtorEq,ite_false,directedEdge,Function.comp_apply]; tauto)

theorem gate_model {v : Val} (h : Valid v 3 a) (o : openDirected a) (ρ : ℕ → ℕ) :
    Model ρ a (top (ρ (fst a).root) (fifteenLabels.l.rest (gate ρ a))) := by
  cases a with
  | tip => exact False.elim o
  | node _ m _ _ =>
    change m = .D at o
    subst m
    exact side_model h ρ

theorem group_model {v : Val} {t : Heap} (h : Valid v 4 t) (ρ : ℕ → ℕ) :
    Model ρ t (l.body (group ρ t).2) := by
  cases h with
  | @node a b x _ m p q _ _ r =>
    cases m with
    | U => exact (side_model p ρ).fork (side_model q ρ) _
    | D => exact (side_model p ρ).directed (side_model q ρ) _
    | E0 => exact (gate_model p r.2.2.2 ρ).guardZero (side_model q ρ) _
    | E1 =>
      have m := (gate_model p r.2.2.2 ρ).guardOne (side_model q ρ) x
      let c := ((Ctx.hole.above (ρ x)).above (ρ a.root)).above (ρ b.root)
      have e := (Forest.comm (.top (ρ (fst a).root) (fifteenLabels.l.rest (gate ρ a)))
        (fifteenLabels.l.body (side ρ b).2)).lift c
      exact ⟨e.perm.trans m.keys,fun u => (e.iff u).trans (m.order u)⟩
    | Q => exact False.elim r

theorem exact_order {v : Val} {t : Heap} (h : Valid v 4 t) (ρ : ℕ → ℕ) (u : Val) :
    (l.full (group ρ t)).holds u ↔ sharp (u ∘ ρ) t := (group_model h ρ).order u

theorem exact_keys {v : Val} {t : Heap} (h : Valid v 4 t) (ρ : ℕ → ℕ) :
    (l.full (group ρ t)).keys.Perm (t.keys.map ρ) := (group_model h ρ).keys
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.exact_order
#print axioms HeapBounds.HeldVisit.Physical.exact_keys
