import HeapBounds.PhysicalRows
import HeapBounds.PhysicalUndo

/-! Equivalence of a strict output order with the rooted forest
used by upper-level comparison drivers. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest

structure Model (ρ : ℕ → ℕ) (a : Heap) (f : Forest) : Prop where
  keys : (Forest.top (ρ a.root) f).keys.Perm (a.keys.map ρ)
  order : ∀ u, (Forest.top (ρ a.root) f).holds u ↔ sharp (u ∘ ρ) a

variable {ρ : ℕ → ℕ} {a b : Heap} {f g : Forest} {x y : ℕ}

theorem crown (v : Val) (x y : ℕ) (t : Forest) (h : (top y t).holds v) :
    Higher v x (top y t).keys ↔ v x > v y := by
  refine ⟨fun p => p _ List.mem_cons_self,?_⟩
  intro p i hi
  rcases List.mem_cons.mp hi with rfl|q
  · exact p
  · exact lt_trans (h.1 i q) p

theorem Model.tip (ρ : ℕ → ℕ) (i : ℕ) : Model ρ (.tip i) .empty :=
  ⟨List.Perm.refl _,fun _ => by simp [sharp,holds,Forest.keys,Higher]⟩

theorem Model.fork (h : Model ρ a f) (j : Model ρ b g) (r : ℕ) :
    Model ρ (.node r .U a b) (race (ρ a.root) (ρ b.root) f g) := by
  constructor
  · rw [Heap.keys_node,List.map_cons,List.map_append]
    exact (h.keys.append j.keys).cons _
  · intro u
    let A := top (ρ a.root) f
    let B := top (ρ b.root) g
    change (Higher u (ρ r) (A.keys ++ B.keys) ∧ A.holds u ∧ B.holds u) ↔
      sharp _ a ∧ sharp _ b ∧ u (ρ r) > u (ρ a.root) ∧ u (ρ r) > u (ρ b.root) ∧ True
    rw [higher_append,← h.order,← j.order]
    constructor
    · rintro ⟨⟨s,t⟩,i,k⟩
      exact ⟨i,k,(crown _ _ _ _ i).mp s,(crown _ _ _ _ k).mp t,trivial⟩
    · rintro ⟨i,k,s,t,_⟩
      exact ⟨⟨(crown _ _ _ _ i).mpr s,(crown _ _ _ _ k).mpr t⟩,i,k⟩

theorem Model.directed (h : Model ρ a f) (j : Model ρ b g) (r : ℕ) :
    Model ρ (.node r .D a b) (win (ρ a.root) (ρ b.root) f g) := by
  refine ⟨(h.fork j r).keys,fun u => ?_⟩
  let w := win (ρ a.root) (ρ b.root) f g
  let t := race (ρ a.root) (ρ b.root) f g
  change (Higher u (ρ r) t.keys ∧ w.holds u) ↔ _
  rw [win_eq,← and_assoc]
  change ((top (ρ r) t).holds u ∧ _) ↔ _
  erw [(h.fork j r).order]
  simp only [sharp,reduceCtorEq,ite_false,directedEdge,Function.comp_apply]
  tauto

theorem Model.flag (h : Model ρ a f) (j : Model ρ b g) (r : ℕ) (known : Bool) :
    Model ρ (.node r (if known then .D else .U) a b)
      (if known then win (ρ a.root) (ρ b.root) f g else race (ρ a.root) (ρ b.root) f g) := by
  cases known
  · exact h.fork j r
  · exact h.directed j r

theorem base_model {v : Val} {t : Heap} (h : Valid v 1 t) (ρ : ℕ → ℕ) :
    Model ρ t (Base.model.l.body (base ρ t).2) := by
  cases h with
  | @node a b x _ m p q _p _q r =>
    cases p
    rename_i i
    cases q
    rename_i j
    cases m with
    | U => exact (Model.tip ρ _).fork (Model.tip ρ _) _
    | D =>
      refine ⟨List.Perm.refl _,fun u => ?_⟩
      change (top (ρ x) (top (ρ i) (single (ρ j)))).holds u ↔ _
      simp [sharp,directedEdge,Heap.root,holds,Forest.keys,Higher,single]
      tauto
    | E0 | E1 => have n : 0 = 3 := r.2.2.1; contradiction
    | Q => exact False.elim r
end
end HeapBounds.HeldVisit.Physical
