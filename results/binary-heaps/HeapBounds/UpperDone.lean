import HeapBounds.UpperJoin

/-! A terminal tree inherits the constraints of the posterior below its
root. Stronger constraints on the sibling order can be forgotten. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
structure Done (k r : ℕ) (t : Tree) (p : Forest) : Prop where
  perfect : Perfect k t
  perm : t.keys.Perm (r :: p.keys)
  correct : ∀ v, (top r p).holds v → t.Heap v

namespace Done
variable {k r s m j : ℕ} {x y : Tree} {u w : Forest}

theorem leaf (r : ℕ) : Done 1 r (.node r .nil .nil) empty :=
  ⟨.step .zero .zero,.refl _,fun _ _ => ⟨trivial,trivial,by simp [Tree.keys]⟩⟩

theorem strengthen (h : Done k r x u) (p : u.keys.Perm w.keys)
    (f : ∀ v, w.holds v → u.holds v) : Done k r x w := by
  refine ⟨h.perfect,h.perm.trans (p.cons r),?_⟩
  exact fun v e => h.correct v ⟨fun i a => e.1 _ (p.mem_iff.mp a), f v e.2⟩

theorem pair (h : Done k s x u) (g : Done k j y w) (r : ℕ) :
    Done (k+1) r (.node r x y) (race s j u w) := by
  have p : (x.keys ++ y.keys).Perm (race s j u w).keys := h.perm.append g.perm
  exact ⟨.step h.perfect g.perfect,p.cons r, fun v e =>
    ⟨h.correct v e.2.1,g.correct v e.2.2,fun i a => (e.1 _ (p.mem_iff.mp a)).le⟩⟩

theorem dir (h : Done k s x u) (g : Done k j y w) (r : ℕ) :
    Done (k+1) r (.node r x y) (top s (.pair u (.top j w))) :=
  (h.pair g r).strengthen (win_perm s j u w).symm (fun v e => ((win_eq s j u w v).mp e).1)

theorem guard₀ (h : Done k s x (top m u)) (g : Done k j y w) (r : ℕ) :
    Done (k+1) r (.node r x y) (top s (.top m (.pair u (.top j w)))) :=
  (h.dir g r).strengthen ((win_perm m j u w).symm.cons s)
    (fun v e => ⟨e.1,((win_eq m j u w v).mp e.2).1⟩)

theorem guard₁ (h : Done k s x (top m u)) (g : Done k j y w) (r : ℕ) :
    Done (k+1) r (.node r x y) (top s (.top j (.pair (.top m u) w))) := by
  have p : (race m j u w).keys.Perm (top j (.pair (.top m u) w)).keys := List.perm_middle
  refine (h.dir g r).strengthen (p.cons s) ?_
  intro v e
  exact ⟨fun i a => e.1 _ (p.mem_iff.mp a),e.2.2.1,
    fun i a => e.2.1 i (List.mem_append_right _ a),e.2.2.2⟩

end Done

end
end HeapBounds.Upper
