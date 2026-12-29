import HeapBounds.PartnerLaw

/-!
# The lower T branch as an insertion into six

Remove the confirmed root t from the old fourteen and transfer the
first fresh label to the winning six. The field retains all outside
labels for the next insertion. The tests of x can be rewritten as the
marked inequalities of a new seven, with no restrictions left over.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

abbrev outer (l : Word) (b : Block) (z : Ready) := (l ++ b.keys) ++ z.keys

def Field (s : Sample) (y r : ℕ) (b : Block) (z : Ready) (l : Word) (P : Condition) :=
  Draw s (y :: r :: outer l b z)
    (fun v => Higher v r (outer l b z) ∧ (P v ∧ L7 b v) ∧ L15 z v)

def Inner (s : Sample) (x y r : ℕ) (b : Block) (z : Ready) (a c : Triple) (k : Bool) :=
  Field s y r b z (x :: (a.keys ++ c.keys)) (L6 a c k)

variable {s : Sample} {x y r : ℕ} {b w : Block} {z : Ready} {l n : Word}
    {P Q : Condition} {a c : Triple}

namespace Field

theorem project (d : Field s y r b z l P) (h : LocalTo l P) : Draw s l P := by
  have u := h.both (local7 b)
  have j := u.both (local15 z)
  exact ((((Draw.discard d (j.top _)).remove j).proj u (local15 _)).1.proj h (local7 _)).1

theorem shift (d : Field s y r b z l P) (p : l.Perm n) (eq : ∀ v, P v ↔ Q v) :
    Field s y r b z n Q := by
  have e : (outer l b z).Perm (outer n b z) := (p.append_right _).append_right _
  exact Draw.convert d ((e.cons _).cons _) (fun v =>
    and_congr (high_perm e) (and_congr (and_congr (eq v) Iff.rfl) Iff.rfl))

theorem win {i j : ℕ} (d : Field s y r b z l P) (u : i ∈ l) (v : j ∈ l) :
    Field (high s i j) y r b z l (fun t => P t ∧ t i > t j) := by
  have sub : l ⊆ y :: r :: outer l b z := fun _ h => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))
  apply (Draw.win d (sub u) (sub v)).convert .rfl
  tauto

theorem lose {i j : ℕ} (d : Field s y r b z l P) (u : i ∈ l) (v : j ∈ l) (ne : i ≠ j) :
    Field (low s i j) y r b z l (fun t => P t ∧ t j > t i) := by
  have sub : l ⊆ y :: r :: outer l b z := fun _ h => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))
  apply (Draw.below_of d (sub u) (sub v) ne).convert .rfl
  tauto

theorem window (d : Field s y r b z w.keys (L7 w)) :
    Window s y ⟨r,w,b,false⟩ := by
  refine ⟨z.keys,L15 z,rfl,local15 _,?_⟩
  apply Draw.convert d .rfl
  simp [L14,outer]

theorem under (d : Field s y r b z l P) (hx : x ∈ l) :
    ∀ σ ∈ s, ¬value σ x > value σ r :=
  fun _ h => not_lt_of_gt ((Draw.holds d h).1 _ (List.mem_append_left _
    (List.mem_append_left _ hx)))

end Field

theorem start {i : Inventory31} {t : Staged} {h : Log} {σ : Ranks 31}
    (e : Executes i.make (value σ) h t) (u : Prepared t h) :
    let w := t.held.win
    let D := u.frame (reach e u stop)
    Inner (low (onT D) t.x w.root) t.x t.y w.root t.held.alt t.ready
      w.first w.other w.known := by
  let D := u.frame (reach e u stop)
  have eq : onT D = low (paths 31 (i.make stop) h) t.ready.root t.held.win.root := by
    ext τ; rw [onT_mem D τ,low,mem_filter]; rfl
  have a := draw e u
  have z : t.ready.root ∈ t.labels :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have w : t.held.win.root ∈ t.labels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
  have ne : t.ready.root ≠ t.held.win.root :=
    Ne.symm ((List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp a.unique).2).2).2.2 _
      (List.mem_append_left _ List.mem_cons_self) _ List.mem_cons_self)
  have nt : t.x ≠ t.held.win.root := fun g =>
    (List.nodup_cons.mp (List.nodup_cons.mp a.unique).2).1
      (by rw [g]; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have q := (a.below_of z w ne).below_of (List.mem_cons_of_mem _ List.mem_cons_self) w nt
  dsimp only
  rw [eq]
  apply q.convert ((List.Perm.swap _ _ _).cons _)
  intro v
  have one := ordered7 t.held.win t.held.alt v
  unfold L31
  rw [one]
  simp only [outer,List.cons_append,higher_append]
  have e' (l : Word) : Higher v t.held.win.root (t.x :: l) ↔
      v t.held.win.root > v t.x ∧ Higher v t.held.win.root l := by simp [Higher]
  rw [e']
  simp only [higher_append]
  constructor
  · rintro ⟨⟨⟨⟨h,k⟩,m⟩,j⟩,n⟩
    exact ⟨⟨n,⟨h.1,h.2⟩,(larger m.1).mpr j⟩,k,m⟩
  · rintro ⟨⟨n,⟨h,j⟩,k⟩,i,m⟩
    exact ⟨⟨⟨⟨⟨h,j⟩,i⟩,m⟩,(larger m.1).mp k⟩,n⟩

theorem faces (u : Inner s x y r b z a c false) :
    Inner (high s a.root c.root) x y r b z a c true ∧
    Inner (low s a.root c.root) x y r b z c a true := by
  have d := Field.project u ((local6 _ _ _).free x)
  have ne : a.root ≠ c.root := (List.nodup_append.mp (List.nodup_cons.mp d.unique).2).2.2
    _ List.mem_cons_self _ List.mem_cons_self
  have i : a.root ∈ x :: (a.keys ++ c.keys) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have j : c.root ∈ x :: (a.keys ++ c.keys) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  constructor
  · apply (Field.win u i j).shift .rfl
    simp [L6]
  · apply (Field.lose u i j ne).shift (List.perm_append_comm.cons _)
    simp [L6,and_comm]

theorem sorts (u : Inner s x y r b z a c true) (n : a.known = false) :
    Inner (high s a.first a.other) x y r b z ⟨a.root,a.first,a.other,true⟩ c true ∧
    Inner (low s a.first a.other) x y r b z ⟨a.root,a.other,a.first,true⟩ c true := by
  have d := Field.project u ((local6 _ _ _).free x)
  have nd := (List.nodup_append.mp (List.nodup_cons.mp d.unique).2).1
  have ne : a.first ≠ a.other := fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (e ▸ List.mem_cons_self)
  have i : a.first ∈ x :: (a.keys ++ c.keys) := by simp [Triple.keys]
  have j : a.other ∈ x :: (a.keys ++ c.keys) := by simp [Triple.keys]
  constructor
  · apply (Field.win u i j).shift .rfl
    simp only [L6,L3,L2,n,Bool.false_eq_true,false_implies,true_implies]
    tauto
  · apply (Field.lose u i j ne).shift
      ((((List.Perm.swap _ _ _).cons _).append_right _).cons _)
    simp [L6,L3,L2,n,Higher]
    tauto
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.start
#print axioms HeapBounds.HeldVisit.Posterior.Exact.sorts
