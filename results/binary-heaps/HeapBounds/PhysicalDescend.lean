import HeapBounds.PhysicalAscend

/-! At the last level a delayed descent records only the order of
the tested pair. A loss in a larger block restores the direction
from the promoted root. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


variable {v : Val} {P : Condition} {k : K} {r x d : ℕ} {t : Heap} {m : Mark}

theorem leaf (delay : Bool) (a b : ℕ) (hm : m = .U ∨ m = .D)
    (go : Revert v 1 x (.node r m (.tip a) (.tip b)) k P) :
    Pull v (fun f => atTriple x r m (.tip a) (.tip b) delay false (fun e y => k e y f))
      (fun u => sharp u (.node r m (.tip a) (.tip b)) ∧ P u) := by
  unfold atTriple
  by_cases h : delay && !false && decide (m = .U)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,_⟩,rfl⟩ := h
    simp only [Bool.not_false,Bool.and_true,decide_true,ite_true,Heap.root]
    apply branch
    · apply branch
      · refine (go .high (.node r .U (.tip a) (.tip b))
          ⟨.node (.tip a) (.tip b) (.inl rfl),rfl⟩).map ?_
        rintro u ⟨⟨q,w⟩,p⟩
        exact ⟨⟨⟨q,p⟩,lt_trans q.2.2.1 w⟩,w⟩
      · refine (go .issue (.node b .D (.tip x) (.tip a)) rfl).map ?_
        rintro u ⟨⟨c,f,g⟩,p⟩
        exact ⟨⟨⟨⟨trivial,trivial,lt_trans g f,c,trivial⟩,p⟩,g⟩,f⟩
    · refine (go .issue (.node b .D (.tip a) (.tip x)) rfl).map ?_
      rintro u ⟨⟨c,f,g⟩,p⟩
      exact ⟨⟨⟨trivial,trivial,f,c,trivial⟩,p⟩,g⟩
  · simp only [h]
    let g (i j : Heap) (f : Heap → Prog) :=
      greater x i.root (ascent x r false .D i j (fun e y => k e y f))
        (k .low (.node i.root .U (.tip x) j) f)
    exact orient hm g (fun i j u => sharp u (.node r .D i j) ∧ P u)
      (leaves _ rfl go a b) (leaves _ rfl go b a) (fun _ _ _ h => h)

def again (x r : ℕ) (w b : Heap) (k : K) : K := fun result z f =>
  match result with
  | .high => ascent x r false .D z b (fun e y => k e y f)
  | .low => k .low (.node w.root .U z b) f
  | .issue => k .low (.node w.root .Q z b) f

def sibling (r : ℕ) (w b : Heap) (u : Val) :=
  sharp u b ∧ u r > u w.root ∧ u r > u b.root ∧ u w.root > u b.root

theorem descend {w b : Heap} (j : Core d b)
    (root : t.root = r) (go : Revert v (d+1) x t k P) :
    Revert v d x w (again x r w b k) (fun u => sibling r w b u ∧ P u) := by
  subst r
  intro i z h
  cases i with
  | high =>
    obtain ⟨c,e⟩ : Core d z ∧ z.root = w.root := h
    refine (ascending c j rfl go).map ?_
    rintro u ⟨⟨⟨a,b',g,f,y⟩,s⟩,p⟩
    change u z.root > u b.root at y
    rw [e] at g y s
    exact ⟨⟨a,s⟩,⟨b',g,f,y⟩,p⟩
  | low =>
    refine (go .low (.node w.root .U z b) trivial).map ?_
    rintro u ⟨⟨⟨a,b',g,f,_⟩,s⟩,p⟩
    exact ⟨⟨a,g⟩,⟨b',s,lt_trans f s,f⟩,p⟩
  | issue =>
    refine (go .low (.node w.root .Q z b) trivial).map ?_
    rintro u ⟨⟨⟨a,b',f⟩,s⟩,p⟩
    exact ⟨a,⟨b',s,lt_trans f s,f⟩,p⟩

end
end HeapBounds.HeldVisit.Physical
