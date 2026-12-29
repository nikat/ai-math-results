import HeapBounds.PhysicalUndo

/-! Reconstruct a selected direction and the old root from the
output of an ascending comparison. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


variable {v : Val} {P : Condition} {k : K} {r x d : ℕ} {a b w z t : Heap} {m : Mark}

theorem orient (hm : m = .U ∨ m = .D) (f : Heap → Heap → Cmd Heap)
    (F : Heap → Heap → Condition)
    (a₁ : Pull v (f a b) (F a b)) (a₂ : Pull v (f b a) (F b a))
    (valid : ∀ u i j, F i j u → sharp u (.node r .D i j) ∧ P u) :
    Pull v (fun k => expose m a b (fun i j => f i j k))
      (fun u => sharp u (.node r m a b) ∧ P u) := by
  rcases hm with rfl|rfl
  · simp only [expose,reduceCtorEq,ite_false]
    apply branch
    · exact a₁.map fun u h => by
        obtain ⟨⟨g,t,c,e,f⟩,p⟩ := valid u a b h
        exact ⟨⟨⟨g,t,c,e,trivial⟩,p⟩,f⟩
    · exact a₂.map fun u h => by
        obtain ⟨⟨g,t,c,e,f⟩,p⟩ := valid u b a h
        exact ⟨⟨⟨t,g,e,c,trivial⟩,p⟩,f⟩
  · simp only [expose,ite_true]
    exact a₁.map fun u h => valid u a b h

def before (r x : ℕ) (a b : Heap) (u : Val) :=
  sharp u (.node r .D a b) ∧ u x > u a.root

theorem ascending (i : Core d z) (j : Core d b)
    (root : t.root = r) (go : Revert v (d+1) x t k P) :
    Pull v (fun f => ascent x r false .D z b (fun e y => k e y f))
      (fun u => before r x z b u ∧ P u) := by
  subst r
  simp only [ascent,Bool.false_eq_true,ite_false]
  apply branch
  · refine (go .high (.node t.root .D z b) ⟨.node i j (.inr rfl),rfl⟩).map ?_
    rintro u ⟨⟨h,gt⟩,p⟩
    exact ⟨⟨⟨h,lt_trans h.2.2.1 gt⟩,p⟩,gt⟩
  · refine (go .low (.node x .D z b) trivial).map ?_
    rintro u ⟨⟨⟨f,g,a,c,e⟩,gt⟩,p⟩
    exact ⟨⟨⟨⟨f,g,lt_trans a gt,lt_trans c gt,e⟩,a⟩,p⟩,gt⟩

theorem leaves (t : Heap) (root : t.root = r) (go : Revert v 1 x t k P) (a b : ℕ) :
    Pull v (fun f => greater x a (ascent x r false .D (.tip a) (.tip b) (fun e y => k e y f))
      (k .low (.node a .U (.tip x) (.tip b)) f))
      (fun u => sharp u (.node r .D (.tip a) (.tip b)) ∧ P u) := by
  subst r
  apply branch
  · exact (ascending (.tip a) (.tip b) rfl go).map fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  · refine (go .low (.node a .U (.tip x) (.tip b)) trivial).map ?_
    rintro u ⟨⟨⟨_,_,g,b',_⟩,gt⟩,p⟩
    exact ⟨⟨⟨trivial,trivial,gt,lt_trans b' gt,b'⟩,p⟩,g⟩

end
end HeapBounds.HeldVisit.Physical
