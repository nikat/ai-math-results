import HeapBounds.PhysicalGuard

/-! The partner branch may exchange two open pairs of sevens.
Both branches retain every inequality from before the exchange. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


variable {v : Val} {x y : ℕ} {a : Heap}

theorem triple_back (u : Val) (t : Triple) (h : sharp u (.triple t)) : L3 t u := by
  cases e : t.known <;> simp [Heap.triple,e,sharp,directedEdge,Heap.root,L3,L2,Higher] at h ⊢ <;>
    tauto

theorem seven_back (u : Val) (t : Block) (h : sharp u (.seven t)) : L7 t u := by
  rw [l7_iff]
  cases e : t.known
  · rw [Heap.seven,ite_eq_right (by simp [e])] at h
    exact ⟨h.2.2.1,h.2.2.2.1,⟨triple_back u _ h.1,triple_back u _ h.2.1⟩,by simp⟩
  · rw [Heap.seven,ite_eq_left e] at h
    exact ⟨h.2.2.1,h.2.2.2.1,⟨triple_back u _ h.1,triple_back u _ h.2.1⟩,fun _ => h.2.2.2.2⟩

theorem ready_back (u : Val) (t : Ready) (h : sharp u (.ready t)) : L15 t u := by
  rw [l15_iff]
  cases e : t.known
  · rw [Heap.ready,ite_eq_right (by simp [e])] at h
    exact ⟨h.2.2.1,h.2.2.2.1,⟨seven_back u _ h.1,seven_back u _ h.2.1⟩,by simp⟩
  · rw [Heap.ready,ite_eq_left e] at h
    exact ⟨h.2.2.1,h.2.2.2.1,⟨seven_back u _ h.1,seven_back u _ h.2.1⟩,fun _ => h.2.2.2.2⟩

theorem inserting (v : Val) (x y : ℕ) (delay : Bool) (j : Core 3 a) (w b : Block) :
    Pull v (partnerInsert x y delay a w b)
      (fun u => (sharp u a ∧ u a.root > u w.root) ∧ L14 w b true u) := by
  let t := Heap.seven w
  let g := Heap.seven b
  let h : K := fun i z f => match i with
    | .high => greater x a.root (guardFill y true (.node x .D z g) a f)
        (directed y a (.node x .D z g) f)
    | .low => directed y a (.node w.root .U z g) f
    | .issue => directed y a (.node w.root .Q z g) f
  have go : Revert v 2 x t h (fun u => sharp u a ∧ sharp u g ∧
      u a.root > u t.root ∧ u t.root > u g.root) := by
    intro e z he
    cases e with
    | high =>
      obtain ⟨cz,eq⟩ : Core 2 z ∧ z.root = t.root := he
      apply branch
      · refine (guarded v x y true cz g a).map ?_
        rintro u ⟨p,q,r,c,d,e,m⟩
        change u a.root > u z.root at m
        rw [eq] at c e m
        exact ⟨⟨⟨p,c⟩,r,q,m,e⟩,d⟩
      · refine (finish v y j (.node x .D z g)).map ?_
        rintro u ⟨p,⟨q,r,c,_,e⟩,m⟩
        change u z.root > u g.root at e
        rw [eq] at c e
        exact ⟨⟨⟨q,c⟩,p,r,lt_trans c m,e⟩,m⟩
    | low =>
      refine (finish v y j (.node w.root .U z g)).map ?_
      rintro u ⟨p,⟨q,r,c,d,_⟩,m⟩
      exact ⟨⟨q,c⟩,p,r,m,d⟩
    | issue =>
      change 2 = 1 at he
      contradiction
  refine (visit delay (core7 w) go).map ?_
  rintro u ⟨z,p,q,r,l⟩
  exact ⟨⟨p,r⟩,⟨seven_back u w z,seven_back u b q⟩,fun _ => l⟩

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.inserting
