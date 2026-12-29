import HeapBounds.PhysicalExchange

/-! Undo the early test order without replacing its transcript by
the later order. In particular the skipped test on a low losing
branch follows from the two strict inequalities that remain. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


def historyAt (z : Staged) (a : Block) (u : Val) :=
  L7 a u ∧ Exact.Aligned z.held.win a u ∧ L7 z.held.alt u ∧
    u z.held.win.root > u z.held.alt.root ∧ L15 z.ready u ∧ u z.held.win.root > u z.ready.root

theorem reframe {u : Val} {a : Block} {x : ℕ}
    (h : sharp u ((Heap.seven a).set x)) (t : u a.root > u x) :
    L7 a u ∧ u x > u a.first.root := by
  cases e : a.known
  · rw [Heap.seven,ite_eq_right (by simp [e]),Heap.set] at h
    rw [l7_iff,e]
    exact ⟨⟨lt_trans h.2.2.1 t,lt_trans h.2.2.2.1 t,
      ⟨triple_back u _ h.1,triple_back u _ h.2.1⟩,by simp⟩,h.2.2.1⟩
  · rw [Heap.seven,ite_eq_left e,Heap.set] at h
    rw [l7_iff,e]
    exact ⟨⟨lt_trans h.2.2.1 t,lt_trans h.2.2.2.1 t,
      ⟨triple_back u _ h.1,triple_back u _ h.2.1⟩,fun _ => h.2.2.2.2⟩,h.2.2.1⟩

theorem set_core (a : Block) (i : ℕ) : Core 2 ((Heap.seven a).set i) :=
  core7 {a with root := i}

theorem resume (v : Val) (z : Staged) (a : Block) (hi : a.known → a.root = z.x) :
    Pull v (fun k => early z.x z.held.win.root z.held.alt.root (attach z k) a) (historyAt z a) := by
  by_cases win : a.known
  · have e := hi win
    simp only [early,win,ite_true]
    apply branch
    · apply branch
      · refine (guarded v z.x z.y false (set_core a z.held.win.root)
          (.seven z.held.alt) (.ready z.ready)).map ?_
        rintro u ⟨g,p,q,r,s,t,w⟩
        change u z.x > u z.held.win.root at r
        change u z.held.win.root > u z.held.alt.root at t
        obtain ⟨f,l⟩ := reframe g (e.symm ▸ r : u a.root > u z.held.win.root)
        exact ⟨⟨⟨f,⟨fun _ => l,by simp [win]⟩,seven_back u _ p,t,ready_back u _ q,w⟩,
          lt_trans t r⟩,r⟩
      · refine (finish v z.y (a:=.node z.held.win.root .D (.seven a) (.seven z.held.alt))
          (.node (core7 _) (core7 _) (.inr rfl)) (.ready z.ready)).map ?_
        rintro u ⟨⟨g,p,r,s,t⟩,q,w⟩
        have f := seven_back u _ g
        have l := lt_trans ((l7_iff a u).mp f).1 r
        change u z.held.win.root > u a.root at r
        change u a.root > u z.held.alt.root at t
        rw [e] at r t
        exact ⟨⟨⟨f,⟨fun _ => l,by simp [win]⟩,seven_back u _ p,s,ready_back u _ q,w⟩,t⟩,r⟩
    · refine (finish v z.y (a:=.node z.held.win.root .D (.seven z.held.alt) (.seven a))
        (.node (core7 _) (core7 _) (.inr rfl)) (.ready z.ready)).map ?_
      rintro u ⟨⟨p,g,s,r,t⟩,q,w⟩
      have f := seven_back u _ g
      have l := lt_trans ((l7_iff a u).mp f).1 r
      change u z.held.alt.root > u a.root at t
      rw [e] at t
      exact ⟨⟨f,⟨fun _ => l,by simp [win]⟩,seven_back u _ p,s,ready_back u _ q,w⟩,t⟩
  · simp only [early,ite_eq_right win]
    refine (finish v z.y (a:=.node z.held.win.root .U (.seven a) (.seven z.held.alt))
        (.node (core7 _) (core7 _) (.inl rfl)) (.ready z.ready)).map ?_
    rintro u ⟨⟨g,p,r,s,_⟩,q,w⟩
    exact ⟨seven_back u _ g,⟨fun f => (win f).elim,fun _ => r⟩,
      seven_back u _ p,s,ready_back u _ q,w⟩

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.resume
