import HeapBounds.PhysicalPartner

/-! Inverting both alternatives of the early partner comparison. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


def response (t : Staged) (w b : Block) (k : Heap → Prog) :=
  if kind w = 2 then
    partnerInsert t.x t.y true (.node t.ready.root .D (.seven w) (.seven b))
      t.held.win t.held.alt k
  else partnerInsert t.x t.y (decide (kind w = 3))
    (.node t.ready.root .D (.seven t.held.win) (.seven t.held.alt)) w b k

def exchanged (t : Staged) (w b : Block) (u : Val) :=
  (L14 t.held.win t.held.alt true u ∧ u t.ready.root > u t.held.win.root) ∧
    u t.ready.root > u w.root ∧ u t.ready.root > u b.root ∧ L14 w b true u

theorem opened (v : Val) (t : Staged) (w b : Block) :
    Pull v (response t w b) (exchanged t w b) := by
  by_cases h : kind w = 2
  · unfold response
    simp only [h,ite_true]
    refine (inserting v t.x t.y true
      (a:=.node t.ready.root .D (.seven w) (.seven b))
      (.node (core7 w) (core7 b) (.inr rfl)) t.held.win t.held.alt).map ?_
    rintro u ⟨⟨⟨p,q,r,s,e⟩,z⟩,a⟩
    exact ⟨⟨a,z⟩,r,s,⟨seven_back u w p,seven_back u b q⟩,fun _ => e⟩
  · unfold response
    simp only [ite_eq_right h]
    refine (inserting v t.x t.y (decide (kind w = 3))
      (a:=.node t.ready.root .D (.seven t.held.win) (.seven t.held.alt))
      (.node (core7 _) (core7 _) (.inr rfl)) w b).map ?_
    rintro u ⟨⟨⟨p,q,r,_,e⟩,z⟩,a⟩
    exact ⟨⟨⟨⟨seven_back u _ p,seven_back u _ q⟩,fun _ => e⟩,r⟩,z,lt_trans (a.2 rfl) z,a⟩

theorem partner_back (v : Val) (t : Staged) :
    Pull v (partner t) (fun u => L31 t u ∧ u t.ready.root > u t.held.win.root) := by
  by_cases h : t.ready.code = 18
  · unfold partner
    simp only [h,ite_true]
    refine (inserting v t.x t.y true (core15 t.ready) t.held.win t.held.alt).map ?_
    rintro u ⟨⟨q,r⟩,w⟩
    exact ⟨⟨w,ready_back u _ q⟩,r⟩
  · change Pull v (fun k => if t.ready.code = 18 then _ else
      exposeReady t.ready (fun w b => response t w b k)) _
    simp only [ite_eq_right h,exposeReady]
    by_cases kn : t.ready.known
    · simp only [kn,ite_true]
      refine (opened v t t.ready.first t.ready.other).map ?_
      rintro u ⟨⟨a,b⟩,p,q,f⟩
      rw [L31,l15_iff,kn]
      exact ⟨⟨a,p,q,f⟩,b⟩
    · simp only [ite_eq_right kn]
      apply branch
      · refine (opened v t t.ready.first t.ready.other).map ?_
        rintro u ⟨⟨a,b⟩,p,q,f⟩
        exact ⟨⟨⟨a,(l15_iff _ _).mpr ⟨p,q,f.1,fun h => (kn h).elim⟩⟩,b⟩,f.2 rfl⟩
      · refine (opened v t t.ready.other t.ready.first).map ?_
        rintro u ⟨⟨a,b⟩,p,q,f⟩
        exact ⟨⟨⟨a,(l15_iff _ _).mpr ⟨q,p,⟨f.1.2,f.1.1⟩,fun h => (kn h).elim⟩⟩,b⟩,f.2 rfl⟩

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.partner_back
