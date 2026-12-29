import HeapBounds.NavFleet

/-! Correctness of the homogeneous visit interface for heterogeneous
inputs, including a prepaid first-call policy. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Fleet
variable (F : Fleet)



def project (i : F.I) (f : F.level.S → ℝ) (x : (F.band i).a.S) := f (.inr ⟨i,.inl x⟩)

theorem sound : F.layout.Sound F.clear F.driver := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ _ k; exact Empty.elim k
  · intro _ _ _ _ k; exact Empty.elim k
  · intro t c x r z u w f hr hx ok
    change F.Token at z
    obtain ⟨i,s|a⟩ := z
    · exact (F.band i).sound.high_visit t c x r s _ _ (F.project i f) hr hx
        (fun y => ok (F.basic i y))
    · have h := a.law t c (fun s => (F.band i).l.visit (F.band i).d x r s
        (fun y => u (F.basic i y)) (fun g => w (g.1,F.basic i g.2)))
        (fun y => ((F.band i).a.high true y).price (F.project i f))
        (fun s => (F.band i).sound.high_visit t c x r s _ _ (F.project i f) hr hx
          (fun y => ok (F.basic i y)))
      exact h.change (Step.bind_price a.actions ((F.band i).a.high true) (F.project i f)).symm
  · intro t c x r z u w f hr ok
    change F.Token at z
    obtain ⟨i,s|a⟩ := z
    · exact (F.band i).sound.low_visit t c x r s _ _ (F.project i f) hr
        (fun g => ok (g.1,F.basic i g.2))
    · have h := a.law t (c.snd (single x)) (fun s => (F.band i).l.visit (F.band i).d x r s
        (fun y => u (F.basic i y)) (fun g => w (g.1,F.basic i g.2)))
        (fun y => (Layout.low (F.band i).e y).price (F.project i f))
        (fun s => (F.band i).sound.low_visit t c x r s _ _ (F.project i f) hr
          (fun g => ok (g.1,F.basic i g.2)))
      exact h.change (Step.bind_price a.actions (Layout.low (F.band i).e) (F.project i f)).symm

def stop : F.layout.Ender where
  ordered _ _ x := Empty.elim x
  other r t w :=
    match (t : F.Token) with
    | ⟨i,.inl z⟩ => Layout.endState (F.band i).f r z w
    | ⟨i,.inr f⟩ => Layout.endState (F.band i).f r f.start w

theorem closed : Layout.Closed F.stop (F.k+1) := by
  refine ⟨?_,?_⟩
  · intro _ _ _ _ k; exact Empty.elim k
  intro t c r z w a ok
  change F.Token at z
  obtain ⟨i,s|f⟩ := z
  · rw [← F.equal i] at ok
    exact (F.band i).closed.state t c r s w a ok
  · rw [← F.equal i] at ok
    exact (F.band i).closed.state t c r f.start w a ok

def packed : Band :=
  ⟨F.k,F.n,F.v+3,F.h,0,F.level,F.clear,F.layout,F.driver,F.stop,F.sound,F.closed,
    F.hk,F.hn,F.nk⟩

#print axioms packed
end Fleet
end
end HeapBounds.Upper
