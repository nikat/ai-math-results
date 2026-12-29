import HeapBounds.PairingRecord

/-! Propagate the record and evaluate any function of the list of
marks given the jobs of the pass. -/
namespace HeapBounds.Upper.Wake
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing Policy
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 3000

variable {s : Shelf} {k d : ℕ} {rs : List ℕ}

namespace Rule

variable [Fintype s.live.a.S] [LinearOrder s.live.a.S] (r : Rule s)
    {xs : Sample k → List (Row s (d+1))}

variable (hn : 0 < 2^k-1) (h : Recorded rs xs)
include hn h

theorem recorded : Recorded (rs.drop (2^d)) (fun σ => r.forward d k rs (xs σ) σ) := by
  refine ⟨by rw [List.length_drop,h.roots,pow_succ]; omega,?_,?_⟩
  · intro σ
    rw [forward,result,List.length_map,List.length_map]
    exact (r.before_pass (k:=k) h.roots (h.size σ)).2.2.1
  obtain ⟨A,x,f,H,same,eq⟩ := h.record
  let a := r.p.task d
  let c := Ctx.snd Ctx.hole (room (rs.drop (2^d)))
  let js := fun σ => r.jobs d k rs (xs σ)
  have g := H.advance_on a c js hn (fun σ τ e => congrArg (r.jobs d k rs) (same σ τ e))
    (fun σ => (r.before_pass (k:=k) h.roots (h.size σ)).2.2.2.trans (eq σ))
  simp only [Task.batch_get] at g
  refine ⟨_,_,_,g,?_,?_⟩
  · intro σ τ e
    exact congrArg (List.map (r.p.output d)) (Prod.mk.inj e).2
  · intro σ
    change Same (frame (rs.drop (2^d)) (((js σ).map (a.outcome (value σ))).map (r.p.output d)))
      (c.plug (a.posterior ((js σ).map (a.outcome (value σ)))))
    rw [frame,List.map_map]
    exact Same.refl _

theorem project [Fintype (Mark s)] (f : List (Input s d) → List (Mark s) → ℝ) :
    let a := r.p.task d
    let js := fun σ => r.jobs d k rs (xs σ)
    Inventory.avg (fun σ => f (js σ) (a.marks (js σ) (value σ))) =
      Inventory.avg (fun σ => (a.product (js σ)).eval (f (js σ))) := by
  obtain ⟨A,x,g,H,same,eq⟩ := h.record
  exact H.projected_on (r.p.task d) (.snd .hole (room (rs.drop (2^d))))
    (fun σ => r.jobs d k rs (xs σ)) hn (fun σ τ e => congrArg (r.jobs d k rs) (same σ τ e))
    (fun σ => (r.before_pass (k:=k) h.roots (h.size σ)).2.2.2.trans (eq σ)) f

end Rule
end
end HeapBounds.Upper.Wake

#print axioms HeapBounds.Upper.Wake.Rule.recorded
#print axioms HeapBounds.Upper.Wake.Rule.project
