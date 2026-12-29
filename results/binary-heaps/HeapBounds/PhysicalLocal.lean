import HeapBounds.PhysicalCollapse

namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}


open Inventory.Lower (compress compress_le)
variable {d : Bool} {p : Slot k}

theorem match_result (σ τ : Ranks 31) (d : Bool)
    (active : d = true → local31.picked (value σ)) (u : sharp (value τ) (result d σ)) :
    Calendar.observed d σ = Calendar.observed d τ ∧ result d σ = result d τ := by
  cases d with
  | false =>
    simp only [Calendar.observed,trail,Bool.false_eq_true,ite_false,Transfer31.order,result] at u ⊢
    exact twin_result (Twin31.run inputs σ) (Twin31.run inputs τ) u
  | true =>
    simp only [Calendar.observed,trail,ite_true,history,result] at u ⊢
    exact held_result local_labels (actualRun local_labels σ) (actualRun local_labels τ)
      (active rfl) u

theorem readback (on : p.enabled d s)
    (w : (l.full (group (labelMap (p.site s)) (p.output d s))).holds (value t)) :
    Calendar.Recorded p s t d ∧
      p.output d s = result d (compress (p.site s) t) := by
  have u := (transport (valid_at p d s) (perm_at p d s) (p.site s) t).mp w
  have hk : 4 ≤ k := le_trans (by decide : 4 ≤ 5)
    (enough (i:=⟨p.y,by have := p.last; omega⟩) p.last)
  have act : d = true → local31.picked (value (p.ranks s)) := by
    intro e
    subst d
    exact held_active hk p s on
  exact match_result (p.ranks s) (compress (p.site s) t) d act u
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.readback
