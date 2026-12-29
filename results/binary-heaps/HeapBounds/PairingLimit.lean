import HeapBounds.PairingSpent
import HeapBounds.CoefficientError

/-! Identify the cost of the complete construction with the
absolutely convergent series of the concrete numerical calculation. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
open Boundary hiding u
open Pricing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option linter.concreteInstances false
attribute [local instance] Routed.states
open Exposure Upper.Wake
open scoped Classical
attribute [local instance] s6 s7 Routed.c5 Routed.c6 Routed.c7
set_option pp.maxSteps 3500

open Upper HeldVisit.Physical HeldSites.Calendar Filter
namespace ConcreteRun

attribute [local instance] small live5 live6 live7 ord5 ord6 ord7 out5 out6 upper5 upper6
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S]

open Topology

theorem bills : Nonempty (Routed.Bills book kernels.series) := by
  have i := atSeven initial_supply second_supply
  have j := atEight i third_supply
  obtain ⟨z⟩ := (tests initialPlan x6.P x7.P initial_supply i j).enough
  obtain ⟨a⟩ := enough_initial
  have eq : (fun k => (book k).base - avg (Series.build63 k)/64) = base63 :=
    funext fun k => add_sub_cancel_right _ _
  have startLaw : Routed.Initial (fun k => (book k).base - avg (Series.build63 k)/64)
      (fun k => (book k).a5) := by rw [eq]; exact a
  exact ⟨Routed.allBills (L:=book) Series.build63 Series.adjustment startLaw z⟩

theorem valid : ∀ᶠ k in atTop, (book k).valid k :=
  Filter.Eventually.mono spent fun _ p => ⟨rfl,rfl,rfl,rfl,p⟩

theorem exact_limit : Tendsto (fun k => (book k).f8) atTop (𝓝 coefficient) := by
  obtain ⟨r,hr⟩ := raw_sequence
  obtain ⟨b,a,p,e,h⟩ := r.complete
  have t := coefficient_limit.1
  obtain ⟨d⟩ := bills
  rw [← hr,← h] at d t
  rw [tendsto_nhds_unique t e.sum_limit]
  exact (d.laws (e:=e) valid).limit

theorem realized :
    (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
      Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 coefficient)) ∧
    limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ coefficient ∧
    coefficient < 1.51898 ∧ Achievable 1.518977 := by
  refine ⟨all_sizes exact_limit spent,?_,coefficient_limit.2.2.trans_lt (by norm_num),?_⟩
  · rw [optCost_limsup,variational]
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    exact csInf_le perfectRate_bddBelow (rate_of_limit valid exact_limit hc)
  · exact (rate_of_limit valid exact_limit (coefficient_limit.2.2.trans_lt (by norm_num :
      (1.518976305944523:ℝ) < 1.518977))).achievable

end ConcreteRun
end
end HeapBounds.Inventory.Pairing
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.exact_limit
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.realized
