import HeapBounds.PairingConcrete

/-! Initialize the history on the actual outputs of the 63-key
session. The unused names are exactly the original prefix. -/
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


omit [LinearOrder layer6.S] [LinearOrder layer7.S] in
theorem run5 : x5.Runs b5 start rows5 := by
  filter_upwards [eventually_ge_atTop 9] with k hk
  have h : 6 ≤ k := by omega
  have m : (2:ℕ)^k/64 = 2^(b5 k+1) := by
    have e : k = (b5 k+1)+6 := by unfold b5 depth; omega
    conv_lhs => lhs; rw [e,pow_add]
    exact Nat.mul_div_cancel _ (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,positive63 h⟩
  · rw [start,List.length_range,m]
  · intro σ
    rw [rows5,List.length_map,length63,m]
  · refine ⟨_,_,_,history63 h,?_,?_⟩
    · intro σ τ e
      exact congrArg (List.map (row5 _)) (Prod.mk.inj e).2
    · intro σ
      unfold frame rows5
      simp only [List.map_map,Function.comp_def,row5_order]
      exact Forest.Same.refl _
  · intro σ
    exact ready5_rows σ (.inl default63) _ _ (marks_eq σ)
  · rw [pow_succ] at m
    omega

omit [LinearOrder layer7.S] in
theorem run6 : x6.Runs b6 rest rows6 :=
  x5.supply_runs b6 start (.inl default127) rows5 second run5

theorem run7 : x7.Runs depth (Rule.dropRoots b6 rest) rows7 :=
  x6.supply_runs depth rest (.inl default255) rows6 third run6

end ConcreteRun
end
end HeapBounds.Inventory.Pairing
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.run7
