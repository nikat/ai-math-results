import HeapBounds.PairingReach

/-! The two population updates and the expected premium of the
three chosen passes for a single family of programs. -/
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

omit [LinearOrder layer7.S] in
def second_supply : ToSeven initialPlan x6.P :=
  x5.update b5 start rows5 (.inl default127) a63 c5 run5

def third_supply : ToEight x6.P x7.P :=
  x6.update b6 rest rows6 (.inl default255) a127 c6 run6

theorem surcharge :
    ∀ᶠ k in atTop, Upper.Wake.premium x5 x6 x7 (depth k) k =
      x5.amount (b5 k) k + (x6.amount (b6 k) k + x7.amount (depth k) k) := by
  have p := Rule.total_price x5 x6 x7 depth start rows5 a63 a127 a255 c5 c6 c7 run5 run6 run7
  filter_upwards [p] with k h
  refine Eq.trans ?_ h
  apply congrArg (· / (2:ℝ)^k)
  apply congrArg Inventory.avg
  funext σ
  rw [Upper.Wake.bill,← marks_eq σ]
  unfold rows5
  erw [List.map_map,List.map_map]
  refine congrArg (Upper.Wake.triple x5 x6 x7 (depth k) k (start k)) ?_
  exact List.map_congr_left fun x _ => (row5_token (b5 k+1) x).symm

end ConcreteRun
end
end HeapBounds.Inventory.Pairing
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.second_supply
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.third_supply
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.surcharge
