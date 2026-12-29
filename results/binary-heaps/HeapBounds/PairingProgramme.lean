import HeapBounds.PairingCriterion

/-! A ledger on the original finite permutation spaces. All prices
are specified functions of the three physical inventories. The first
of these is constructed here from the concrete 63-key session. -/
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

open HeldVisit.Physical HeldSites.Calendar
local instance : Fintype Lower.Sorting.State := alphabet
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S] [LinearOrder layer6.S]
  [LinearOrder layer7.S]

def initialPlan : Plan layer5.S :=
  let _ : DecidableEq layer5.S := LinearOrder.toDecidableEq
  five session63.population limit63

omit [LinearOrder layer6.S] [LinearOrder layer7.S] in
theorem initial_supply : Six initialPlan := by
  let _ : DecidableEq layer5.S := LinearOrder.toDecidableEq
  exact six limit63 HeldVisit.Physical.law63

def budget (b a g6 g7 g8 j6 j7 j8 : ℝ) : Ledger :=
  let f5 := b+a
  let f6 := f5+g6+j6
  let f7 := f6+g7+j7
  let f8 := f7+g8+j8
  ⟨f5,f6,f7,f8,b,a,g6,g7,g8,j6,j7,j8⟩

variable (P : Plan layer5.S) (Q : Plan layer6.S) (R : Plan layer7.S)

def prices (k : ℕ) : Ledger :=
  budget (base63 k + avg (Series.build63 k)/64) (first63 k)
    (avg (Value.gate turn5 P (fun j => Routed.at6 .formation j k) k))
    (avg (Value.gate turn6 Q (fun j => Routed.at7 .formation j k) k))
    (avg (Value.gate turn7 R (fun j => Routed.at8 .formation j k) k))
    (avg (Value.flag turn5 o5 P take5 accepted6 (fun j => Routed.at6 .firstVisit j k) k))
    (avg (Value.flag turn6 o6 Q take6 (fun _ => true) (fun j => Routed.at7 .firstVisit j k) k))
    (avg (Value.flag turn7 o7 R take7 (fun _ => true) (fun j => Routed.at8 .firstVisit j k) k))

def tests (i : Six P) (j : Seven Q) (t : Eight R) :
    Routed.UpperTests (prices P Q R) where
  g6 := Linear.tests (Value.gate turn5 P)
  g7 := Linear.tests (Value.gate turn6 Q)
  g8 := Linear.tests (Value.gate turn7 R)
  j6 := Linear.tests (Value.flag turn5 o5 P take5 accepted6)
  j7 := Linear.tests (Value.flag turn6 o6 Q take6 (fun _ => true))
  j8 := Linear.tests (Value.flag turn7 o7 R take7 (fun _ => true))
  mg6 := formation6 i
  mg7 := formation7 j
  mg8 := formation8 t
  mj6 := visit6 i
  mj7 := visit7 j
  mj8 := visit8 t
  fg6 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.gate_linear turn5 P) (Routed.at6 .formation) K).symm)
  fg7 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.gate_linear turn6 Q) (Routed.at7 .formation) K).symm)
  fg8 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.gate_linear turn7 R) (Routed.at8 .formation) K).symm)
  fj6 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.flag_linear turn5 o5 P take5 accepted6) (Routed.at6 .firstVisit) K).symm)
  fj7 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.flag_linear turn6 o6 Q take6 (fun _ => true)) (Routed.at7 .firstVisit) K).symm)
  fj8 := Filter.Eventually.of_forall (fun K => (Linear.bill
    (Value.flag_linear turn7 o7 R take7 (fun _ => true)) (Routed.at8 .firstVisit) K).symm)

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.initial_supply
#print axioms HeapBounds.Inventory.Pairing.tests
