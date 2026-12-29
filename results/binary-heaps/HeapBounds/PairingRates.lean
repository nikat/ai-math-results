import HeapBounds.PairingWordTests

/-! The six exact rates of the concrete switches, including the
rejection probability of the height-six first visit. -/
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


section
variable [LinearOrder layer5.S] {P : Plan layer5.S} (h : Six P)
include h

theorem formation6 : Routed.Observed (Linear.tests (Value.gate turn5 P))
    guard6 (y/128) (Routed.word6 .formation) :=
  Value.gate_words (k:=6) h turn5_ok (by decide) (by decide)
    (by norm_num [finishBound]) openX right5 (r:=y/128) (by ring)

theorem visit6 : Routed.Observed (Linear.tests (Value.flag turn5 o5 P take5 accepted6))
    first6 (scale6*accept6) (Routed.word6 .firstVisit) :=
  Value.accept_words (k:=6) h turn5_ok (by decide) (by decide)
    (by norm_num [finishBound]) open5 known5 vacant5 OrderLaw.at63 high5_eq
    (r:=scale6) (by norm_num [scale6,loose,top,Prob.reciprocal]; ring) filter6 (visit_prices Stake.classes).2.2 (by rw [accept6_exact]; norm_num)
end

section
variable [LinearOrder layer6.S] {P : Plan layer6.S} (h : Seven P)
include h

theorem formation7 : Routed.Observed (Linear.tests (Value.gate turn6 P))
    guard7 (q7/256) (Routed.word7 .formation) :=
  Value.gate_words (k:=7) h turn6_ok (by decide) (by decide)
    (by norm_num [finishBound]) openL6 (V:=layer5.rightPool pool5) (fun _ => rfl) (r:=q7/256) (by ring)

theorem visit7 : Routed.Observed (Linear.tests (Value.flag turn6 o6 P take6 (fun _ => true)))
    first7 (scale7) (Routed.word7 .firstVisit) :=
  Value.flag_words (k:=7) h turn6_ok (by decide) (by decide)
    (by norm_num [finishBound]) open6 known6 vacant6 use6 pool6_high
    (r:=scale7) (by norm_num [scale7,loose,top,Prob.reciprocal]; ring)
end

section
variable [LinearOrder layer7.S] {P : Plan layer7.S} (h : Eight P)
include h

theorem formation8 : Routed.Observed (Linear.tests (Value.gate turn7 P))
    guard8 (q8/512) (Routed.word8 .formation) :=
  Value.gate_words (k:=8) h turn7_ok (by decide) (by decide)
    (by norm_num [finishBound]) openL7 (V:=layer6.rightPool pool6) (fun _ => rfl) (r:=q8/512) (by ring)

theorem visit8 : Routed.Observed (Linear.tests (Value.flag turn7 o7 P take7 (fun _ => true)))
    first8 (scale8) (Routed.word8 .firstVisit) :=
  Value.flag_words (k:=8) h turn7_ok (by decide) (by decide)
    (by norm_num [finishBound]) open7 known7 vacant7 use7 pool7_high
    (r:=scale8) (by norm_num [scale8,loose,top,Prob.reciprocal]; ring)
end

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.visit6
#print axioms HeapBounds.Inventory.Pairing.formation8
#print axioms HeapBounds.Inventory.Pairing.visit8
