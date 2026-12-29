import HeapBounds.PairingAdvance
import HeapBounds.PairingHigh

/-! The succession of state alphabets and the explicit input laws
for the first adaptive pass. -/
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

local instance s6 : Fintype layer6.S := @Fintype.ofFinite _ (@Level.state_finite _ _ _ _ layer6 a127)
local instance s7 : Fintype layer7.S := @Fintype.ofFinite _ (@Level.state_finite _ _ _ _ layer7 a255)

def o5 := OrderLaw.base
def o6 : OrderLaw layer6 := o5.up
def o7 : OrderLaw layer7 := o6.up


abbrev Six [LinearOrder layer5.S] (P : Plan layer5.S) :=
  Stage o5 P classX highClass left5 pool5 (y*(1/2)) (u*(1/2)) (v*(1/2))

theorem six [LinearOrder layer5.S] {A : Batch layer5.S} (b : ∀ k s, total A k s ≤ 2^k/32)
    (h : Law A (law63.map normal63) (1/2)) : Six (five A b) := by
  have spec := atFive b h
  exact ⟨spec.first,spec.second,remaining b h,spec.keep,spec.demand,by norm_num [u,x,y,Pricing.z],spec.flow⟩

abbrev Seven [LinearOrder layer6.S] (Q : Plan layer6.S) :=
  Stage o6 Q left6 (directed layer5 pool5) left6 pool6
    (q7/4) ((u*(126/127) - q7)/4) (w6/4)

abbrev Eight [LinearOrder layer7.S] (R : Plan layer7.S) :=
  Stage o7 R left7 (directed layer6 pool6) left7 pool7
    (q8/8) (((u*(126/127) - q7)*(254/255) - q8)/8) (w7/8)

theorem high5_eq : run5.Highest pool5 63 take5 :=
  pool5_high (scoreV_probability.symm ▸ supply.2.2.1)

theorem use6 : o6.Invariant take6 := o5.isPlain
theorem use7 : o7.Invariant take7 := o6.isPlain

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.six
