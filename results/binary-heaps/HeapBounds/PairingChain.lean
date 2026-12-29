import HeapBounds.PairingSix

/-! The four upper supply and retention factors, with the common
32-key denominator, computed from the layer transition laws. -/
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

attribute [local instance] s6 s7

section
variable [LinearOrder layer5.S] [LinearOrder layer6.S]

local instance labels5 : Fintype layer5.Next := s6
local instance order5 : LinearOrder layer5.Next := inferInstanceAs (LinearOrder layer6.S)

abbrev ToSeven (P : Plan layer5.S) (Q : Plan layer6.S) :=
  Stage.Output o5 P Q take5

theorem atSeven {P : Plan layer5.S} {Q : Plan layer6.S} (h : Six P)
    (r : ToSeven P Q) : Seven Q := by
  have pos : 0 < q7/4 := div_pos supply.2.2.2.1 (by norm_num)
  have supply' : q7/4 < (u*(126/127))/4 :=
    div_lt_div_of_pos_right supply.2.2.2.2.2.1 (by norm_num)
  have t := Stage.advance h r OrderLaw.at63 (by decide) high5_eq
    (v':=w6/4) (by norm_num [loose,top,Prob.reciprocal]; ring)
    (by norm_num [q7,top,Prob.reciprocal]; ring)
    (by norm_num [w6,loose,top,Prob.reciprocal]; ring) pos supply'
    (by norm_num [w7,w6,v,t,x,y,z])
  rw [← sub_div] at t
  exact t
end

section
variable [LinearOrder layer6.S] [LinearOrder layer7.S]

local instance labels6 : Fintype layer6.Next := s7
local instance order6 : LinearOrder layer6.Next := inferInstanceAs (LinearOrder layer7.S)

abbrev ToEight (P : Plan layer6.S) (Q : Plan layer7.S) :=
  Stage.Output o6 P Q take6

theorem atEight {P : Plan layer6.S} {Q : Plan layer7.S} (h : Seven P)
    (r : ToEight P Q) : Eight Q := by
  have pos : 0 < q8/8 := div_pos supply.2.2.2.2.1 (by norm_num)
  have supply' : q8/8 < ((u*(126/127) - q7)*(254/255))/8 :=
    div_lt_div_of_pos_right supply.2.2.2.2.2.2 (by norm_num)
  have t := Stage.advance h r use6 (by decide) pool6_high
    (v':=w7/8) (by norm_num [loose,top,Prob.reciprocal]; ring)
    (by norm_num [q8,top,Prob.reciprocal]; ring)
    (by norm_num [w7,loose,top,Prob.reciprocal]; ring) pos supply'
    (by norm_num [w7,w6,v,t,x,y,z])
  rw [← sub_div] at t
  exact t
end

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.atSeven
#print axioms HeapBounds.Inventory.Pairing.atEight
