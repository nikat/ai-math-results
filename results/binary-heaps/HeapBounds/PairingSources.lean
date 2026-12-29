import HeapBounds.PairingReward

/-! The exact laws of the two directed children at each switch. -/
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
open Upper Upper.Wake
namespace Exposure

theorem plainX : Plain thirtyOne classX := by
  apply restricted (a:=thirtyOne) (t:=scoreX) (D:=law63)
    (by erw [scoreX_probability]; exact supply.1.trans supply.2.1)
  intro t h
  rcases t with t | (⟨i,j⟩|⟨i,j⟩)
  · contradiction
  · rfl
  · contradiction

theorem plain5 : Plain thirtyOne pool5 := by
  apply restricted (a:=thirtyOne) (t:=scoreV) (D:=law63)
    (by erw [scoreV_probability]; exact supply.2.2.1)
  intro t h
  rcases t with t | (⟨i,j⟩|⟨i,j⟩)
  · contradiction
  · rfl
  · contradiction

theorem plain6 : Plain layer5 pool6 := both layer5 _ _
theorem plain7 : Plain layer6 pool7 := both layer6 _ _

theorem openX : Opens turn5 classX (thirtyOne.oriented classX default63) :=
  plainX.exposed _
theorem open5 : Opens turn5 pool5 (thirtyOne.oriented pool5 default63) :=
  plain5.exposed _
theorem open6 : Opens turn6 pool6 (layer5.oriented pool6 default127) :=
  plain6.exposed _
theorem open7 : Opens turn7 pool7 (layer6.oriented pool7 default255) :=
  plain7.exposed _
theorem openL6 : Opens turn6 left6 (layer5.oriented left6 default127) :=
  (both layer5 _ _).exposed _
theorem openL7 : Opens turn7 left7 (layer6.oriented left7 default255) :=
  (both layer6 _ _).exposed _

theorem right5 : Known (a:=layer5) highClass
    (highClass.map (asKnown layer5 default63)) := by
  intro f
  unfold highClass
  exact Concrete.Count.Serial.Edge.restrict law63 highPrefix (by rw [inventory_t_y.2]; exact supply.1)
    f (fun z => f (.inl (asKnown layer5 default63 z))) (by
      intro x h
      cases x with
      | inl i => rfl
      | inr j => contradiction)

theorem known5 : Known (a:=layer5) (run5.following pool5 .H) high5 := by
  intro f
  refine (plain5.high (fun x => (layer5.high true x).out) (fun _ _ => rfl) default63 f).trans ?_
  apply congrArg (run5.following pool5 .H).eval
  funext x
  cases x <;> rfl
theorem known6 : Known (a:=layer6) (run6.following pool6 .H) high6 := by
  intro f
  refine (plain6.high (fun x => (layer6.high true x).out) (fun _ _ => rfl) default127 f).trans ?_
  apply congrArg (run6.following pool6 .H).eval
  funext x
  cases x <;> rfl
theorem known7 : Known (a:=layer7) (run7.following pool7 .H) high7 := by
  intro f
  refine (plain7.high (fun x => (layer7.high true x).out) (fun _ _ => rfl) default255 f).trans ?_
  apply congrArg (run7.following pool7 .H).eval
  funext x
  cases x <;> rfl

theorem vacant5 : Vacant (a:=layer5) pool5 := fun _ => plain5 _ _ fun _ _ => rfl
theorem vacant6 : Vacant (a:=layer6) pool6 := fun _ => plain6 _ _ fun _ _ => rfl
theorem vacant7 : Vacant (a:=layer7) pool7 := fun _ => plain7 _ _ fun _ _ => rfl

end Exposure
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Exposure.known7
