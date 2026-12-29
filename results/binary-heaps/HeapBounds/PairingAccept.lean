import HeapBounds.PairingBias

/-! The extra filter at height six reads only properties that
survive normalization of each child. -/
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

open Swap

theorem isOrdered {x y} (h : Swap.r15.state x y) : seven.isU x = seven.isU y := by
  cases h with
  | l _ => rfl
  | r p => cases p <;> rfl

theorem class_left {x y} (h : r31.Dir x y) : exposureClass x = exposureClass y := by
  cases h with
  | e _ _ => rfl
  | d l _ =>
    cases l with
    | l _ => rfl
    | r p =>
      cases p with
      | q _ _ => rfl
      | u i j => simp only [exposureClass,isOrdered i,isOrdered j]
      | rev i j => simp only [exposureClass,isOrdered i,isOrdered j,Bool.and_comm]

theorem class_right {x y} (h : r31.Dir x y) : losingClass x = losingClass y := by
  cases h with
  | e _ _ => rfl
  | d i _ =>
    cases i with
    | r _ => rfl
    | l i =>
      change Swap.r15.Dir _ _ at i
      cases i with
      | e _ _ => rfl
      | d j _ =>
        cases j with
        | r _ => rfl
        | l j =>
          change r7.Dir _ _ at j
          cases j with
          | e _ _ => rfl
          | d k _ =>
            cases k with
            | r _ => rfl
            | l k =>
              change r3.Dir _ _ at k
              cases k with
              | e _ _ => rfl
              | d t _ => simp only [losingClass,Pattern.exactState.mp t]

theorem filter6 : FilterTest o5 accepted6 := by
  intro i j x y hi hj
  simp only [accepted6,class_left hi,class_right hj]

theorem unrestricted {n v c p : ℕ} {a : Level n v c p} (o : OrderLaw a) :
    FilterTest o (fun _ => true) := fun _ _ _ _ _ _ => rfl

end Exposure
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Exposure.filter6
