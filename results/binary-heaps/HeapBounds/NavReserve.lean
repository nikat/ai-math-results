import HeapBounds.NavFive

/-! Apply the first reservation rule to every output of the 63-key
formation pass. The sum is charged against its unmodified label. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}


open Realization Boundary
open Inventory.Lower.Sorting.Parents.WordPrice (credit reservation)

def scheduled (s : thirtyOne.Next) :=
  match s with
  | .inr (.u x y) => right31 x || right31 y
  | _ => false

def entry5 (g : labels5.Group) : Shelf.base.Entry :=
  match g.2 with
  | .inr (.inl x,y) =>
    if scheduled (labels5.mark g.2) then wait5 g.1 x y else .current g
  | _ => .current g

theorem entry5_order (g : labels5.Group) : Shelf.base.forest (entry5 g) = labels5.full g := by
  rcases g with ⟨r,⟨p,k⟩|z⟩
  · rfl
  change thirtyOneLabels.Out × G31 at z
  obtain ⟨x|x,y⟩ := z
  · unfold entry5
    dsimp only
    split <;> rfl
  · rfl

theorem entry5_flag (g : labels5.Group) (h : scheduled (labels5.mark g.2) = false) :
    entry5 g = .current g := by
  unfold entry5
  rw [h]
  split <;> rfl

theorem no_reservation (s : thirtyOne.Next) (h : scheduled s = false) (f : thirtyOne.Pair → ℝ) :
    reservation f s = 0 := by
  rcases s with z | (⟨x,y⟩|⟨x,y⟩)
  · rfl
  · simp only [scheduled,Bool.or_eq_false_iff] at h
    simp only [reservation,firstDraw,onOrdered,h.1,h.2,Bool.false_eq_true,ite_false,
      Dist.mix,Dist.point,Prob.combine,credit,mul_zero,add_zero]
  · rfl

theorem entry5_price (g : labels5.Group) (d : ℕ) :
    Shelf.base.price d (entry5 g) = Band.five.shift d g +
      reservation (fun t => iter 5 (Inventory.Routed.start (Dist.point t)).diff d [])
        (labels5.mark g.2) := by
  cases h : scheduled (labels5.mark g.2) with
  | false =>
    rw [entry5_flag g h,no_reservation _ h,add_zero]
    rfl
  | true =>
    rcases g with ⟨r,⟨p,k⟩|z⟩
    · contradiction
    change thirtyOneLabels.Out × G31 at z
    obtain ⟨x|x,y⟩ := z
    · unfold entry5
      rw [h]
      exact price5 r x y d
    · contradiction

#print axioms entry5_price
end Wake
end
end HeapBounds.Upper
