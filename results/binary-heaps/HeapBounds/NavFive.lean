import HeapBounds.NavFlag
import HeapBounds.SortingDraw

/-! The height-five decision uses the actual mark of the losing
31-key child and the score of the winning fifteen. -/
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

def eligible : fifteen.Directed → Bool
  | .d x _ => decide (score15 x ≤ 7)
  | .e _ _ _ => false

def test5 (t : thirtyOne.Pair) : Bool := right31 (.inl t.2) && eligible t.1

theorem winning5 (f : thirtyOne.Pair → ℝ) (x y : fifteen.Next) :
    turn31.extra test5 f x y = (onOrdered x y).eval (credit f) := by
  change ((expose fifteen x).out.eval (fun z => bonus thirtyOne test5 f z y)) = _
  rcases y with i | j
  · by_cases h : right31 (.inl i) = true
    · rcases x with (⟨x,y⟩|⟨r,x,y⟩) | (⟨x,y⟩|⟨x,y⟩)
      · simp only [expose,Step.lift,Step.pure,Dist.point,bonus,test5,eligible,h,Bool.true_and,
          decide_eq_true_eq,onOrdered,ite_true,onWinner,Dist.map,asKnown]
        split <;> rfl
      · simp [expose,Step.lift,Step.pure,Dist.point,bonus,test5,eligible,onOrdered,h,onWinner,Dist.map,credit]; rfl
      · simp only [expose,Step.tests,Step.pay,Step.mix,Step.pure,Dist.mix,Dist.point,
          Level.dir,bonus,test5,eligible,h,Bool.true_and,decide_eq_true_eq,onOrdered,ite_true,
          onWinner,Dist.map,asKnown,Dist.fair]
        split_ifs <;> rfl
      · simp [expose,Step.lift,Step.pure,Dist.point,bonus,onOrdered,h,onWinner,Dist.map,credit]; rfl
    · have z (u : thirtyOne.S) : bonus thirtyOne test5 f u (.inl i) = 0 := by
        cases u <;> simp [bonus,test5,h]
      erw [funext z,Dist.const]
      simp [onOrdered,h,Dist.point,credit]
  · have z (u : thirtyOne.S) : bonus thirtyOne test5 f u (.inr j) = 0 := by
      cases u <;> rfl
    erw [funext z,Dist.const]
    simp [onOrdered,right31,Dist.point,credit]

theorem reward5 (f : thirtyOne.Pair → ℝ) (x y : fifteen.Next) :
    turn31.reward test5 f x y = reservation f (thirtyOne.unknown x y) := by
  erw [Turn.reward,winning5,winning5]
  rfl

abbrev G31 := thirtyOneLabels.l.Group

def wait5 (r : ℕ) (x y : G31) : Shelf.base.Entry :=
  .waiting r (Cover.five.flag turn31 test5 x y)

theorem price5 (r : ℕ) (x y : G31) (d : ℕ) :
    Shelf.base.price d (wait5 r x y) = Band.five.shift d (r,Cover.five.pair x y) +
      reservation (fun t => iter 5 (Inventory.Routed.start (Dist.point t)).diff d [])
        (labels5.mark (Cover.five.pair x y)) := by
  have q := Cover.five.routed turn31 test5 (by decide)
    (by change (37:ℝ) ≤ finishBound 5; norm_num [finishBound]) x y d r
  erw [reward5] at q
  exact q

#print axioms price5
end Wake
end
end HeapBounds.Upper
