import HeapBounds.FrequencySide
import HeapBounds.FrequencyWeights

/-! Reduce a class observable on pairs to a fresh low call on one
side. A returning guard or direction is outside the selected event.
The two children of the ordinary residual pair are evaluated before
testing the sum of their scores. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

variable (b : Bool) (i : ℕ)

def returned (z : thirtyOne.S ⊕ thirtyOne.Pending) (y : thirtyOne.S) :=
  event b i (thirtyOne.returned y z)

def ordinary (x y : thirtyOne.S) := (thirtyOne.low true x).out.eval
  (fun z => returned b i z y)

theorem directed (x y : thirtyOne.S) :
    (unsealed.vacant true (.d x y)).out.eval (event b i) =
      62/63 * ordinary b i x y := by
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun _ => 0 * (0:ℝ))
    (ordinary b i x y) = _
  norm_num [Dist.const,Prob.combine,Prob.reciprocal]

theorem guard (j : Bool) (x : fifteen.Directed) (o : thirtyOne.S) :
    (unsealed.vacant true (.e j x o)).out.eval (event b i) = 0 := by
  let hi := (thirtyOne.J true x).out.eval fun _ => 0 * (0:ℝ)
  let lo := (thirtyOne.K true x).out.eval fun _ => 0 * (0:ℝ)
  cases j
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]
  · change (Prob.reciprocal 63).combine hi
      ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine hi lo)) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem picked (l r : fifteen.Directed) :
    (selected (l,r)).eval (event b i) = 1/2 * (62/63 * ordinary b i (.inl r) (.inl l)) := by
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
    ((unsealed.vacant true (.e false l (.inl r))).out.eval (event b i))
    ((unsealed.vacant true (.e true r (.inl l))).out.eval (event b i)))
    ((unsealed.vacant true (.d (.inl r) (.inl l))).out.eval (event b i)) = _
  rw [guard,guard,directed,fair_eq]
  simp [Prob.combine]
  ring

def anchor : thirtyOne.S := .inl (.d (code 12) (code 12))

def givenLeft (x : thirtyOne.S) := ordinary b i x anchor

def givenResidual (x : thirtyOne.S) := (thirtyOne.low true x).out.eval fun z =>
  residual.eval (returned b i z)

theorem anchor_score (y : fifteen.S) :
    side b i (.inl (.d (code 12) y)) = side b i anchor := by
  cases b <;> rfl

theorem anchor_return (y : fifteen.S) (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    returned b i z (.inl (.d (code 12) y)) = returned b i z anchor := by
  cases z with
  | inr => rfl
  | inl t =>
    change Dist.indicator scoreV (thirtyOne.unknown t (.inl (.d (code 12) y))) *
      ((score b i t + score b i (.inl (.d (code 12) y)))/2) =
      Dist.indicator scoreV (thirtyOne.unknown t anchor) *
      ((score b i t + score b i anchor)/2)
    exact congrArg (fun w => Dist.indicator scoreV (thirtyOne.unknown t anchor) *
      ((score b i t + w.val)/2)) (anchor_score b i y)

theorem reduce :
    law63.eval (event b i) =
      62/63 * (2/315 * rightSide.eval (fun r => givenLeft b i (.inl r)) +
       311/315 * residual.eval (givenResidual b i)) := by
  have a (x : thirtyOne.S) :
      residual.eval (fun y => ordinary b i x y) = givenResidual b i x :=
    ((level31.low true x).exchange residual (returned b i)).symm
  have h : leftSide.eval (fun l => rightSide.eval fun r =>
      ordinary b i (.inl r) (.inl l)) =
      rightSide.eval (fun r => givenLeft b i (.inl r)) := by
    apply Marginal.left_const
    intro l hl
    obtain ⟨y,rfl⟩ := Marginal.left_shape _ hl
    simp only [ordinary,givenLeft,anchor_return]
  have hs (l r : thirtyOne.Known) : (selected (l,r)).eval (event b i) =
      1/2 * (62/63 * ordinary b i (.inl r) (.inl l)) := picked b i l r
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (event b i)))
    (residual.eval (fun x => residual.eval fun y =>
      (unsealed.vacant true (.d x y)).out.eval (event b i))) = _
  simp only [hs,directed,Dist.mul,h,a,Prob.ratio,Prob.combine]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count
