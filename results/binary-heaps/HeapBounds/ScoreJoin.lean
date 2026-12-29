import HeapBounds.ScoreResidual

/-!
# Product of the two residual score distributions

An exposed guard never yields an ordinary unexposed 63. In the
opposite orientation the left member is already directed. This
makes the contribution of selected pairs to every finite score zero.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable (q : ℝ)

def join (x : thirtyOne.Directed) := (unsealed.vacant true x).out.eval (s63 q)

theorem joinD (x y : thirtyOne.S) :
    join q (.d x y) = (62/63)*(v31 q x*s31 q y) := by
  have h (z : thirtyOne.S ⊕ thirtyOne.Pending) : s63 q (thirtyOne.returned y z) =
      lift (s31 q) z*s31 q y := by
    cases z
    · rfl
    · exact (zero_mul _).symm
  change (Prob.reciprocal 63).combine ((thirtyOne.high true x).out.eval fun _ => 0)
    ((thirtyOne.low true x).out.eval fun z => s63 q (thirtyOne.returned y z)) = _
  simp only [h,Dist.const,Dist.scale_right,Prob.combine,Prob.reciprocal,v31]
  push_cast
  ring

theorem joinE (i : Bool) (x : thirtyOne.Known) (o : thirtyOne.S) :
    join q (.e i x o) = 0 := by
  let hi := (thirtyOne.J true x).out.eval fun _ => (0:ℝ)
  let lo := (thirtyOne.K true x).out.eval fun _ => (0:ℝ)
  cases i
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]
  · change (Prob.reciprocal 63).combine hi
      ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine hi lo)) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem selected_zero (x y : thirtyOne.Known) :
    (selected (x,y)).eval (s63 q) = 0 := by
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
      (join q (.e false x (.inl y))) (join q (.e true y (.inl x))))
    (join q (.d (.inl y) (.inl x))) = 0
  have h : s31 q (.inl x) = 0 := rfl
  simp only [joinD,joinE,h,Prob.combine,mul_zero,add_zero]

def joined := (62/63)*(Score.before q * Score.after q)/(311/315)

theorem joined_eq : law63.eval (s63 q) = joined q := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (s63 q)))
    (residual.eval (fun x => residual.eval fun y => join q (.d x y))) = _
  rw [joined,← before,← after]
  simp only [selected_zero,joinD,Dist.const,Dist.mul,Dist.scale_right,Prob.ratio,Prob.combine]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Boundary.Series

