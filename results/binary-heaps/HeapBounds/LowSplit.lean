import HeapBounds.LowPull

/-!
# Separating the two 31-key arguments

The second argument contributes a fixed function in each of the
ordinary, A and B branches. This identity holds for all pairs of states.
-/
namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
open Closing (F knownF)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option Elab.async false

def dterm (z : S31) := (32*F z+31*V z)/63
def bterm (z : S31) := (2*F z+61*V z)/63

theorem split_d (x y : S31) : D x y = twin x + dterm y - dterm x := by
  let h := (thirtyOne.high true x).out
  let l := (thirtyOne.low true x).out
  let j (u : S31) := h.eval fun z => price (known z u)
  let k (u : S31) := l.eval fun z => price (thirtyOne.returned u z)
  have e : k y = k x + (F y-F x+V y-V x)/2 := by
    change l.eval (fun z => price (thirtyOne.returned y z)) = _
    conv_lhs => rw [funext (return_shift y x)]
    rw [Dist.add,Dist.const]
  change (Prob.reciprocal 63).combine (j y) (k y) =
    (Prob.reciprocal 63).combine (j x) (k x) + dterm y - dterm x
  rw [e]
  simp only [j,directed,Dist.add,Dist.const,dterm,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem split_a (x : K31) (y : S31) : E false x y = repeatE false x + F y - knownF x := by
  let j := (thirtyOne.J true x).out
  let k := (thirtyOne.K true x).out
  let h (u : S31) := j.eval fun z => price (sideE false z u)
  let l (u : S31) := k.eval fun z => price (known z u)
  let a (u : S31) := (Prob.reciprocal 63).combine (h u)
    ((Prob.reciprocal 62).combine (h u) (l u))
  change a y = a (.inl x) + F y - knownF x
  simp only [a,h,l,guarded,directed,Dist.add,Dist.const,knownF,Prob.combine]
  ring

theorem split_b (x : K31) (y : S31) :
    E true x y = repeatE true x + bterm y - bterm (.inl x) := by
  let j := (thirtyOne.J true x).out
  let k := (thirtyOne.K true x).out
  let h (u : S31) := j.eval fun z => price (sideE true z u)
  let m (u : S31) := j.eval fun z => price (known u (.inl z))
  let l (u : S31) := k.eval fun z => price (known u z)
  let a (u : S31) := (Prob.reciprocal 63).combine (h u)
    ((Prob.reciprocal 62).combine (h u) ((Prob.reciprocal 31).combine (m u) (l u)))
  change a y = a (.inl x) + bterm y - bterm (.inl x)
  simp only [a,h,m,l,guarded,directed,Dist.add,Dist.const,bterm,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem selected_price (x y : K31) : (selected (x,y)).eval price =
    ((30/61)*repeatE false x + (31/61)*repeatE true y + twin (.inl y) +
      (62/63)*(shared x-shared y))/2 := by
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
    (E false x (.inl y)) (E true y (.inl x))) (D (.inl y) (.inl x)) = _
  rw [split_a,split_b,split_d]
  simp only [Prob.combine,Prob.half,Prob.reciprocal,Prob.ratio,bterm,dterm,knownF,shared]
  push_cast
  ring

theorem selected_mean :
    leftSide.eval (fun x => rightSide.eval (fun y => (selected (x,y)).eval price)) =
    ((30/61)*leftSide.eval (repeatE false) + (31/61)*rightSide.eval (repeatE true) +
      rightSide.eval (fun y => twin (.inl y)) +
      (62/63)*(leftSide.eval shared - rightSide.eval shared))/2 := by
  simp only [selected_price,div_eq_inv_mul,Dist.add,Dist.mul,Dist.sub,Dist.const]

theorem residual_mean :
    residual.eval (fun x => residual.eval fun y => D x y) = residual.eval twin := by
  simp only [split_d,Dist.sub,Dist.add,Dist.const]
  ring

def correction :=
  (30/61)*leftSide.eval (repeatE false) + (31/61)*rightSide.eval (repeatE true) +
    (62/63)*(leftSide.eval shared - rightSide.eval shared) - leftSide.eval (fun x => twin (.inl x))

theorem balance : plainCost law63 [.L] = law31.eval twin + (2/315)*correction := by
  have e : plainCost law63 [.L] = law63.eval price := congrArg law63.eval (funext quote)
  rw [e,conserve twin]
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun x => rightSide.eval fun y => (selected (x,y)).eval price))
    (residual.eval (fun x => residual.eval fun y => D x y)) = _
  rw [selected_mean,residual_mean]
  simp only [correction,Prob.combine,Prob.ratio]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Low

#print axioms HeapBounds.Truncation.Concrete.Count.Low.balance
