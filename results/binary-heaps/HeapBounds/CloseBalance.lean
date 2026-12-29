import HeapBounds.CloseGuard

/-! Completion after the reserved and ordinary 63-key formations.
Averaging the two projections on the same 31-key input suffices for
the ordinary term. The reservation changes the mean by a fixed amount. -/
namespace HeapBounds.Truncation.Concrete.Count.Closing
open Boundary
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def twin (x : thirtyOne.S) := D x x

theorem selected_mean (x y : thirtyOne.Known) :
    (selected (x,y)).eval unsealed.finish =
      Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
        (E false x (.inl y)) (E true y (.inl x))) (D (.inl y) (.inl x)) := rfl

theorem guarded_mean :
    ((leftSide.prod rightSide).bind selected).eval unsealed.finish =
      ((30/61)*(leftSide.eval knownF+244/315+rightSide.eval knownF) +
      (31/61)*(rightSide.eval knownF+leftSide.eval knownF) +
      (rightSide.eval (fun x => D (.inl x) fixed)+leftSide.eval knownF))/2 := by
  change leftSide.eval (fun x => rightSide.eval
    (fun y => (selected (x,y)).eval unsealed.finish)) = _
  have eq (x y : thirtyOne.Known) :
      (selected (x,y)).eval unsealed.finish =
        Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
          (E false x fixed + knownF y) (E true y fixed + knownF x))
          (D (.inl y) fixed + knownF x) := by
    rw [selected_mean,e_split,e_split true,d_split]
    rfl
  simp only [eq,Prob.combine,Dist.add,Dist.mul,Dist.const,right_neutral,left_increment.1]
  norm_num [Prob.ratio,Prob.half,Prob.reciprocal]
  ring

theorem rest_mean :
    ((residual.prod residual).bind fun t => (unsealed.vacant true (.d t.1 t.2)).out).eval
      unsealed.finish = residual.eval twin := by
  change residual.eval (fun x => residual.eval fun y => D x y) = _
  have h (x : thirtyOne.S) : residual.eval (fun y => D x y) = D x fixed + residual.eval F := by
    calc
      _ = residual.eval (fun y => D x fixed + F y) := congrArg residual.eval (funext (d_split x))
      _ = _ := by rw [Dist.add,Dist.const]
  have e : twin = fun x => D x fixed + F x := funext fun x => d_split x x
  rw [e]
  simp only [h,Dist.add,Dist.const]

theorem balance : plainCost law63 [] = law31.eval twin - 16/6615 := by
  have h : plainCost law63 [] = law63.eval unsealed.finish := by
    unfold plainCost
    apply congrArg law63.eval
    funext x
    exact zero_add _
  rw [h,law63,conserve twin]
  change (Prob.ratio 4 315 (by decide)).combine
    (((leftSide.prod rightSide).bind selected).eval unsealed.finish)
    (((residual.prod residual).bind fun t =>
      (unsealed.vacant true (.d t.1 t.2)).out).eval unsealed.finish) = _
  have e : (fun x => twin (.inl x)) = fun x => D (.inl x) fixed + knownF x :=
    funext fun x => d_split _ _
  rw [guarded_mean,rest_mean,e,Dist.add,Dist.add,left_increment.2]
  norm_num [Prob.combine,Prob.ratio]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Closing
