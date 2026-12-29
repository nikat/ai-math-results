import HeapBounds.ScoreFifteen

/-!
# T wins the first comparison

The first lower return uses no delay. With probability 2/7 its
unexposed seven has the two triples in reverse order. Only the
Uuu case of a subsequent low return incurs the residual left cut.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
open Marginal (di un s3)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable (q : ℝ)

theorem s_swap : s7 q (un d u) = s7 q (sevenOf 3) := rfl

theorem v_swap : v7 q (un d u) = v7 q (sevenOf 3) := by
  rw [s3,lowPair,lowPair,add_comm]

theorem t_swap : two q (un d u) = two q (sevenOf 3) := by
  rw [s3,twoPair,twoPair,add_comm]

theorem p_swap (f : seven.S → ℝ) : post f (un d u) = post f (sevenOf 3) := by
  rw [s3,postPair,postPair,add_comm]

theorem swap_fill (later : Bool) (x : seven.S) (y : fifteen.S) :
    fill q later (.d (u15 (un d u) x) y) = fill q later (.d (u15 (sevenOf 3) x) y) := by
  simp only [ordinary,v15_u,v15_d,surviving_u,again_u,again_d,reached_formula,still_formula,
    below_formula,s_swap,v_swap,t_swap,p_swap]

def offsetA :=
  (1/7)*Score.visit q 0 2 true + (2/7)*Score.visit q 3 2 true +
    (4/7)*(1-rightMass/leftMass)*Score.visit q 2 2 true

theorem retainedA : (fifteen.K true first).out.eval (kept q) = offsetA q := by
  let w := u15 (un d u) (sevenOf 2)
  have e₁ : kept q (node 0 2 true) = Score.visit q 0 2 true := by
    change 1 * v15 q (node 0 2 true) = _
    rw [one_mul,visit]
  have e₂ : kept q w = Score.visit q 3 2 true := by
    change 1 * v15 q (u15 (un d u) (sevenOf 2)) = _
    rw [one_mul,← visit]
    change _ = v15 q (u15 (sevenOf 3) (sevenOf 2))
    simp only [v15_u,v15_d,s_swap,v_swap]
  have e₃ : kept q (node 2 2 true) = (1-rightMass/leftMass)*Score.visit q 2 2 true := by
    change (1-rightMass/leftMass)*v15 q (node 2 2 true) = _
    rw [visit]
  change (Prob.reciprocal 7).combine (kept q (node 0 2 true))
    ((Prob.reciprocal 3).combine (kept q w) (kept q (node 2 2 true))) = _
  rw [e₁,e₂,e₃,offsetA]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem guardA (later : Bool) (y : fifteen.S) :
    fill q later (.e false first y) = Score.guardedA q later (s15 q y) := by
  let v := (fifteen.J true first).out
  let w := (fifteen.K true first).out
  let top := v.eval fun z => score q later (.inl (.e false z y))
  let bot := w.eval fun z => score q later (d31 z y)
  change (Prob.reciprocal 31).combine top ((Prob.reciprocal 30).combine top bot) = _
  cases later <;>
    simp only [top,bot,score_e,score_d,v,w,Dist.const,Dist.mul,Dist.scale_right,
      retainedA,offsetA,Score.guardedA,Bool.false_eq_true,ite_false,ite_true,
      Prob.combine,Prob.reciprocal] <;>
    push_cast <;> ring

theorem onT_lower (later : Bool) (o : fifteen.S) :
    (fifteen.K false held).out.eval (fun z => fill q later (.d z o)) =
      Score.mergeScore later (afterT (Score.visit q)) (afterT (Score.revisit q))
        (afterT (Score.remain q)) (s15 q o) (v15 q o) := by
  let f := fun x => fill q later (.d x o)
  let h := (Prob.reciprocal 7).combine (f (node 0 2 true))
    ((Prob.reciprocal 3).combine (f (u15 (un d u) (sevenOf 2))) (f (node 2 2 true)))
  change Prob.half.combine h h = _
  have e : f (u15 (un d u) (sevenOf 2)) = f (node 3 2 true) :=
    swap_fill q later _ _
  unfold h
  rw [e]
  cases later <;>
    simp only [f,fill_node,Score.plainPair,Score.mergeScore,afterT,
      Bool.false_eq_true,ite_false,ite_true,Prob.combine,Prob.reciprocal,Prob.half] <;>
    push_cast <;> ring

theorem onT_rate (later : Bool) (i j : ℕ) (ex : Bool) :
    (14/29)*(onT (node i j ex)).eval (score q later) = Score.onT q later i j ex := by
  let o := node i j ex
  change (14/29)*(Prob.reciprocal 30).combine
    ((fifteen.J false held).out.eval (fun x => fill q later (.e false x o)))
    ((fifteen.K false held).out.eval (fun x => fill q later (.d x o))) = _
  rw [reaches_first,guardA,onT_lower]
  simp only [o,visit,stay,Score.onT,Prob.combine,Prob.reciprocal]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Boundary.Series

