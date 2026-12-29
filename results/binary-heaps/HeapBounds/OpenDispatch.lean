import HeapBounds.OpenChild

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The three known orientations at size 63. The coefficient of a
continuation on the unopened child follows from the actual output of
the 31-key subroutine on each branch. -/
open High

theorem up0 : up 0 = Closing.F := by funext x; rw [up]
theorem run_as (k : ℕ) : run k = fun x => up k (.inl x) := rfl

def charge (k : ℕ) (t : thirtyOne.Directed) :=
  run5.quote (.inl t) (.L :: word k)

def gap (n : ℕ) : ℝ := if n = 0 then 0 else n+1

theorem both_price (n : ℕ) (x y : thirtyOne.S) :
    price n (both x y) = gap n + (up n x + up 0 x + up n y + up 0 y)/2 := by
  cases n with
  | zero =>
    rw [price0]
    change up 0 x + up 0 y = _
    simp [gap]
    ring
  | succ n =>
    rw [price_both]
    simp only [gap,Nat.succ_ne_zero,ite_false,up0]
    push_cast
    ring

theorem split (k : ℕ) (t : thirtyOne.Directed) :
    charge k t = (Prob.reciprocal 63).combine
      ((unsealed.knownH true t).price (price k))
      ((unsealed.K true t).price (price k)) := by
  rw [charge,Machine.price]
  change (unsealed.knownL true t).price (price k) = _
  erw [Level.knownL,Step.mix_price]
  rfl

theorem high_after (k : ℕ) (x y : thirtyOne.Known) :
    (thirtyOne.knownH true x).price (fun z => price k (both z (.inl y))) =
    gap k + (run (k+1) x + run 1 x + run k y + run 0 y)/2 := by
  rw [run_next k,run_next 0]
  change high x + (next x).eval (fun z => price k (both (.inl z) (.inl y))) = _
  simp only [both_price,div_eq_inv_mul,Dist.add,Dist.mul,Dist.const,run_as]
  ring

theorem low_after (k : ℕ) (x y : thirtyOne.Known) :
    (thirtyOne.K true x).price (fun z => price k (both z (.inl y))) =
    gap k + (K k x + K 0 x + run k y + run 0 y)/2 := by
  simp only [Step.price,both_price,div_eq_inv_mul,Dist.add,Dist.mul,Dist.const,run_as,K]
  ring

theorem plain (k : ℕ) (x y : thirtyOne.Known) :
    charge k (.d (.inl x) (.inl y)) =
      (1+k+62*gap k + 2*run (k+1) x + run 1 x +
        30*(K k x+K 0 x) + 31*run k y+32*run 0 y)/63 := by
  rw [split]
  change (Prob.reciprocal 63).combine
    (high x+(1:ℕ)+(next x).eval (fun z => price k (dir (.inl z) (.inl y))))
    ((thirtyOne.knownL true x).price fun z => price k (both z (.inl y))) = _
  erw [Level.knownL,Step.mix_price,high_after]
  change (Prob.reciprocal 63).combine _
    ((Prob.reciprocal 31).combine _ ((thirtyOne.K true x).price fun z =>
      price k (both z (.inl y)))) = _
  rw [low_after,run_next k]
  simp only [price_dir,Dist.add,Dist.const,Prob.reciprocal,Prob.combine,run_as,up0]
  push_cast
  ring

theorem guardedA (k : ℕ) (x y : thirtyOne.Known) :
    charge k (.e false x (.inl y)) =
      (1+63*k+2*run (k+1) x+61*K k x+63*run 0 y)/63 := by
  let h := high x + (next x).eval fun z => price k (High.guard false z (.inl y))
  let l := (thirtyOne.K true x).price (fun z => price k (dir z (.inl y)))
  rw [split]
  change (Prob.reciprocal 63).combine
    (high x+(1:ℕ)+(next x).eval (fun z => price k (High.guard false z (.inl y))))
    ((Step.mix (Prob.reciprocal 62)
      ((thirtyOne.j true (.e false x (.inl y))).map Sum.inl)
      (((thirtyOne.K true x).map (thirtyOne.guardOut false (.inl y))).lift (by decide))).price
        (price k)) = _
  erw [Step.mix_price]
  change (Prob.reciprocal 63).combine _ ((Prob.reciprocal 62).combine h l) = _
  rw [run_next k]
  simp only [h,l,price_dir,price_guard,Step.price,K,Dist.add,Dist.const,Prob.combine,Prob.reciprocal,
    run_as,up0,Level.bit,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem guardedB (k : ℕ) (x y : thirtyOne.Known) :
    charge k (.e true y (.inl x)) =
      (3+65*k+2*run (k+1) y+2*run 0 x+61*run k x+(61/31)*(run 1 y+30*K 0 y))/63 := by
  let h := (thirtyOne.J true y).fee + (2:ℕ) +
    (next y).eval fun z => price k (High.guard true z (.inl x))
  let m := high y+(next y).eval fun z => price k (dir (.inl x) (.inl z))
  let l := (thirtyOne.K true y).price (fun z => price k (dir (.inl x) z))
  rw [split]
  let top : Step thirtyOne.Next 10 := (thirtyOne.j true (.e true y (.inl x))).map Sum.inl
  let middle := (((thirtyOne.J true y).map (fun z => thirtyOne.dir (.inl x) (.inl z))).tests 1).lift
    (w:=10) (by decide)
  let lower := ((thirtyOne.K true y).map (thirtyOne.guardOut true (.inl x))).lift
    (w:=10) (by decide)
  change (Prob.reciprocal 63).combine
    ((thirtyOne.J true y).fee + (2:ℕ) + (1:ℕ) +
      (next y).eval (fun z => price k (High.guard true z (.inl x))))
    ((Step.mix (Prob.reciprocal 62) top
      (Step.mix (Prob.reciprocal 31) middle lower)).price (price k)) = _
  erw [Step.mix_price,Step.mix_price]
  change (Prob.reciprocal 63).combine _
    ((Prob.reciprocal 62).combine h ((Prob.reciprocal 31).combine m l)) = _
  rw [run_next k,run_next 0]
  simp only [h,m,l,price_dir,price_guard,Step.price,K,Dist.add,Dist.const,Prob.combine,Prob.reciprocal,
    high,run_as,up0,Level.bit,ite_true]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
