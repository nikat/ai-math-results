import HeapBounds.JoinGuard

/-!
# The join program at the 63-key boundary

The sampled input carries both 31-key states and the choice whether
to apply the extra comparison. Although its law is not a product of
the two original laws, the sum of any two identical child observables
has precisely twice its original expectation.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev Input := thirtyOne.Pair ⊕ (thirtyOne.S × thirtyOne.S)

def inputs : Dist Input :=
  Dist.mix (Prob.ratio 4 315 (by decide))
    ((leftSide.prod rightSide).map Sum.inl) ((residual.prod residual).map Sum.inr)

def children : Input → thirtyOne.S × thirtyOne.S
  | .inl p => (.inl p.1,.inl p.2)
  | .inr p => p

def applyJoin : Input → Step layer5.S 12
  | .inl p => matched p
  | .inr p => (unsealed.vacant true (.d p.1 p.2)).lift (by decide)

def childSum (f : thirtyOne.S → ℝ) (p : Input) :=
  f (children p).1 + f (children p).2

theorem inputs_conserve (f : thirtyOne.S → ℝ) :
    inputs.eval (childSum f) = 2*law31.eval f := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun x => rightSide.eval fun y => f (.inl x)+f (.inl y)))
    (residual.eval (fun x => residual.eval fun y => f x+f y)) = _
  rw [conserve]
  simp only [Dist.add,Dist.const,Prob.combine,Prob.ratio]
  push_cast
  ring

/-- The first comparison decides the larger root. In the ordinary
case the winner has the same marginal law as the loser. -/
def stage := (Step.sample inputs applyJoin).tests 1

theorem same_output : stage.out = law63 := rfl

theorem residual_mean :
    (residual.prod residual).eval (fun t => (applyJoin (.inr t)).fee) =
      residual.eval quote := by
  change residual.eval (fun x => residual.eval fun y =>
    (unsealed.vacant true (.d x y)).fee) = _
  simp only [direct_fee,Dist.const]

theorem stage_fee : stage.fee =
    1 + Inventory.Lower.ThirtyOne.ordinary + correction rightMass aMass bMass := by
  change (Prob.ratio 4 315 (by decide)).combine
    ((leftSide.prod rightSide).eval fun p => (matched p).fee)
    ((residual.prod residual).eval fun t => (applyJoin (.inr t)).fee) + (1:ℕ) = _
  rw [matched_mean,residual_mean,← ordinary_eval,conserve quote,left_ordinary,
    correction,← right_guard,right_exact]
  simp only [Prob.ratio,Prob.combine]
  push_cast
  ring

theorem stage_price (f : layer5.S → ℝ) :
    stage.price f = 1 + Inventory.Lower.ThirtyOne.ordinary +
      correction rightMass aMass bMass + law63.eval f := by
  rw [Step.price,stage_fee,same_output]

end
end HeapBounds.Truncation.Concrete.Boundary.Join

#print axioms HeapBounds.Truncation.Concrete.Boundary.Join.inputs_conserve
#print axioms HeapBounds.Truncation.Concrete.Boundary.Join.stage_price

