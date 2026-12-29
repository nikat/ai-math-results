import HeapBounds.HighSteady

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! One high call exposes every previously unknown comparison on
its path. All further high calls stay at the same output state. -/

open High

theorem settled : Steady.Stable thirtyOne :=
  Steady.advance (Steady.advance (Steady.advance Steady.start (by decide)) (by decide)) (by decide)

theorem step_fee (x : thirtyOne.S) (n : ℕ) :
    up (n+1) x = up 1 x + n * (up 2 x - up 1 x) := by
  have stable (y : thirtyOne.S) (hy : Steady.Fixed (fun t => (thirtyOne.high true t).out) y) :
      ∀ k, up k y = up 0 y + k * (up 1 y - up 0 y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e (j : ℕ) : up (j+1) y = (thirtyOne.high true y).fee + up j y := by
        rw [up,Step.price,hy]
      rw [e k,ih,e 0]
      push_cast
      ring
  have e := settled.whole true x (up n)
    (fun y => up 0 y + n * (up 1 y - up 0 y)) (fun y hy => stable y hy n)
  rw [up,Step.price,e,Dist.add,Dist.mul,Dist.sub]
  change _ = (thirtyOne.high true x).fee + (thirtyOne.high true x).out.eval (up 0) +
    n * (((thirtyOne.high true x).fee + (thirtyOne.high true x).out.eval (up 1)) -
      ((thirtyOne.high true x).fee + (thirtyOne.high true x).out.eval (up 0)))
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
