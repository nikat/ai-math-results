import HeapBounds.NavDecision

/-! The pure directional cases have a common transition formula
both above and at the sealed boundary. -/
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


def oriented (a : Level n v h p) (x y : a.S) (f : a.Next → ℝ) : Bool → ℝ
  | true => (a.high true x).price (fun z => f (a.dir z y)) + 1
  | false => (Prob.reciprocal (2*n+1)).combine
      ((a.high true x).price (fun z => f (a.dir z y)) + 1)
      ((a.low true x).price (fun z => f (a.returned y z)))

structure Flow {V H : ℕ} (a : Level n v h p) (M : Machine a.Next V H) : Prop where
  direct : ∀ (x y : a.S) (f : a.Next → ℝ) (b : Bool),
    (M.run b (a.dir x y)).price f = oriented a x y f b
  plain : ∀ (x y : a.S) (f : a.Next → ℝ) (b : Bool),
    (M.run b (a.unknown x y)).price f = Prob.half.combine (oriented a x y f b)
      (oriented a y x f b) + 1

def runLow (a : Level n v h p) (x y : a.S) :=
  (Step.mix Prob.half (a.orderedL true x y) (a.orderedL true y x)).tests 1

def runHigh (a : Level n v h p) (x y : a.S) :=
  ((a.high true x).map (fun z => a.dir z y)).tests 1

theorem runHigh_price (x y : a.S) (f : a.Next → ℝ) :
    (runHigh a x y).price f = oriented a x y f true := by
  rw [runHigh,Step.tests_price,Step.map_price,Nat.cast_one]; rfl

theorem runLow_price (x y : a.S) (f : a.Next → ℝ) :
    (a.orderedL true x y).price f = oriented a x y f false := by
  rw [Level.orderedL,Step.mix_price,Step.tests_price,Step.map_price,Nat.cast_one]
  rfl

theorem symmetric_low (x y : a.S) (f : a.Next → ℝ) :
    (runLow a x y).price f = Prob.half.combine (oriented a x y f false)
      (oriented a y x f false) + 1 := by
  rw [runLow,Step.tests_price,Step.mix_price,runLow_price,runLow_price,Nat.cast_one]

theorem symmetric_high (x y : a.S) (f : a.Next → ℝ) :
    (a.h true (.u x y)).price f = Prob.half.combine (oriented a x y f true)
      (oriented a y x f true) + 1 := by
  rw [← fair_h,← runHigh_price,← runHigh_price]
  rfl

theorem above_flow (a : Level n v h p) (e : IsEmpty a.Pending) :
    Flow a (a.joined e) := by
  constructor
  · intro x y f b
    cases b
    · exact runLow_price x y f
    · exact runHigh_price x y f
  · intro x y f b
    cases b
    · exact symmetric_low x y f
    · exact symmetric_high x y f

theorem below_flow (a : Level n v h p) (hp : p ≤ v+1) :
    Flow a ((a.next hp).sealBoundary.machine ⟨Empty.elim⟩) := by
  constructor
  · intro x y f b
    cases b
    · exact runLow_price x y f
    · exact runHigh_price x y f
  · intro x y f b
    cases b
    · refine Eq.trans ?_ (symmetric_low x y f)
      change (runLow a x y).fee + (runLow a x y).out.eval (fun _ => 0) +
        (runLow a x y).out.eval f = _
      rw [Dist.const,add_zero]; rfl
    · exact symmetric_high x y f

theorem Turn.stable_oriented (D : Turn l) (x y : a.S) (f : a.Next → ℝ) (b : Bool) :
    D.stable x (fun z => oriented a z y f b) := by
  have h : D.stable x (fun z => (a.high true z).price (fun t => f (a.dir t y))) :=
    D.high x _
  have u : D.stable x (fun z => (a.low true z).price (fun t => f (a.returned y t))) :=
    D.low x _
  cases b
  · exact (h.add 1).mix u _
  · exact h.add 1

end Wake
end
end HeapBounds.Upper
