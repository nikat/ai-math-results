import HeapBounds.NavShelf
import HeapBounds.UpperChoice

/-! Exposing a winning direction changes the representation of a
block, paying exactly the comparison saved in its next visit. -/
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


/-- The cost of exposing the top direction, in a cover having two
equal child sizes. Ordered and pending states are left untouched. -/
def expose (a : Level n v h p) : a.Next → Step a.Next 1
  | .inr (.u x y) =>
    (Step.mix Prob.half (Step.pure (a.dir x y)) (Step.pure (a.dir y x))).tests 1
  | z => (Step.pure z).lift (by decide)

theorem expose_u (a : Level n v h p) (x y : a.S) (f : a.Next → ℝ) :
    (expose a (a.unknown x y)).price f =
      Prob.half.combine (f (a.dir x y)) (f (a.dir y x)) + 1 := by
  unfold Level.unknown
  rw [expose,Step.tests_price,Step.mix_price]
  simp only [Step.price,Step.pure,Dist.point,zero_add,Nat.cast_one]

theorem expose_d (a : Level n v h p) (x : a.Directed) (f : a.Next → ℝ) :
    (expose a (.inl x)).price f = f (.inl x) := by
  simp [expose,Step.lift,Step.pure,Step.price,Dist.point]

theorem expose_q (a : Level n v h p) (x : a.Pending) (y : a.S) (f : a.Next → ℝ) :
    (expose a (.inr (.q x y))).price f = f (.inr (.q x y)) := by
  simp [expose,Step.lift,Step.pure,Step.price,Dist.point]

structure Turn (l : Layout a) where
  action : a.S → Step a.S 1
  code : l.S → (l.S → Prog) → Prog
  law : ∀ (t : Target) (c : Ctx) (s : l.S) (w : l.S → Prog) (f : a.S → ℝ),
    l.onState t c w f →
    t.Paid (c.plug (l.body s)) (code s w) ((action (l.mark s)).price f)
  high : ∀ (x : a.S) (f : a.S → ℝ),
    (action x).price (fun z => (a.high true z).price f) = (a.high true x).price f
  low : ∀ (x : a.S) (f : a.S ⊕ a.Pending → ℝ),
    (action x).price (fun z => (a.low true z).price f) = (a.low true x).price f

theorem fair_h (x y : a.S) (f : a.Next → ℝ) :
    Prob.half.combine
      ((((a.high true x).map (fun z => a.dir z y)).tests 1).price f)
      ((((a.high true y).map (fun z => a.dir z x)).tests 1).price f) + 1 =
      (a.h true (.u x y)).price f := by
  simp only [Level.h,Step.price,Step.tests,Step.pay,Step.mix,Dist.mix,Step.map,
    Dist.map,Prob.combine]
  push_cast
  ring

theorem split_high (hp : p ≤ v+1) (z : a.Next) (f : a.Next → ℝ) :
    (expose a z).price (fun i => ((a.next hp).high true i).price f) =
      ((a.next hp).high true z).price f := by
  rcases z with x | (⟨x,y⟩|⟨x,y⟩)
  · exact expose_d a _ _
  · change (expose a (a.unknown x y)).price _ = _
    rw [expose_u]
    exact fair_h x y f
  · exact expose_q a _ _ _

theorem split_low (hp : p ≤ v+1) (z : a.Next) (f : a.Next ⊕ (a.S × a.S) → ℝ) :
    (expose a z).price (fun i => ((a.next hp).low true i).price f) =
      ((a.next hp).low true z).price f := by
  rcases z with x | (⟨x,y⟩|⟨x,y⟩)
  · exact expose_d a _ _
  · change (expose a (a.unknown x y)).price _ = _
    rw [expose_u]
    change _ = (((Step.mix Prob.half (a.orderedL true x y) (a.orderedL true y x)).map Sum.inl).tests 1).price f
    rw [Step.tests_price,Step.map_price,Step.mix_price,Nat.cast_one]
    rfl
  · exact expose_q a _ _ _

end Wake
end
end HeapBounds.Upper
