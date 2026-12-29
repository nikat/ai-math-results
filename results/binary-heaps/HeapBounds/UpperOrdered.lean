import HeapBounds.UpperSecondGuard

/-! Once the larger child is known, an ordinary visit goes to this
child and returns a new pair of marks. Its cost includes any test
against the old root. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable {e : IsEmpty a.Pending} {d : l.Driver}

variable (q : l.Sound e d) (t : Target) (c : Ctx) (x r : ℕ) (b g : l.Group)
    (u : (l.next e).Settle) (w : (l.next e).Group → Prog) (f : a.Next → ℝ)
    (hr : c.Over r)
include q hr

theorem Sound.ordered_high (hx : c.Ahead x r) (ok : (l.next e).onState t c u f) :
    t.Paid (c.plug (.top b.1 (.pair (l.body b.2) (l.full g))))
      (l.ordered e d x r b g u w)
      ((a.high true (l.mark b.2)).price (fun z => f (a.dir z (l.mark g.2))) + 1) := by
  rw [ordered,← high_add]
  apply q.high_visit t ((c.above b.1).fst (l.full g)) x b.1 b.2 _ _ _
    ((c.over _).fst _) (((hx.over hr).ahead _).fst _)
  intro z
  exact hx.yes (t := .top b.1 (.pair (l.body z) (l.full g))) (ok (l.direct e (b.1,z) g)) _

theorem Sound.ordered_low (ok : (l.next e).onGroup t c w f) :
    t.Paid (c.plug (insert x (.top b.1 (.pair (l.body b.2) (l.full g)))))
      (l.ordered e d x r b g u w)
      ((a.orderedL true (l.mark b.2) (l.mark g.2)).price f) := by
  have eq : (pair (l.body b.2) (l.full g)).size + 2 = 2*n+1 := by
    rw [size_pair,full_size]; have := l.body_size b.2; omega
  rw [Level.orderedL,Step.mix_price,ordered]
  apply Target.slots eq
  · let j := ((c.above x).above b.1).fst (l.full g)
    apply Target.Paid.change (q.high_visit t j x b.1 b.2 _ _
      (fun z => f (a.dir z (l.mark g.2))+1) (((c.above x).over _).fst _)
      (((c.over x).ahead _).fst _) ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Step.tests,Step.pay]
      push_cast
      ring
    · intro z
      exact (hr.ahead x).no (t := .top b.1 (.pair (l.body z) (l.full g)))
        (ok (x,l.direct e (b.1,z) g)) _
  · change t.Paid _ _ (((a.low true (l.mark b.2)).map (a.returned (l.mark g.2))).price f)
    rw [← low_return e]
    apply Target.Paid.convert _
      ((insert_pair x (l.body b.2) (l.full g)).symm.lift (c.above b.1))
    exact q.low_visit t ((c.above b.1).fst (l.full g)) x b.1 b.2 _ _
      (fun z => f (a.unknown z (l.mark g.2))) ((c.over _).fst _)
      (fun z => ok (b.1,l.unordered e z g))

end Layout

end
end HeapBounds.Upper
