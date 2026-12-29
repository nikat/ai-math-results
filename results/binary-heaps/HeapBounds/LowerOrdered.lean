import HeapBounds.LowerGuards

/-! The ordinary branch can leave a deferred child. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
namespace Device
variable {n v h p : ℕ} {a : Level n v h p} {M : Device a} {d : M.Program}
open Layout (Fork)
variable (q : M.Valid d) (hp : p ≤ v+1) (δ : Bool) (t : Target) (c : Ctx) (x r : ℕ) (b g : M.l.Group)
    (u : (M.up hp).l.Settle) (w : (M.up hp).Out → Prog) (f : a.Next → ℝ)
    (hr : c.Over r)
include q hr

theorem Valid.ordered_high (hx : c.Ahead x r) (ok : (M.up hp).l.onState t c u f) :
    t.Paid (c.plug (.top b.1 (.pair (M.l.body b.2) (M.l.full g))))
      (M.ordered hp d δ x r b g u w)
      ((a.high δ (M.l.mark b.2)).price (fun z => f (a.dir z (M.l.mark g.2))) + 1) := by
  rw [ordered,← Layout.high_add]
  apply q.high_visit δ t ((c.above b.1).fst (M.l.full g)) x b.1 b.2 _ _ _
    ((c.over _).fst _) (((hx.over hr).ahead _).fst _)
  intro z
  exact hx.yes (t := .top b.1 (.pair (M.l.body z) (M.l.full g))) (ok (M.direct hp (b.1,z) g)) _

theorem Valid.ordered_low (ok : (M.up hp).l.onGroup t c (fun z => w (.inl z)) f) :
    t.Paid (c.plug (insert x (.top b.1 (.pair (M.l.body b.2) (M.l.full g)))))
      (M.ordered hp d δ x r b g u w)
      ((a.orderedL δ (M.l.mark b.2) (M.l.mark g.2)).price f) := by
  have eq : (pair (M.l.body b.2) (M.l.full g)).size + 2 = 2*n+1 := by
    rw [size_pair,Layout.full_size]; have := M.l.body_size b.2; omega
  rw [Level.orderedL,Step.mix_price,ordered]
  apply Target.slots eq
  · let j := ((c.above x).above b.1).fst (M.l.full g)
    apply Target.Paid.change (q.high_visit δ t j x b.1 b.2 _ _
      (fun z => f (a.dir z (M.l.mark g.2))+1) (((c.above x).over _).fst _)
      (((c.over x).ahead _).fst _) ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Step.tests,Step.pay]
      push_cast
      ring
    · intro z
      exact (hr.ahead x).no (t := .top b.1 (.pair (M.l.body z) (M.l.full g)))
        (ok (x,M.direct hp (b.1,z) g)) _
  · apply Target.Paid.convert _
      ((insert_pair x (M.l.body b.2) (M.l.full g)).symm.lift (c.above b.1))
    apply q.low_visit δ t ((c.above b.1).fst (M.l.full g)) x b.1 b.2 _ _
      (fun z => f (a.returned (M.l.mark g.2) z)) ((c.over _).fst _)
    intro z
    exact (ok (b.1,M.fresh hp z g)).change (congrArg f (mark_fresh M hp z g))

end Device

end
end HeapBounds.Upper
