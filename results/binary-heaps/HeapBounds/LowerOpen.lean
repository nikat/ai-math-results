import HeapBounds.LowerFork

/-! A high input never issues a deferred return. -/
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
theorem Valid.next_J (q : M.Valid d) (hp : p ≤ v+1) (δ : Bool) : ∀ (t : Target) (c : Ctx) (x s : ℕ) (p : M.l.Fork) (u : (M.up hp).l.Raise)
    (w : (M.up hp).l.Settle) (f : a.Directed → ℝ), c.Over s → c.Ahead x s →
    (M.up hp).l.onOpen t c u f → t.Paid (c.plug (M.l.forkOrder p))
      (M.openNext hp d δ x s p u w) ((a.j δ (M.l.forkState p)).price f) := by
  intro t c x s p u w f hs hx ok
  change M.l.Fork at p
  cases p with
  | dir z b =>
    change t.Paid (c.plug (.pair (M.l.body z) (M.l.full b))) (M.openD hp d δ x s z b u w)
      ((a.high δ (M.l.mark z)).price (fun i => f (.d i (M.l.mark b.2))))
    exact q.high_visit δ t (c.fst (M.l.full b)) x s z _ _
      (fun i => f (.d i (M.l.mark b.2))) (hs.fst _) (hx.fst _) (fun j => ok (Fork.dir j b))
  | e0 m k b =>
    let j := (c.above m).fst (M.l.full b)
    have hm : j.Over m := (c.over m).fst _
    have hk : j.Ahead x m := ((hx.over hs).ahead m).fst _
    change t.Paid (j.plug (M.l.rest k)) (M.guard₀ hp d δ x s m k b u w)
      (((a.J δ (M.l.known k)).tests 1).price (fun i => f (.e false i (M.l.mark b.2))))
    rw [guard₀]
    apply Target.Paid.change (q.upper δ t j x m k _ _
      (fun i => f (.e false i (M.l.mark b.2))+1) hm hk ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.tests,Step.pay,Nat.cast_one]
      ring
    · intro z
      exact hx.yes (t := M.l.forkOrder (.e0 m z b)) (ok (Fork.e0 m z b)) _
  | e1 m k b =>
    let j := ((c.above b.1).fst (M.l.body b.2)).above m
    have hm : j.Over m := Ctx.over _ _
    have hk : j.Ahead x m := (((hx.over hs).above b.1).fst _).ahead m
    change t.Paid (j.plug (M.l.rest k)) (M.guard₁ hp d δ x s m k b u w)
      (((a.J δ (M.l.known k)).tests 2).price (fun i => f (.e true i (M.l.mark b.2))))
    rw [guard₁]
    apply Target.Paid.change (q.upper δ t j x m k _ _
      (fun i => (f (.e true i (M.l.mark b.2))+1)+1) hm hk ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.tests,Step.pay]
      push_cast
      ring
    · intro z
      exact ((hx.over hs).ahead b.1).yes (t := .pair (.top m (M.l.rest z)) (M.l.body b.2))
        (hx.yes (t := M.l.forkOrder (.e1 m z b)) (ok (Fork.e1 m z b)) _) _

end Device

end
end HeapBounds.Upper
