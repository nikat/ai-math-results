import HeapBounds.UpperJoin

/-! High calls from the upper level preserve the dominant child.
The two guard cases add one and two comparisons, respectively. -/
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

theorem high_add {α : Type} {j : ℕ} (m : Step α j) (f : α → ℝ) (k : ℝ) :
    m.price (fun z => f z + k) = m.price f + k := by
  simp only [Step.price,Dist.add,Dist.const,add_assoc]

theorem Sound.next_J (q : l.Sound e d) : (l.next e).J (l.climb e d).fill := by
  intro t c x s p u w f hs hx ok
  change l.Fork at p
  cases p with
  | dir z b =>
    change t.Paid (c.plug (.pair (l.body z) (l.full b))) (l.openD e d x s z b u w)
      ((a.high true (l.mark z)).price (fun i => f (.d i (l.mark b.2))))
    exact q.high_visit t (c.fst (l.full b)) x s z _ _
      (fun i => f (.d i (l.mark b.2))) (hs.fst _) (hx.fst _) (fun j => ok (Fork.dir j b))
  | e0 m k b =>
    let j := (c.above m).fst (l.full b)
    have hm : j.Over m := (c.over m).fst _
    have hk : j.Ahead x m := ((hx.over hs).ahead m).fst _
    change t.Paid (j.plug (l.rest k)) (l.guard₀ e d x s m k b u w)
      (((a.J true (l.known k)).tests 1).price (fun i => f (.e false i (l.mark b.2))))
    rw [guard₀]
    apply Target.Paid.change (q.upper t j x m k _ _
      (fun i => f (.e false i (l.mark b.2))+1) hm hk ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.tests,Step.pay,Nat.cast_one]
      ring
    · intro z
      exact hx.yes (t := l.forkOrder (.e0 m z b)) (ok (Fork.e0 m z b)) _
  | e1 m k b =>
    let j := ((c.above b.1).fst (l.body b.2)).above m
    have hm : j.Over m := Ctx.over _ _
    have hk : j.Ahead x m := (((hx.over hs).above b.1).fst _).ahead m
    change t.Paid (j.plug (l.rest k)) (l.guard₁ e d x s m k b u w)
      (((a.J true (l.known k)).tests 2).price (fun i => f (.e true i (l.mark b.2))))
    rw [guard₁]
    apply Target.Paid.change (q.upper t j x m k _ _
      (fun i => (f (.e true i (l.mark b.2))+1)+1) hm hk ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.tests,Step.pay]
      push_cast
      ring
    · intro z
      exact ((hx.over hs).ahead b.1).yes (t := .pair (.top m (l.rest z)) (l.body b.2))
        (hx.yes (t := l.forkOrder (.e1 m z b)) (ok (Fork.e1 m z b)) _) _

end Layout

end
end HeapBounds.Upper
