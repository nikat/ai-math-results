import HeapBounds.UpperOpen

/-! Open descent through an ordinary or first-guard orientation.
The high slot has probability 1/(2n) below the guard. -/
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

theorem low_return (e : IsEmpty a.Pending) (z g : a.S) (f : a.Next → ℝ) :
    (low e z).price (fun y => f (a.unknown y g)) =
    ((a.low true z).map (a.returned g)).price f := by
  simp only [Step.price,low,Step.map,Dist.map]
  congr 2
  funext x
  cases x with
  | inl y => rfl
  | inr y => exact (e.false y).elim

variable (q : l.Sound e d) (t : Target) (c : Ctx) (x s : ℕ) (u : (l.next e).Raise)
    (w : (l.next e).Settle) (f : a.Next → ℝ) (hs : c.Over s)
    (ok : (l.next e).onState t c w f)
include q hs ok

theorem Sound.open_dir (z : l.S) (b : l.Group) :
    t.Paid (c.plug (insert x (l.forkOrder (.dir z b)))) (l.openD e d x s z b u w)
      ((a.k true (l.forkState (.dir z b))).price f) := by
  rw [openD,forkOrder,forkState,Level.k]
  change t.Paid _ _ (((a.low true (l.mark z)).map (a.returned (l.mark b.2))).price f)
  rw [← low_return e]
  apply Target.Paid.convert _ ((insert_pair x (l.body z) (l.full b)).symm.lift c)
  exact q.low_visit t (c.fst (l.full b)) x s z _ _ (fun y => f (a.unknown y (l.mark b.2)))
    (hs.fst _) (fun g => ok (l.unordered e g b))

theorem Sound.open_e0 (m : ℕ) (k : l.K) (b : l.Group) :
    t.Paid (c.plug (insert x (l.forkOrder (.e0 m k b)))) (l.guard₀ e d x s m k b u w)
      ((a.k true (l.forkState (.e0 m k b))).price f) := by
  have eq : (pair (l.rest k) (l.full b)).size + 2 = 2*n := by
    rw [size_pair,full_size]; have := l.ksize k; omega
  rw [forkOrder,forkState,Level.k,Step.mix_price]
  apply Target.slots eq
  · let j := ((c.above x).above m).fst (l.full b)
    have hm : j.Over m := ((c.above x).over m).fst _
    have hx : j.Ahead x m := ((c.over x).ahead m).fst _
    rw [guard₀]
    apply Target.Paid.change (q.upper t j x m k _ _
      (fun z => f (.inl (.e false z (l.mark b.2))) + 1) hm hx ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Level.j,Level.bit,Step.tests,
        Step.pay,Step.lift,Bool.false_eq_true,ite_false]
      push_cast
      ring
    · intro z
      exact (hs.ahead x).no (t := l.forkOrder (.e0 m z b)) (ok (.inl (x,Fork.e0 m z b))) _
  · rw [guard₀]
    apply Target.Paid.convert _ ((insert_pair x (l.rest k) (l.full b)).symm.lift (c.above m))
    exact q.lower t ((c.above m).fst (l.full b)) x m k _ _
      (fun z => f (a.dir z (l.mark b.2))) ((c.over m).fst _)
      (fun z => ok (l.direct e (m,z) b))

end Layout

end
end HeapBounds.Upper
