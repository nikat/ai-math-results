import HeapBounds.UpperEnder

/-! Completion of all three possible directed orders. The first
finished child remains in the context during the second completion. -/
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
variable {n v h p k : ℕ} {a : Level n v h p} {l : Layout a}

variable {d : l.Ender} {e : IsEmpty a.Pending}

theorem Closed.fork (q : Closed d k) (t : Target) (c : Ctx) (r s : ℕ) (j : l.Fork)
    (w : Tree → Prog) (α : ℝ) (ok : postKnown t c (k+1) r s w α) :
    t.Paid (c.plug (l.forkOrder j)) (endFork d r s j w)
      (a.finishNext (.inl (l.forkState j)) + α) := by
  cases j with
  | dir i b =>
    simp only [forkState,Level.finishNext, add_assoc]
    refine q.state t (c.fst (l.full b)) s i _ _ ?_
    intro x u hx
    refine q.state t ((c.snd u).above b.1) b.1 b.2 _ _ ?_
    intro y z hy
    exact ok _ _ (hx.dir hy r)
  | e0 m i b =>
    simp only [forkState,Level.finishNext, add_assoc]
    refine q.ordered t ((c.above m).fst (l.full b)) s m i _ _ ?_
    intro x u hx
    refine q.state t (((c.above m).snd u).above b.1) b.1 b.2 _ _ ?_
    intro y z hy
    exact ok _ _ (hx.guard₀ hy r)
  | e1 m i b =>
    simp only [forkState,Level.finishNext, add_assoc]
    refine q.ordered t (((c.above b.1).fst (l.body b.2)).above m) s m i _ _ ?_
    intro x u hx
    refine q.state t ((c.above b.1).snd (top m u)) b.1 b.2 _ _ ?_
    intro y z hy
    exact ok _ _ (hx.guard₁ hy r)

def raiseEnd (e : IsEmpty a.Pending) (d : l.Ender) : (l.next e).Ender where
  ordered := endFork d
  other := fun r z w => endBoth d r z.1 z.2 w

theorem Closed.raised (q : Closed d k) (e : IsEmpty a.Pending) :
    Closed (raiseEnd e d) (k+1) := by
  refine ⟨q.fork,?_⟩
  intro t c r z w α ok
  exact q.both t c r z.1 z.2 w α ok

end Layout

end
end HeapBounds.Upper
