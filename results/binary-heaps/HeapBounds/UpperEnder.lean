import HeapBounds.UpperDone

/-! Completion takes a common continuation whose price is independent
of the final shape of the posterior. An exposed crown can be retained. -/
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

structure Ender (l : Layout a) where
  ordered : ℕ → ℕ → l.K → (Tree → Prog) → Prog
  other : ℕ → l.O → (Tree → Prog) → Prog

def endState (d : l.Ender) (r : ℕ) : l.S → (Tree → Prog) → Prog
  | .inl (s,z) => d.ordered r s z
  | .inr z => d.other r z

def endBoth (d : l.Ender) (r : ℕ) (b g : l.Group) (w : Tree → Prog) : Prog :=
  endState d b.1 b.2 fun x => endState d g.1 g.2 fun y => w (.node r x y)

def endFork (d : l.Ender) (r s : ℕ) (z : l.Fork) (w : Tree → Prog) :=
  match z with
  | .dir i b => endBoth d r (s,i) b w
  | .e0 m i b | .e1 m i b => endBoth d r (s,.inl (m,i)) b w

def post (t : Target) (c : Ctx) (k r : ℕ) (w : Tree → Prog) (α : ℝ) :=
  ∀ x u, Done k r x u → t.Paid (c.plug u) (w x) α

def postKnown (t : Target) (c : Ctx) (k r s : ℕ) (w : Tree → Prog) (α : ℝ) :=
  ∀ x u, Done k r x (top s u) → t.Paid (c.plug u) (w x) α

structure Closed (d : l.Ender) (k : ℕ) : Prop where
  ordered : ∀ (t : Target) (c : Ctx) (r s : ℕ) (z : l.K) (w : Tree → Prog) (α : ℝ),
    postKnown t c k r s w α → t.Paid (c.plug (l.rest z)) (d.ordered r s z w)
      (a.finish (.inl (l.known z)) + α)
  other : ∀ (t : Target) (c : Ctx) (r : ℕ) (z : l.O) (w : Tree → Prog) (α : ℝ),
    post t c k r w α → t.Paid (c.plug (l.bare z)) (d.other r z w)
      (a.finish (.inr (l.other z)) + α)

namespace Closed
variable {d : l.Ender}

theorem state (q : Closed d k) (t : Target) (c : Ctx) (r : ℕ) (z : l.S)
    (w : Tree → Prog) (α : ℝ) (ok : post t c k r w α) :
    t.Paid (c.plug (l.body z)) (endState d r z w) (a.finish (l.mark z) + α) := by
  rcases z with ⟨s,z⟩|z
  · exact q.ordered t (c.above s) r s z w α (fun x u h => ok x (.top s u) h)
  · exact q.other t c r z w α ok

theorem both (q : Closed d k) (t : Target) (c : Ctx) (r : ℕ) (b g : l.Group)
    (w : Tree → Prog) (α : ℝ) (ok : post t c (k+1) r w α) :
    t.Paid (c.plug (.pair (l.full b) (l.full g))) (endBoth d r b g w)
      (a.finish (l.mark b.2) + a.finish (l.mark g.2) + α) := by
  rw [add_assoc]
  refine q.state t ((c.fst (l.full g)).above b.1) b.1 b.2 _ _ ?_
  intro x u hx
  refine q.state t ((c.snd (top b.1 u)).above g.1) g.1 g.2 _ _ ?_
  intro y z hy
  exact ok _ _ (hx.pair hy r)

end Closed
end Layout

end
end HeapBounds.Upper
