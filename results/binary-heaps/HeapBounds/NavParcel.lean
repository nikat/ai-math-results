import HeapBounds.NavReserve

/-! A deferred merge no longer competes for eligibility. Its inputs
are kept together and its comparisons are performed only when the
result is needed. This preserves the posterior for the active rows. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


structure Parcel (s : Shelf) (d : ℕ) where
  before : Forest
  cost : ℝ
  run : (s.Entry → Prog) → Prog
  paid : ∀ (t : Target) (c : Ctx) (w : s.Entry → Prog) (z : ℝ),
    (∀ x, t.Paid (c.plug (s.forest x)) (w x) (z+s.price d x)) →
    t.Paid (c.plug before) (run w) (z+cost)

namespace Parcel
variable {s : Shelf} {d : ℕ}

def now (s : Shelf) (d : ℕ) (g : s.Entry) : Parcel s d where
  before := s.forest g
  cost := s.price d g
  run w := w g
  paid _ _ _ _ ok := ok g

def current (s : Shelf) (d : ℕ) (g : s.live.l.Group) : Parcel s d := now s d (.current g)

def merge (x : ℕ) (p q : Parcel s (d+1)) : Parcel s.next d where
  before := Forest.insert x (.pair p.before q.before)
  cost := p.cost + q.cost
  run w := p.run fun a => q.run fun b => s.fallback x a b w
  paid := by
    intro t c w z ok
    let g := c.snd (single x)
    rw [add_comm p.cost q.cost,← add_assoc]
    refine p.paid t (g.fst q.before) _ _ ?_
    intro a
    rw [add_right_comm z q.cost]
    refine q.paid t (g.snd (s.forest a)) _ _ ?_
    intro b
    rw [add_assoc]
    exact s.default_merge t c x a b w z d (fun i => ok (.retired i))

#print axioms merge
end Parcel
end
end HeapBounds.Upper
