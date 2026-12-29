import HeapBounds.NavDispatch

/-! The displayed charge per scheduled slot uses the raw marks.
The price and every test vanishing at the null mark are formed
from the same triangular table. -/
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

open Inventory Inventory.Pairing

namespace Policy
variable {s : Shelf} (p : Policy s) (d : ℕ)

def rawRate (g l w : s.live.a.S → s.live.a.S → ℝ) : Duo (Row s (d+1)) → ℝ
  | (u,.inl (i,x),.inl (j,y)) =>
    Duo.rate g l w (u,(i,s.live.l.mark x.2),(j,s.live.l.mark y.2))
  | _ => 0

def gate (x y : s.live.a.S) :=
  p.D.extra (fun _ => true) (routed s p.hv p.hc d .formation) x y / 2

def hold (x y : s.live.a.S) :=
  Transition.vacancy s.live.a s.live.e x y (surcharge s p.D p.q p.test p.hv p.hc d)

def rate := rawRate (s:=s) d (p.gate d) (fun _ _ => 0) (p.hold d)

def read (f : Kind → s.live.a.Next → ℝ) : Mark s → ℝ
  | some (u,t) => f u t
  | none => 0

def tabulate (f : Kind → s.live.a.Next → ℝ) (u : Kind) (x y : s.live.a.S) :=
  Transition.vacancy s.live.a s.live.e x y (f u)

theorem law (r : ℕ) (z : Duo (Row s (d+1))) (f : Kind → s.live.a.Next → ℝ) :
    ((p.task d).law (r,z)).eval (read (s:=s) f) =
    rawRate d (fun _ _ => 0) (tabulate (s:=s) f .left) (tabulate (s:=s) f .keep) z := by
  rcases z with ⟨u,x,y⟩
  cases u <;> cases x <;> cases y <;> try rfl
  · exact Nav.two s.live _ _ (f .left)
  · exact Nav.two s.live _ _ (f .keep)

#print axioms law
end Policy
end Wake
end
end HeapBounds.Upper
