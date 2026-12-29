import HeapBounds.NavParcel
import HeapBounds.NavGatePrice

/-! Exact guarded contribution of a designated pair. No assertion
about the chance of winning a second comparison is needed on the
branch where the original left root loses. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open Layout (corrected debit noneAbove)
open Wake

namespace Parcel

variable (s : Shelf) (d : ℕ) (D : Turn s.live.l)
    (hv : s.live.v + 2 + 1 ≤ visitBound (s.live.k+1))
    (hc : ((s.live.h + s.live.h + s.live.p:ℕ):ℝ) ≤ finishBound (s.live.k+1))

def correction (x y : s.live.a.S) :=
  D.extra (fun _ => true) (fun t =>
    iter (s.live.k+1) (formation s.live.a s.live.e (s.live.k+1) hv hc t) d []) x y / 2

theorem correction_eq (x y : s.live.a.S) :
    (D.gateStep s.live.e x y).price
      (corrected s.live.rise.a s.live.rise.e (s.live.k+1) d) =
      (corrected s.live.a s.live.e s.live.k (d+1) x +
       corrected s.live.a s.live.e s.live.k (d+1) y) + correction s d D hv hc x y := by
  erw [D.gate_eq,corrected_sum s.live.a s.live.e s.live.k d s.live.hn s.live.nk s.live.hk,
    funext (margin_eq s.live.a s.live.e (s.live.k+1) d hv hc)]
  rfl

def designated (r : ℕ) (x y : s.live.l.Group) : Parcel s.next d where
  before := Forest.insert r (.pair (s.live.l.full x) (s.live.l.full y))
  cost := s.live.shift (d+1) x + s.live.shift (d+1) y +
    correction s d D hv hc (s.live.l.mark x.2) (s.live.l.mark y.2)
  run w := D.gate s.live.e s.live.d r x y (fun g => w (.current g))
  paid := by
    intro t c w z ok
    let f := corrected s.live.rise.a s.live.rise.e (s.live.k+1) d
    refine (D.gate_ok s.live.e s.live.d s.live.sound t c r x y
      (fun g => w (.current g)) (fun u => z + f u) (fun i => ok (.current i))).change ?_
    have h := correction_eq s d D hv hc (s.live.l.mark x.2) (s.live.l.mark y.2)
    change _ = z + (_ + _ + _)
    erw [← h]
    simp only [f,Step.price]
    erw [Dist.add _ (fun _ => z) f,Dist.const]
    ring!

#print axioms designated
end Parcel
end
end HeapBounds.Upper
