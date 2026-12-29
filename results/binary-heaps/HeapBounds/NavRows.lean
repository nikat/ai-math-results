import HeapBounds.NavRoles
import HeapBounds.NavForce

/-! A row is an available tagged group or a deferred parcel. The
latter has no active role and can carry a previously booked guard. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

abbrev Row (s : Shelf) (d : ℕ) := (Role × s.live.l.Group) ⊕ Parcel s d

namespace Row
variable {s : Shelf} {d : ℕ}

def parcel : Row s d → Parcel s d
  | .inl (_,g) => Parcel.current s d g
  | .inr p => p

def cost (z : Row s d) := (parcel z).cost
def before (z : Row s d) := (parcel z).before

def label (normal : s.live.a.S → s.live.a.S) (fallback : s.live.a.S) :
    Row s d → Tag s.live.a.S
  | .inl (u,g) => (u,normal (s.live.l.mark g.2))
  | .inr _ => (.retired,fallback)

end Row

namespace Wake
variable (s : Shelf) (d : ℕ) (D : Turn s.live.l) (q : s.live.a.S → Bool)
    (test : s.live.a.Pair → Bool)

def row (y : Kind × s.next.live.l.Group) : Row s.next d :=
  let u := role s.live.a q y.1 (s.next.live.l.mark y.2.2)
  if u = .retired then
    if y.1 = .keep then .inr (Parcel.now s.next d (book s D q test y.2))
    else .inr (Parcel.current s.next d y.2)
  else .inl (u,y.2)

def rawLabel (s : Shelf) (q : s.live.a.S → Bool)
    (normal : s.live.a.Next → s.live.a.Next) (fallback : s.live.a.Next)
    (y : Kind × s.live.a.Next) : Tag s.live.a.Next :=
  let u := role s.live.a q y.1 y.2
  if u = .retired then (.retired,fallback) else (u,normal y.2)

theorem row_label (normal : s.live.a.Next → s.live.a.Next) (fallback : s.live.a.Next)
    (y : Kind × s.next.live.l.Group) :
    Row.label normal fallback (row s d D q test y) =
      rawLabel s q normal fallback (y.1,s.next.live.l.mark y.2.2) := by
  unfold row rawLabel
  dsimp only
  split_ifs <;> rfl

theorem row_order (y : Kind × s.next.live.l.Group) :
    Row.before (row s d D q test y) = s.next.live.l.full y.2 := by
  unfold row
  dsimp only
  split_ifs
  · exact book_order s D q test y.2
  · rfl
  · rfl

variable (hv : s.live.v+2+1 ≤ visitBound (s.live.k+1))
    (hc : ((s.live.h+s.live.h+s.live.p:ℕ):ℝ) ≤ finishBound (s.live.k+1))

def extraCost (u : Kind) (t : s.live.a.Next) :=
  if u = .keep then surcharge s D q test hv hc d t else 0

theorem row_price (y : Kind × s.next.live.l.Group) :
    Row.cost (row s d D q test y) = s.next.live.shift d y.2 +
      extraCost s d D q test hv hc y.1 (s.next.live.l.mark y.2.2) := by
  rcases y with ⟨u,g⟩
  unfold row extraCost
  dsimp only
  split_ifs with h j j
  · exact book_price s D q test hv hc d g
  · exact (add_zero _).symm
  · subst u
    have r := book_price s D q test hv hc d g
    rw [book_free s D q test g (need_book s q _ h)] at r
    exact r
  · exact (add_zero _).symm

#print axioms row_price
end Wake
end
end HeapBounds.Upper
