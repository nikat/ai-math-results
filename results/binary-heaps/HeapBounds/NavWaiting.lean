import HeapBounds.NavDesignated
import HeapBounds.NavPass
import HeapBounds.PairingTransition
import HeapBounds.RoutedFixed

/-! The order of the two children is retained through the test
on the touched child. Only the continuing pool can be reserved. -/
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

variable (s : Shelf) (D : Turn s.live.l) (q : s.live.a.S → Bool)
    (test : s.live.a.Pair → Bool)

def reserved (t : s.live.a.Next) : Bool :=
  match t with
  | .inr (.u x _) => ! q x
  | _ => false

def book (g : s.next.live.l.Group) : s.next.Entry :=
  match g.2 with
  | .inr (x,y) =>
    if q (s.live.l.mark x.2) = false then
      .waiting g.1 ((Cover.upper s.live).flag D test x y)
    else .current g
  | _ => .current g

theorem book_order (g : s.next.live.l.Group) :
    s.next.forest (book s D q test g) = s.next.live.l.full g := by
  rcases g with ⟨r,⟨p,k⟩|⟨x,y⟩⟩
  · rfl
  · unfold book
    dsimp only
    split <;> rfl

theorem book_free (g : s.next.live.l.Group)
    (h : reserved s q (s.next.live.l.mark g.2) = false) :
    book s D q test g = .current g := by
  rcases g with ⟨r,⟨p,k⟩|⟨x,y⟩⟩
  · rfl
  · change (!q (s.live.l.mark x.2)) = false at h
    unfold book
    dsimp only
    simp only [Bool.not_eq_false'] at h
    rw [h]
    rfl

variable (hv : s.live.v+2+1 ≤ visitBound (s.live.k+1))
    (hc : ((s.live.h+s.live.h+s.live.p:ℕ):ℝ) ≤ finishBound (s.live.k+1))
    (d : ℕ)

def routed (phase : Guard.Phase) (t : s.live.a.Pair) :=
  iter (s.live.k+1) (Routed.test s.live.a s.live.e hv hc phase t) d []

def surcharge : s.live.a.Next → ℝ :=
  Transition.split s.live.a q false (D.reward test (routed s hv hc d .firstVisit))

theorem book_price (g : s.next.live.l.Group) :
    s.next.price d (book s D q test g) = s.next.live.shift d g +
      surcharge s D q test hv hc d (s.next.live.l.mark g.2) := by
  rcases g with ⟨r,⟨p,k⟩|⟨x,y⟩⟩
  · exact (add_zero _).symm
  · unfold book
    dsimp only
    change _ = _ + (if q (s.live.l.mark x.2) = false then
      D.reward test (routed s hv hc d .firstVisit) (s.live.l.mark x.2) (s.live.l.mark y.2) else 0)
    split
    · exact (Cover.upper s.live).routed D test hv hc x y d r
    · exact (add_zero _).symm

theorem designated_cost (r : ℕ) (x y : s.live.l.Group) :
    (Parcel.designated s d D hv hc r x y).cost =
      s.live.shift (d+1) x + s.live.shift (d+1) y +
      D.extra (fun _ => true) (routed s hv hc d .formation)
        (s.live.l.mark x.2) (s.live.l.mark y.2) / 2 := rfl

#print axioms book_price
end Wake
end
end HeapBounds.Upper
