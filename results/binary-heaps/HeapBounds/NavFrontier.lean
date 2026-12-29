import HeapBounds.NavSixtyThree

/-! Realize a continuation on the exact remaining range of fresh
roots. The rule prices are evaluated on three raw token lists. -/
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

open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open Realization Boundary
open HeldVisit.Physical (Out63 pass63 after63 Priced)
set_option linter.concreteInstances false

namespace Wake

variable [Fintype Shelf.base.live.a.S] [LinearOrder Shelf.base.live.a.S]
  [Fintype Shelf.base.next.live.a.S] [LinearOrder Shelf.base.next.live.a.S]
  [Fintype Shelf.base.next.next.live.a.S] [LinearOrder Shelf.base.next.next.live.a.S]
  (r : Rule Shelf.base) (t : Rule Shelf.base.next) (u : Rule Shelf.base.next.next)
  (d k : ℕ)

def bill (xs : List layer5.S) :=
  triple r t u d k (List.range (2^k/64 - 1)) (xs.map token5)

def amount (xs : List layer5.S) :=
  firstPrice k xs + (bill r t u d k xs + fixed (k-1)*2^k)

theorem continuation (hk : k = d+9) (zs : List Out63) (hz : zs.length = 2^k/64) :
    ∃ w, (target k (2^k-1)).Paid (after63 k zs) w (amount r t u d k (zs.map pass63.mark)) := by
  let rs := List.range (2^k/64 - 1)
  have num : (2:ℕ)^k/64 = 2^(d+3) := by
    rw [show k = (d+3)+6 by omega,pow_add]
    exact Nat.mul_div_cancel _ (by decide)
  have hr : rs.length = 2^(d+3)-1 := by rw [List.length_range,num]
  have a := triple_realized r t u d k rs (zs.map (row5 (d+3))) (by change k = 5+d+4; omega)
    hr (by rw [List.length_map,hz,num])
  unfold Solved at a
  rw [firstPrice_eq _ k (by omega)] at a
  simp only [List.map_map,Function.comp_def,row5_order,row5_token] at a
  unfold amount bill
  rw [List.map_map]
  exact a

theorem priced_continuation (hk : k = d+9) :
    ∃ w, Priced k w (amount r t u d k) := by
  let w (zs : List Out63) :=
    if h : zs.length = 2^k/64 then (continuation r t u d k hk zs h).choose else Prog.pure .nil
  refine ⟨w,?_⟩
  intro zs h
  rw [show w zs = (continuation r t u d k hk zs h).choose by unfold w; rw [dite_eq_left h]]
  exact (continuation r t u d k hk zs h).choose_spec

#print axioms priced_continuation
end Wake
end
end HeapBounds.Upper
