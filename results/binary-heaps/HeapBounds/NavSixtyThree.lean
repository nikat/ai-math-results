import HeapBounds.NavTriple
import HeapBounds.SortingRole5
import HeapBounds.PhysicalLaunch

/-! Identify the charges of the actual 63-key output groups with
the routed ordinary and first-visit prices on their raw marks. -/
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

def token5 (x : layer5.S) : Row.Token Shelf.base :=
  let u := role5 (normal63 x)
  if u = .retired then none else some (u,x)

theorem row5_token (d : ℕ) (x : labels5.Group) :
    Row.token (row5 d x) = token5 (labels5.mark x.2) := by
  unfold row5 token5
  dsimp only
  split <;> rfl

theorem describe5 (u x : layer5.S) :
    Row.describe (s:=Shelf.base) normal63 u (token5 x) = tag5 u x := by
  unfold token5 tag5
  dsimp only
  split <;> rfl

theorem shift5 (d k : ℕ) (hk : k = d+6) (x : labels5.Group) :
    Band.five.shift d x = Routed.plain (labels5.mark x.2) k := by
  change iter 5 (Nav.price layer5 e5 (labels5.mark x.2)) d [] -
    iter 5 (Nav.total 0) d [] = _
  have q (z : layer5.S) : Nav.price layer5 e5 z = (Concrete.ordinary (Dist.point z)).total := by
    funext w
    rw [Concrete.ordinary,Machine.fromLaw_total]
    rfl
  rw [q,Nav.total,Nav.iter_const,sub_zero,Routed.plain,show k-1-5 = d by omega]

def charge5 (k : ℕ) (x : layer5.S) :=
  Routed.plain x k + WordPrice.reservation (fun t => Routed.change t k) x

def firstPrice (k : ℕ) (xs : List layer5.S) := (xs.map (charge5 k)).sum

theorem firstPrice_eq (d k : ℕ) (hk : k = d+6) (xs : List Out63) :
    ((xs.map (row5 d)).map Row.cost).sum = firstPrice k (xs.map pass63.mark) := by
  unfold firstPrice
  rw [List.map_map,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x _
  dsimp only [Function.comp_apply]
  rw [row5_price,shift5 d k hk,charge5]
  simp only [Routed.change,show k-1-5 = d by omega]
  rfl

#print axioms firstPrice_eq
end Wake
end
end HeapBounds.Upper
