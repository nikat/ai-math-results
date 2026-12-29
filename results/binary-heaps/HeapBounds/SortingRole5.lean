import HeapBounds.NavReserve
import HeapBounds.NavRows
import HeapBounds.SortingHigher

/-! Form the first tagged list after the 63-key pass. A reserved
copy enters a parcel and therefore cannot be chosen in a later
active slot. Its activation price is paid by that parcel. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option Elab.async false

open Forest Inventory Inventory.Pairing

namespace Wake


open Realization Boundary Lower.Sorting Lower.Sorting.Parents

def role5 (i : layer5.S) : Role :=
  if unreserved i then
    if score63 i ≤ 9 then .left else .keep
  else if highPrefix i then .right else .retired

theorem safe5 (i : layer5.S) (h : role5 (normal63 i) ≠ .retired) : scheduled i = false := by
  rw [role5,← free_eq (normalized63 i),← prefix_eq (normalized63 i)] at h
  rcases i with z | (⟨x,y⟩|⟨x,y⟩)
  · rfl
  · simp only [unreserved,highPrefix,scheduled,Bool.false_eq_true,ite_false,Bool.not_eq_true'] at h ⊢
    split at h
    · assumption
    · contradiction
  · rfl

def tag5 (fallback i : layer5.S) : Tag layer5.S :=
  let u := role5 (normal63 i)
  if u = .retired then (.retired,fallback) else (u,normal63 i)

def row5 (d : ℕ) (g : labels5.Group) : Row Shelf.base d :=
  let u := role5 (normal63 (labels5.mark g.2))
  if u = .retired then .inr (Parcel.now Shelf.base d (entry5 g)) else .inl (u,g)

theorem row5_label (d : ℕ) (fallback : layer5.S) (g : labels5.Group) :
    Row.label (s:=Shelf.base) normal63 fallback (row5 d g) = tag5 fallback (labels5.mark g.2) := by
  unfold row5 tag5
  dsimp only
  split <;> rfl

theorem row5_order (d : ℕ) (g : labels5.Group) :
    Row.before (row5 d g) = labels5.full g := by
  unfold row5
  dsimp only
  split
  · exact entry5_order g
  · rfl

theorem row5_price (d : ℕ) (g : labels5.Group) :
    Row.cost (row5 d g) = Band.five.shift d g +
      WordPrice.reservation (fun t => iter 5 (Routed.start (Dist.point t)).diff d [])
        (labels5.mark g.2) := by
  unfold row5
  dsimp only
  split
  · exact entry5_price g d
  · rename_i h
    have x := entry5_price g d
    rw [entry5_flag g (safe5 _ h)] at x
    exact x


end Wake
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Wake.row5_price
