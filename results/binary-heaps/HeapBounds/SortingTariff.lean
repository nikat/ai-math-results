import HeapBounds.SortingReserve

/-! Formation charges can be entered using their predictable price,
because the finite ledger uses their mean. The observations for the
four classes use the same physical states. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

open Array63 WordPrice Matching Truncation
attribute [local instance] Routed.states Routed.starts


open ThirtyOne
variable [LinearOrder State]

def tariff := physical.quoted63 joinCharge

theorem rated : physical.Local63 joinCharge tariff := fun _ _ _ => rfl

def build63 : Inventory.Count := fun k s =>
  2 * Runs.birth (norm physical.charges) k s + Inventory.Stream.tally tariff k s

def adjustment : Score.Adjusted build63 predicted63 := by
  let B := (price_bound joinCharge).choose
  have hB := (price_bound joinCharge).choose_spec.1
  have b := (price_bound joinCharge).choose_spec.2
  exact from_birth Matching.record (measure regular stable_fee rated
    ⟨64*B,physical.quoted_bound joinCharge hB b⟩)

namespace Trace63
variable {a : Trace63} (law : a.Output)

def count (a : Trace63) (p : layer5.S → Bool) :=
  Inventory.Stream.tally (Array63.observed a.value (Dist.indicator p))

include law in
def observe (p : layer5.S → Bool)
    (h : ∀ ⦃x y⦄, Swap.r63.state x y → p x = p y) :
    physical.parents.Observation (event p) (a.count p) :=
  measure regular (stable_event h)
    (law (Dist.indicator p) (fun x y t => by simp only [Dist.indicator,h t]))
    (Array63.small _ _)

def pools (a : Trace63) (l7 l8 r7 r8 p6 p7 : Inventory.Count) : Pools :=
  ⟨a.count scoreX,a.count highPrefix,a.count scoreZ,a.count unreserved,l7,l8,r7,r8,p6,p7⟩

include law in
def events (l7 l8 r7 r8 p6 p7 : Inventory.Count) :
    physical.parents.Events (a.pools l7 l8 r7 r8 p6 p7) where
  x := observe law scoreX (fun _ _ h => by unfold scoreX; rw [free_eq h,score_sixty h])
  y := observe law highPrefix (fun _ _ h => prefix_eq h)
  z := observe law scoreZ (fun _ _ h => by unfold scoreZ; rw [free_eq h,score_sixty h])
  t := observe law unreserved (fun _ _ h => free_eq h)

include law in
def steps {l7 l8 r7 r8 p6 p7 : Inventory.Count}
    (b : Selection.Batches (a.pools l7 l8 r7 r8 p6 p7)) :
    Score.Steps (a.pools l7 l8 r7 r8 p6 p7) :=
  (events law _ _ _ _ _ _).from_record Matching.record b

end Trace63

end
end HeapBounds.HeldSites.Calendar.Series

#print axioms HeapBounds.HeldSites.Calendar.Series.adjustment
#print axioms HeapBounds.HeldSites.Calendar.Series.Trace63.steps
