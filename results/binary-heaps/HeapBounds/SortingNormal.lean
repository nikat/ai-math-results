import HeapBounds.SortingOrbit

/-! Canonical representatives before the upper matrix selections. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Swap
open Truncation.Concrete.Count.Serial

def reps63 : Reps r63 := reps31.grow Hist.key Hist.key_inj (by decide)

def normal63 : layer5.S → layer5.S := reps63.both.pick
theorem normal63_eq {x y : layer5.S} (h : r63.state x y) : normal63 x = normal63 y :=
  reps63.both.same h
theorem normalized63 (x : layer5.S) : r63.state x (normal63 x) := reps63.both.good x
theorem idempotent63 (x : layer5.S) : normal63 (normal63 x) = normal63 x :=
  (normal63_eq (normalized63 x)).symm

end
end HeapBounds.Inventory.Lower.Sorting
