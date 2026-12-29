import HeapBounds.SortingPerRow
import HeapBounds.PhysicalPartition

/-! Actual 63-key state frequencies and the two initial prices on
the original permutation space. No posterior or local-price input
remains in these statements. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}


open Series (Trace63 Array63)
open Truncation

attribute [local instance] Routed.states Routed.starts

variable [LinearOrder State]

theorem output63 : session63.Output := by
  intro f _ k i h
  by_cases hk : 6 ≤ k
  · exact at_height hk (Physical.perm (by omega)) f i h
  · have e := funext fun s => before63 (Nat.lt_of_not_le hk) s i f
    rw [e]

theorem law63 [DecidableEq layer5.S] :
    Law session63.population (Boundary.law63.map normal63) (1/2) :=
  Trace63.population_law output63

def base63 (k : ℕ) := fixed (k-1) +
  Routed.bill (Array63.histogram session63.value) Routed.plain k

def first63 (k : ℕ) := Routed.bill session63.reservedTable Routed.change k

def initial63 : Routed.StartTests base63 first63 :=
  Trace63.start output63 (Filter.Eventually.of_forall (fun _ => rfl))
    (Filter.Eventually.of_forall (fun _ => rfl))

theorem enough_initial : Nonempty (Routed.Initial base63 first63) :=
  initial63.enough

theorem number63 (s : Sample k) : (marks63 s).length = 2^k/64 := by
  simp [marks63,Upper.Task.marks,jobs63]

theorem read63_active (s : Sample k) (i : Fin (2^k)) :
    (session63.value k i s).isSome = true ↔ i.val < 2^k/64 := by
  simp [session63,read63At,number63]


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.output63
#print axioms HeapBounds.HeldVisit.Physical.law63
#print axioms HeapBounds.HeldVisit.Physical.enough_initial
