import HeapBounds.PartnerRates

/-!
# The physical 31-key construction

The stream is realized on disjoint original positions, with every
15-key row used exactly once for heights at least five. The bounded
remainders are priced by the actual pair of codes.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset
open HeapBounds.Inventory.Lower (Raw norm units aligned capHeld held)
open HeapBounds.Inventory.Lower.Sorting.Runs
open HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners
open HeapBounds.Truncation.Concrete.Boundary hiding ordinary

namespace Matching

open Filter HeapBounds.Inventory.Lower.Sorting
set_option linter.concreteInstances false
local instance : Fintype State := alphabet

def excessStep (k : ℕ) (s : Sample k) (j : ℕ) : Contract :=
  if hk : 5 ≤ k then
    if h : j < crossing k s then invoice (sheet (feasible hk s)) (.inr ⟨j,h⟩)
    else Paid.pair 0 0
  else Paid.pair 0 0

theorem extra_sum {k : ℕ} (hk : 5 ≤ k) (s : Sample k) (f : Contract → ℝ) :
    (∑ i : Fin (quota s).r, 32 * f (invoice (sheet (feasible hk s)) (.inr i))) =
      ∑ j ∈ range (crossing k s), 32 * f (excessStep k s j) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => 32 * f (excessStep k s j))]
  refine sum_congr rfl ?_
  intro i _
  rw [excessStep,dite_eq_left hk,dite_eq_left (show i.val < crossing k s from i.isLt)]

def census : physical.Census where
  extra := excessStep
  counted := by
    filter_upwards [eventually_ge_atTop 5] with k hk
    intro s f
    unfold Series.canonical Stream.tally
    rw [unpad hk f,indexed,add_div,matched,extra_sum hk]

def record [LinearOrder State] : Runs.Record physical.parents normal (norm physical.charges) :=
  physical.record census

theorem complete (k : ℕ) (s : Sample k) :
    Lower.Sorting.total physical.parents.population k s = 2^k/32 :=
  (physical.population_eq k s).trans (count k s)

theorem forecast [LinearOrder State] :
    Forecast (birth (norm physical.charges)) Lower.ThirtyOne.build := record.build

theorem histogram [ord : LinearOrder State] :
    @Law State (@LinearOrder.toDecidableEq State ord) physical.parents.population (law31.map normal) 1 := record.correct

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.record
#print axioms HeapBounds.HeldSites.Calendar.Matching.complete
#print axioms HeapBounds.HeldSites.Calendar.Matching.forecast
#print axioms HeapBounds.HeldSites.Calendar.Matching.histogram
