import HeapBounds.SortingStream
import HeapBounds.SortingDraw
import HeapBounds.RoutedWords

/-! The histogram contains the actual ordered observations. Its
entrywise convergence is unnecessary. We forecast only the prices
that are invariant under the permitted changes of representation. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

open Parents.WordPrice

abbrev Array63 (α : Type) := ∀ k, Fin (2^k) → Sample k → Option α

namespace Array63
variable {α : Type} (A : Array63 α)

def observed (f : α → ℝ) : Reading63 := fun k i s => 64 * ((A k i s).map f).getD 0

theorem small [Finite α] (f : α → ℝ) : Small63 (observed A f) := by
  obtain ⟨B,hb,m⟩ := finite_bound f
  refine ⟨64*B,fun k i s => ?_⟩
  rw [observed,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  cases A k i s with
  | none => simpa using hb
  | some x => exact m x

open scoped Classical in
def histogram (i : α) : Inventory.Count := fun k s =>
  (∑ j, if A k j s = some i then (1:ℝ) else 0) / (2:ℝ)^k

theorem sum [Fintype α] (f : α → ℝ) :
    Routed.cost (histogram A) f = fun k s => (1/64) * Inventory.Stream.tally (observed A f) k s := by
  classical
  funext k s
  simp only [Routed.cost,histogram,Inventory.Stream.tally,observed,div_eq_mul_inv,
    ← mul_assoc,← sum_mul,mul_sum]
  rw [sum_comm]
  exact congrArg (· * ((2:ℝ)^k)⁻¹) (sum_congr rfl fun i _ => by
    cases A k i s <;> simp [mul_ite])

variable [LinearOrder State] {p : Series} {z : Join.Input → ℝ} {extra : Inventory.Count}

theorem from_local [Fintype α] (r : p.Regular) (u : Runs.Record p.parents normal extra)
    (f : α → ℝ) (hz : Stable z) (a : p.Local63 z (observed A f)) :
    Forecast (Routed.cost (histogram A) f) ((1/64) * Join.inputs.eval z) := by
  rw [sum]
  exact (((show p.parents.Classified from u.correct).principal hz).step
    (measure r hz a (small A f)).update).scale _

end Array63

end
end HeapBounds.HeldSites.Calendar.Series

#print axioms HeapBounds.HeldSites.Calendar.Series.Array63.from_local
