import HeapBounds.SortingFrontier
import HeapBounds.PhysicalSupport

/-! Conditioning on a full row of labeled inputs and then summing
over all such rows gives the slot law on the original permutation
space, with precisely the error history used for concentration. -/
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


theorem sum_rows (hk : 5 ≤ k) (U V : Sample k → ℝ)
    (h : ∀ s : Sample k, (∑ t ∈ ranks (2^k-1) (frontier s), U t) =
      ∑ t ∈ ranks (2^k-1) (frontier s), V t) : (∑ t, U t) = ∑ t, V t := by
  let q := (univ : Finset (Sample k)).image row
  have decompose (W : Sample k → ℝ) :
      (∑ z ∈ q, ∑ σ ∈ univ.filter (fun t : Sample k => row t = z), W σ) = ∑ σ, W σ := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hi : row i ∈ q := mem_image_of_mem row (mem_univ i)
    simp [hi]
  rw [← decompose U,← decompose V]
  apply sum_congr rfl
  intro z hz
  obtain ⟨s,_,rfl⟩ := mem_image.mp hz
  rw [support hk s]
  exact h s


def errors63 (f : layer5.S → ℝ) (i : Fin (2^k)) (js : List Job63)
    (xs : List layer5.S) : Fin (2^k) → ℝ :=
  fun j => if j < i then 64 * Upper.Task.charge xs j f - 64 * pass63.quote js j f else 0

def event63 (f : layer5.S → ℝ) (i : Fin (2^k)) (js : List Job63)
    (h : Fin (2^k) → ℝ) (xs : List layer5.S) :=
  decide (errors63 f i js xs = h)

theorem earlier63 (f : layer5.S → ℝ) (i : Fin (2^k)) (js : List Job63) (h : Fin (2^k) → ℝ) :
    Upper.Task.Earlier i.val (event63 f i js h) := by
  intro x y eq
  have e : errors63 f i js x = errors63 f i js y := by
    funext j
    unfold errors63
    by_cases hj : j < i
    · simp only [Upper.Task.charge,eq j hj]
    · simp [hj]
  simp only [event63,e]

variable [LinearOrder State] (f : layer5.S → ℝ)

theorem past63_eq (i : Fin (2^k)) (s : Sample k) :
    physical.past63 (Series.visitPrice f) (session63.value.observed f) k i s =
      errors63 f i (jobs63 s) (marks63 s) := by
  funext j
  unfold Series.past63 Series.quoted63
  rw [quote63]
  rfl


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.past63_eq
