import HeapBounds.SortingProjected

/-! The normalized experiment uses a padded array of length 2^k,
but a physical pass supplies just the shorter list of jobs. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete Inventory Inventory.Lower
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option Elab.async false

namespace Task


theorem table_price {α : Type} (xs : List α) (f : α → ℝ) :
    ∑ i : Fin xs.length, f (xs.get i) = (xs.map f).sum := by
  rw [← HeldVisit.Physical.sum_table]
  have e := congrArg (List.map f) (List.ofFn_get xs)
  rw [List.map_ofFn] at e
  exact congrArg List.sum e

theorem padded {α : Type} {n : ℕ} (xs : List α) (f : α → ℝ) (h : xs.length ≤ n) :
    ∑ i : Fin n, charge xs i f = (xs.map f).sum := by
  have e : ∑ i ∈ range xs.length, charge xs i f = ∑ i ∈ range n, charge xs i f := by
    apply sum_subset (range_mono h)
    intro i _ hi
    rw [charge,List.getElem?_eq_none (le_of_not_gt (mt mem_range.mpr hi))]
    rfl
  rw [Fin.sum_univ_eq_sum_range (fun i => charge xs i f),← e,
      ← Fin.sum_univ_eq_sum_range,← table_price]
  apply sum_congr rfl
  intro i _
  rw [charge,List.getElem?_eq_getElem i.isLt]
  rfl

open Inventory.Pairing
variable {γ α : Type} [LinearOrder γ]

def tagTest (tag : α → Tag γ) (r : Role) (i : γ) (x : α) : ℝ :=
  if tag x = (r,i) then 1 else 0

theorem tag_bound (tag : α → Tag γ) (r : Role) (i : γ) (x : α) :
    tagTest tag r i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold tagTest
  split <;> simp

theorem copy_price (ls : List α) (tag : α → Tag γ) (r : Role) (i : γ) :
    (Plan.copies (ls.map tag) r i : ℝ) = (ls.map (tagTest tag r i)).sum := by
  rw [Plan.copies,HeldSites.Calendar.Matching.frequency]
  push_cast
  let f : Tag γ → ℝ := fun x => if x = (r,i) then 1 else 0
  change ∑ j : Fin (ls.map tag).length, f ((ls.map tag).get j) = _
  rw [table_price,List.map_map]
  rfl


end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.padded
