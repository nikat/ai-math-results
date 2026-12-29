import HeapBounds.PartnerPhysical

/-!
# Reading all canonical steps from the actual pairs

The table permutation indexes the sums by requests. Only the final
bounded set of requests has a tariff depending on both remaining rows.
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

variable {k : ℕ} {b : Amounts} {s : Sample k}

def invoice (u : Sheet b (pool s)) (x : b.Jobs) : Contract :=
  (u.place x).step (u.flag x) s

theorem fixed_invoice (u : Sheet b (pool s)) (x : b.Fixed) :
    invoice u (.inl x) = tariff (b.colors x) := by
  have a : pool s (u.rows (.inl x,false)) = (b.colors x).1 := u.fixed x false
  have c : pool s (u.rows (.inl x,true)) = some (b.colors x).2 := u.fixed x true
  have j := ((some_iff _ _ _).mp c).2
  simp only [invoice,Slot.step,Sheet.place,Sheet.flag,a,j,tariff]
  cases e : (b.colors x).1 with
  | none => rfl
  | some i =>
    rw [e] at a
    rw [((some_iff _ _ _).mp a).2]
    rfl

def bill (u : Sheet b (pool s)) (i : Top k) : Contract :=
  (u.atIndex i).1.step (u.atIndex i).2 s

theorem expanded (hk : 5 ≤ k) (f : Contract → ℝ) (x : Top k) :
    costAt (physical.atSlot k (expand x)) f s = f (bill (sheet (feasible hk s)) x) := by
  have h : (expand x).val < 2^k/32 := x.isLt
  simp only [costAt,physical,read,dite_eq_left h]
  rfl

theorem unpad (hk : 5 ≤ k) (f : Contract → ℝ) :
    (∑ i, 32 * costAt (physical.atSlot k i) f s) =
      ∑ x, 32 * f (bill (sheet (feasible hk s)) x) := by
  have u : (∑ i ∈ physical.used k s, 32 * costAt (physical.atSlot k i) f s) =
      ∑ i, 32 * costAt (physical.atSlot k i) f s := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h := (seen s i).not.mp hi
    simp [costAt,physical,read,h]
  rw [← u]
  symm
  refine sum_bij (fun i _ => expand i) ?_ ?_ ?_ ?_
  · exact fun i _ => (seen _ _).mpr i.isLt
  · exact fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (2^k)) h)
  · exact fun i hi => ⟨⟨i,(seen _ _).mp hi⟩,mem_univ _,rfl⟩
  · exact fun i _ => congrArg (fun x : ℝ => 32*x) (expanded hk f i).symm

theorem indexed (u : Sheet b (pool s)) (f : Contract → ℝ) :
    (∑ i, 32 * f (bill u i)) =
      (∑ x : b.Fixed, 32 * f (tariff (b.colors x))) +
      ∑ i : Fin b.r, 32 * f (invoice u (.inr i)) := by
  rw [← Equiv.sum_comp u.top (fun i => 32*f (bill u i)),Fintype.sum_sum_type]
  have h (x : b.Jobs) : bill u (u.top x) = invoice u x := by
    simp only [bill,Sheet.atIndex,Equiv.symm_apply_apply,invoice]
  simp only [h,fixed_invoice]

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.unpad
#print axioms HeapBounds.HeldSites.Calendar.Matching.indexed
