import HeapBounds.PartnerInvoice

/-!
# Normalizing the exact integer counts

Each matched job contributes 32 times its tariff in the dyadic
normalization. The differences of successive bookings telescope exactly.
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

variable {k : ℕ} (s : Sample k)

theorem swept (f : ℕ → ℝ) :
    (∑ j ∈ range 35, (quota s).h j • (32 * f j)) / (2:ℝ)^k = bookedFee f k s := by
  simp only [quota,add_smul,ite_smul,zero_smul,sum_add_distrib,sum_ite_eq',mem_range,
    ite_eq_left (show 18 < 35 by decide),ite_eq_left (show 13 < 35 by decide),add_div,
    bookedFee,← norm_use13,← norm_use18]
  rw [div_eq_mul_inv,sum_mul]
  unfold sweep
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl ?_
    intro j _
    rw [nsmul_eq_mul,Nat.cast_sub (booking_mono k s (Nat.le_succ j))]
    simp only [norm,units]
    ring
  · simp only [norm,units,nsmul_eq_mul]
    ring
  · simp only [norm,units,nsmul_eq_mul]
    ring

theorem aligned_cost (f : ℕ → ℝ) :
    (∑ j ∈ range 35, (quota s).w j • (32 * f j)) / (2:ℝ)^k = means f 35 k s := by
  rw [div_eq_mul_inv,sum_mul,means]
  refine sum_congr rfl ?_
  intro j _
  simp only [quota,norm,units,nsmul_eq_mul]
  ring

theorem matched (f : Contract → ℝ) :
    (∑ x : (quota s).Fixed, 32 * f (tariff ((quota s).colors x))) / (2:ℝ)^k =
      expected (fun t => f (Paid.next t)) (fun j => f (Paid.pair j j)) k s := by
  rw [fixed_sum (quota s) (fun z => 32 * f (tariff z)),add_div,add_div,Lower.Sorting.Runs.expected]
  rw [swept s (fun j => f (tariff (none,j))),
    aligned_cost s (fun j => f (tariff (some j,j)))]
  rw [add_assoc]
  have a : ((quota s).m • (32 * f (tariff (some 13,18)))) / (2:ℝ)^k =
      f (Paid.next .mixed) * norm mixed k s := by
    simp only [quota,tariff,Paid.next,norm,units,nsmul_eq_mul]
    ring
  rw [a]
  rfl

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.matched
