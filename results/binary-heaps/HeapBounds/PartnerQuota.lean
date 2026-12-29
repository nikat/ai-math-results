import HeapBounds.PartnerAmounts

/-!
# The requests fit within each ordinary colour

A stock increment is the supply after prior bookings and mixed pairs.
An aligned run consumes at most that increment.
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
open HeapBounds.Truncation.Concrete.Boundary

namespace Matching

variable {k : ℕ} (s : Sample k)

def quota : Amounts :=
  ⟨fun j => (booking (j+1) k s - booking j k s) +
      (if j = 18 then use18 k s else 0) + (if j = 13 then use13 k s else 0),
    mixed k s,fun j => within j k s,crossing k s⟩

theorem prior_step (j : ℕ) : prior (j+1) k s =
    prior j k s + (if j = 13 ∨ j = 18 then 0 else byCode j k s) := by
  split <;> simp only [prior,byCode,tally,add_zero,← sum_add_distrib] <;>
    refine sum_congr rfl ?_ <;> intro i _ <;> cases allRows k i s <;>
    simp only [before,decide_eq_true_eq,beq_iff_eq] <;> split_ifs <;> omega

theorem used_all (hk : 5 ≤ k) : (∑ j ∈ range 35, (quota s).h j) = held k s := by
  simp only [quota,sum_add_distrib,sum_ite_eq',mem_range,consumed_prefix]
  exact all_held_matched hk s

theorem card (hk : 5 ≤ k) : Fintype.card (quota s).Jobs = 2^k/32 := by
  simp only [Amounts.Jobs,Amounts.Fixed,Fintype.card_sum,size,Fintype.card_fin,used_all s hk]
  have h := accounted hk s
  simp only [quota,doneCount,capHeld] at *
  omega

theorem demanded (j : ℕ) : frequency (quota s).need (some j) ≤ byCode j k s := by
  rw [ready]
  split
  · have h : 2*(quota s).w j ≤ Lower.Sorting.Runs.amount j k s := by
      simp only [quota,within,Lower.aligned]
      omega
    simp only [quota,Lower.Sorting.Runs.amount,stock,excess,prior_step s j,booking] at h ⊢
    have h₁ : use13 k s ≤ byCode 13 k s := min_le_right _ _
    have h₂ : use18 k s ≤ byCode 18 k s := min_le_right _ _
    have m₁ : mixed k s ≤ left13 k s := min_le_left _ _
    have m₂ : mixed k s ≤ left18 k s := min_le_right _ _
    by_cases a : j = 13
    · subst j
      simp [remaining13] at h ⊢
      unfold left13 at h m₁
      omega
    by_cases b : j = 18
    · subst j
      simp [rem18] at h ⊢
      unfold left18 at h m₂
      omega
    · have c : 13 < j+1 ↔ 13 < j := by omega
      have d : 18 < j+1 ↔ 18 < j := by omega
      simp [a,b,c,d] at h ⊢
      omega
  · exact Nat.zero_le _

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.card
#print axioms HeapBounds.HeldSites.Calendar.Matching.demanded
