import HeapBounds.PartnerSupply

/-!
# The complete matching uses every row exactly once

All held positions occur among fixed requests. It follows that each
remaining pair necessarily consists of two ordinary rows.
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

variable {k : ℕ} {b : Amounts} {r : Index k → Option ℕ}

structure Feasible (b : Amounts) (r : Index k → Option ℕ) : Prop where
  size : Fintype.card b.Jobs = 2^k/32
  room : 2*(2^k/32) = 2^k/16
  available : ∀ z, frequency b.need z ≤ frequency r z
  exhaust : frequency b.need none = frequency r none

theorem feasible (hk : 5 ≤ k) (s : Sample k) : Feasible (quota s) (pool s) := by
  refine ⟨card s hk,?_,fits s hk,?_⟩
  · obtain ⟨x,e⟩ := Nat.pow_dvd_pow 2 hk
    omega
  · rw [reserved,used_all s hk,free s hk]

abbrev Top (k : ℕ) := Fin (2^k/32)

structure Sheet (b : Amounts) (r : Index k → Option ℕ) where
  top : b.Jobs ≃ Top k
  rows : (b.Jobs × Bool) ≃ Index k
  fixed : ∀ x d, r (rows (.inl x,d)) = b.need (x,d)
  extra : ∀ j d, r (rows (.inr j,d)) ≠ none

theorem extras (h : Feasible b r) (e : (b.Jobs × Bool) ≃ Index k)
    (u : ∀ x d, r (e (.inl x,d)) = b.need (x,d)) :
    ∀ j d, r (e (.inr j,d)) ≠ none := by
  have a := h.exhaust
  rw [frequency,frequency,← Equiv.sum_comp e (fun i => if r i = none then (1:ℕ) else 0),
    Fintype.sum_prod_type,Fintype.sum_prod_type] at a
  conv_rhs at a => rw [Fintype.sum_sum_type]
  simp only [u] at a
  have z := (Nat.left_eq_add.mp a)
  intro j d eq
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z j (mem_univ j)
  have w := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp t d (mem_univ d)
  simp [eq] at w

def sheet (h : Feasible b r) : Sheet b r := by
  have size : Fintype.card (b.Jobs × Bool) = Fintype.card (Index k) := by
    rw [Fintype.card_prod,Fintype.card_bool,h.size,mul_comm,h.room,Fintype.card_fin]
  let z := fill (R:=Fin b.r) b.need r size h.available
  exact ⟨Fintype.equivOfCardEq (h.size.trans (Fintype.card_fin _).symm),z.choose,
    z.choose_spec,extras h z.choose z.choose_spec⟩

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.sheet
#print axioms HeapBounds.HeldSites.Calendar.Matching.feasible
