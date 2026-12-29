import HeapBounds.PartnerQuota

/-!
# Physical supply of colours

The first unprepared row of each held pair contributes one uncoloured
unit. Each ordinary row contributes its observed code.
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

def offer (i : ℕ) : Option ℕ :=
  if Allocation.ordinary s i then some (readCode (Allocation.row s i)) else none

abbrev Index (k : ℕ) := Fin (2^k/16)
def pool (i : Index k) := offer s i.val

theorem some_iff (i : Index k) (j : ℕ) : pool s i = some j ↔
    Allocation.ordinary s i.val ∧ readCode (Allocation.row s i.val) = j := by
  by_cases h : Allocation.ordinary s i.val <;> simp [pool,offer,h]

theorem none_iff (i : Index k) : pool s i = none ↔ Reserved s i.val := by
  simp [pool,offer,Allocation.ordinary,i.isLt,Reserved]

theorem free (hk : 5 ≤ k) : held k s = frequency (pool s) none := by
  rw [frequency_eq,← Fintype.card_fin (held k s)]
  have good (i : Fin (held k s)) : Reserved s (firstPair s 2 + i.val) := by
    unfold Reserved
    omega
  let f (i : Fin (held k s)) : Index k :=
    ⟨firstPair s 2 + i.val,(reserved_types s (by omega) (good i)).1⟩
  let g (i : Fin (held k s)) : {x // pool s x = none} :=
    ⟨f i,(none_iff s _).2 (good i)⟩
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun x => x.val.val) eq))
  · intro i
    obtain ⟨a,b⟩ := (none_iff s i.val).mp i.property
    refine ⟨⟨i.val.val - firstPair s 2,by omega⟩,Subtype.ext (Fin.ext ?_)⟩
    exact Nat.add_sub_of_le a

theorem tally_eq (P : ℕ → Bool) : Partners.tally P k s =
    ∑ i : Fin (2^k), (match offer s i with
        | none => (0:ℕ) | some j => if P j then 1 else 0) := by
  unfold Partners.tally
  refine sum_congr rfl ?_
  intro i _
  simp only [offer,allRows]
  by_cases a : Allocation.ordinary s i.val
  · rw [ite_eq_left a,ite_eq_left a]
    rfl
  · rw [ite_eq_right a,ite_eq_right a]

theorem frequency_code (j : ℕ) : frequency (pool s) (some j) = byCode j k s := by
  rw [byCode,tally_eq]
  let f := fun i : ℕ => if offer s i = some j then (1:ℕ) else 0
  have e (i : Fin (2^k)) : (match offer s i with
      | none => (0:ℕ) | some c => if (c == j) then 1 else 0) = f i := by
    cases h : offer s i <;> simp [f,h]
  rw [sum_congr rfl (fun i _ => e i)]
  change (∑ i : Index k, f i.val) = ∑ i : Fin (2^k), f i.val
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  refine sum_subset (range_mono (Nat.div_le_self _ _)) ?_
  intro i _ h
  have n : ¬Allocation.ordinary s i := fun a => h (mem_range.mpr a.1)
  simp [f,offer,n]

theorem fits (hk : 5 ≤ k) (z : Option ℕ) :
    frequency (quota s).need z ≤ frequency (pool s) z := by
  cases z with
  | none => rw [reserved,used_all s hk]; exact (free s hk).le
  | some j => rw [frequency_code]; exact demanded s j

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.fits
