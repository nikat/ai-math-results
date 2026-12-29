import HeapBounds.SortingHistory

/-! The current slot has the stated conditional price given the
errors at every earlier slot. The zero extension at the end of a
stage also handles the tiny input sizes. -/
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


variable [LinearOrder State]
open Series (visitPrice quoted63)
open Regroup (onHistory expect)

theorem observe63 (s : Sample k) (i : Fin (2^k)) (f : layer5.S → ℝ) :
    session63.value.observed f k i s = 64 * Upper.Task.charge (marks63 s) i f := rfl

theorem at_height (hk : 6 ≤ k) (lab : ∀ s : Sample k, (frontier s).keys.Perm (List.range (2^k-1)))
    (f : layer5.S → ℝ) (i : Fin (2^k)) (h : Fin (2^k) → ℝ) :
    let μ := onHistory (fun _ => 1) (physical.past63 (visitPrice f) (session63.value.observed f) k i) h
    expect μ (session63.value.observed f k i) =
      expect μ (physical.quoted63 (visitPrice f) k i) := by
  dsimp only
  unfold Regroup.expect
  apply sum_rows (by omega)
  intro s
  have e := congrArg ((64:ℝ) * ·) (local63 s hk (lab s) f i _ (earlier63 f i (jobs63 s) h))
  simp only [mul_sum] at e
  refine Eq.trans (sum_congr rfl ?_) (e.trans (sum_congr rfl ?_))
  · intro t ht
    have q := same_jobs t (seen_row (by omega) ht)
    rw [onHistory,past63_eq,observe63]
    simp only [marks63,q,event63,decide_eq_true_eq,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  · intro t ht
    have q := same_jobs t (seen_row (by omega) ht)
    rw [onHistory,past63_eq,quoted63,quote63]
    simp only [marks63,q,event63,decide_eq_true_eq,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]

theorem before63 (hk : k < 6) (s : Sample k) (i : Fin (2^k)) (f : layer5.S → ℝ) :
    session63.value.observed f k i s = physical.quoted63 (visitPrice f) k i s := by
  have small : (2:ℕ)^k / 64 = 0 := by
    apply Nat.div_eq_of_lt
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 5 by omega)
    norm_num at u
    omega
  have noSlot : jobs63 s = [] := List.length_eq_zero_iff.mp (by simp [jobs63,small])
  rw [observe63,quoted63,quote63,marks63,noSlot]
  simp [Upper.Task.marks,Upper.Task.charge,Upper.Task.quote]


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.at_height
