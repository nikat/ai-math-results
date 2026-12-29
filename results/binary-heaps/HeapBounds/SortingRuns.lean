import HeapBounds.SortingShares

/-! Restore all ordinary pairs after booking and mixed matching.
The residual list is sorted by actual codes, including both 13 and
18. At most 35 pairs cross its code boundaries. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Fifteen Fifteen.Allocation Fifteen.Allocation.Partners

namespace Runs

def rem18 : Raw := fun k s => left18 k s - mixed k s

def stock (n : ℕ) : Raw := fun k s =>
  excess n k s + (if 13 < n then remaining13 k s else 0) +
    (if 18 < n then rem18 k s else 0)

def amount (j : ℕ) : Raw := fun k s => stock (j+1) k s - stock j k s
def within (j : ℕ) := aligned (stock j) (amount j)
def doneCount (n : ℕ) : Raw := fun k s => ∑ j ∈ range n, within j k s
def crossing : Raw := fun k s => sortedSize k s / 2 - doneCount 35 k s

theorem mono (k : ℕ) (s : Sample k) : Monotone (fun n => stock n k s) := by
  intro i j h
  have a : prior i k s ≤ prior j k s := prior_mono k s h
  simp only [stock,excess,booking]
  split_ifs <;> omega

theorem empty (k : ℕ) (s : Sample k) : stock 0 k s = 0 := by
  have h : prior 0 k s = 0 := by
    unfold prior tally
    exact sum_eq_zero fun i _ => by cases allRows k i s <;> simp [before]
  simp [stock,excess,h]

theorem complete : stock 35 = sortedSize := by
  funext k s
  simp [stock,sortedSize,rem18]

theorem done_bounds (n k : ℕ) (s : Sample k) :
    2 * doneCount n k s ≤ stock n k s ∧ stock n k s ≤ 2 * doneCount n k s + 2*n := by
  induction n with
  | zero => simp [empty,doneCount]
  | succ n ih =>
    have m : stock n k s ≤ stock (n+1) k s := mono k s (Nat.le_succ n)
    have e : doneCount (n+1) k s = doneCount n k s + within n k s := by
      simp [doneCount,sum_range_succ]
    rw [e]
    clear e
    unfold within aligned amount
    omega

theorem crossing_bound (k : ℕ) (s : Sample k) :
    doneCount 35 k s + crossing k s = sortedSize k s / 2 ∧ crossing k s ≤ 35 := by
  have h := done_bounds 35 k s
  rw [complete] at h
  unfold crossing
  omega

theorem accounted {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    held k s + mixed k s + doneCount 35 k s + crossing k s = capHeld k s := by
  have h := (crossing_bound k s).1
  have q := sorted_size hk s
  omega

theorem add_raw {A B : Raw} {a b : ℝ} (ha : Forecast (norm A) a) (hb : Forecast (norm B) b) :
    Forecast (norm (fun k s => A k s + B k s)) (a+b) := by
  convert ha.add hb using 1
  funext k s
  simp [norm,units,Nat.cast_add,mul_add,add_div]

theorem rem18_ok : Forecast (norm rem18) 0 := by
  have h := sub_raw (X:=left18) (Y:=mixed)
    (show Forecast (norm left18) (8752/39375) by rw [norm_left18]; exact actual_matching.2.1)
    (show Forecast (norm mixed) (8752/39375) by rw [norm_mixed]; exact actual_matching.2.2.1)
    (fun _ _ => min_le_right _ _)
  rw [sub_self] at h
  exact h

theorem rem13_ok : Forecast (norm remaining13) (1246/39375) := by
  unfold remaining13
  rw [normalize_sub left13 mixed (fun _ _ => min_le_left _ _),norm_left13,norm_mixed]
  convert actual_matching.1.sub actual_matching.2.2.1 using 1
  norm_num

theorem stock_ok (n : ℕ) :
    Forecast (norm (stock n)) (if 13 < n then 1246/39375 else 0) := by
  have a : Forecast (norm (fun k s => if 13 < n then remaining13 k s else 0))
      (if 13 < n then 1246/39375 else 0) := by
    by_cases h : 13 < n
    · simpa only [ite_eq_left h] using rem13_ok
    simp only [ite_eq_right h]
    convert Forecast.const 0 using 1
    funext k s
    simp [norm,units]
  have b : Forecast (norm (fun k s => if 18 < n then rem18 k s else 0)) 0 := by
    by_cases h : 18 < n
    · simpa only [ite_eq_left h] using rem18_ok
    simp only [ite_eq_right h]
    convert Forecast.const 0 using 1
    funext k s
    simp [norm,units]
  have e := add_raw (add_raw (forecast_excess n) a) b
  rw [zero_add,add_zero] at e
  exact e

theorem within_ok (j : ℕ) :
    Forecast (norm (within j)) (if j = 13 then 623/39375 else 0) := by
  have q := sub_raw (stock_ok (j+1)) (stock_ok j)
    (fun k s => mono k s (Nat.le_succ j))
  convert forecast_aligned (stock j) q using 1
  · rfl
  · split_ifs <;> first | norm_num; done | omega

end Runs

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Runs.accounted
#print axioms HeapBounds.Inventory.Lower.Sorting.Runs.within_ok
