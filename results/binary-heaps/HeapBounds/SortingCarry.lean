import HeapBounds.SortingJoin
import HeapBounds.Sequential

/-! Rounding at the 63-key join leaves only boundedly many copies
outside the two integer matrices. Their prices may depend on the
entire comparison history. The forecast uses just the principal terms. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary ThirtyOne

local instance : Fintype State := alphabet
set_option linter.concreteInstances false

namespace Parents

variable [LinearOrder State] (p : Parents)

def residue : Raw := fun k s =>
  total (unused false p.cuts.first p.cuts.second) k s +
  total (unused false p.cuts.second p.cuts.first) k s +
  total (unused true p.cuts.rest p.cuts.rest) k s

def cap := Fintype.card State * (Fintype.card State * 2)

theorem residue_bound (k : ℕ) (s : Sample k) : p.residue k s ≤ cap + cap + cap := by
  have h : total p.cuts.first = total p.cuts.second :=
    p.cuts.first_total.trans p.cuts.second_total.symm
  exact Nat.add_le_add
    (Nat.add_le_add (unused_bound false _ _ h k s) (unused_bound false _ _ h.symm k s))
    (unused_bound true _ _ rfl k s)

theorem unused_equal (k : ℕ) (s : Sample k) :
    total (unused false p.cuts.first p.cuts.second) k s =
    total (unused false p.cuts.second p.cuts.first) k s := by
  have h : total p.cuts.first = total p.cuts.second :=
    p.cuts.first_total.trans p.cuts.second_total.symm
  have ht (A B : Batch State) (e : total A = total B) :
      total (unused false A B) k s + (∑ i, ∑ j, matrix false A B i j k s) = total A k s := by
    simp only [total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (row_budget false _ _ e i k s).1
  have a := ht _ _ h
  have b := ht _ _ h.symm
  rw [sum_comm] at b
  simp only [transpose _ _ h.symm] at b
  rw [h] at a
  exact Nat.add_right_cancel (a.trans b.symm)

abbrev Prices := ∀ k, Sample k → ℕ → ℝ

def leftover (r : Prices) : Count := fun k s =>
  (∑ j ∈ range (p.residue k s), 32 * r k s j) / (2 : ℝ)^k

theorem leftover_bound (r : Prices) (B : ℝ) (hp : 0 ≤ B)
    (h : ∀ k s j, j < p.residue k s → |r k s j| ≤ B) (k : ℕ) (s : Sample k) :
    |p.leftover r k s| ≤ (cap + cap + cap : ℕ) * (32 * B) / (2:ℝ)^k := by
  rw [leftover,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each (j) (hj : j ∈ range (p.residue k s)) : |32 * r k s j| ≤ 32 * B := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]
    exact mul_le_mul_of_nonneg_left (h k s j (mem_range.mp hj)) (by norm_num)
  refine (sum_le_sum each).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.residue_bound k s)) (by positivity)

/-- One output statistic. The history need only determine earlier
errors and give the current conditional price. Zero padding is allowed
in the list of prices for the leftover copies. -/
structure Observation (f : Join.Input → ℝ) (Y : Count) where
  stream : Stream
  extra : Prices
  bound : ℝ
  nonneg : 0 ≤ bound
  small : ∀ k s j, j < p.residue k s → |extra k s j| ≤ bound
  realized : ∀ᶠ k in atTop, ∀ s, Y k s = Stream.tally stream.paid k s
  counted : ∀ᶠ k in atTop, ∀ s, Stream.tally stream.price k s =
    p.principal f k s + p.leftover extra k s

namespace Observation

variable {p} {f : Join.Input → ℝ} {Y : Count} (o : p.Observation f Y)

def update : Update Y (p.principal f) := by
  apply o.stream.update 0 ((cap + cap + cap : ℕ) * (32 * o.bound))
  · filter_upwards [o.realized] with k hk
    intro s
    simp [hk s]
  · filter_upwards [o.counted] with k hk
    intro s
    rw [hk,add_sub_cancel_left]
    exact p.leftover_bound o.extra o.bound o.nonneg o.small k s

include o in
theorem forecast (h : p.Correct) : Forecast Y (Join.inputs.eval f) :=
  (p.forecast_principal h f).step o.update

def adjust (h : p.Correct) {X : Count} (x : Forecast X (Join.inputs.eval f)) :
    Score.Adjusted Y X where
  offset k s := p.principal f k s - X k s
  small := by simpa only [sub_self] using (p.forecast_principal h f).sub x
  step := by
    rw [show (fun k s => X k s + (p.principal f k s - X k s)) = p.principal f by
      funext k s; ring]
    exact o.update

end Observation
end Parents

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.Observation.adjust
