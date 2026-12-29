import HeapBounds.SortingRuns
import HeapBounds.SortingCarry

/-! Price all new groups of 31 keys, including complete ordinary
pairs of every nonprincipal code. The bounded crossing term may
depend on the entire history. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Fifteen Fifteen.Allocation Fifteen.Allocation.Partners

namespace Runs

open Truncation Truncation.Concrete Boundary

def means (g : ℕ → ℝ) (n : ℕ) : Count := fun k s =>
  ∑ j ∈ range n, g j * norm (within j) k s

theorem means_ok (g : ℕ → ℝ) (n : ℕ) :
    Forecast (means g n) (if 13 < n then 623/39375 * g 13 else 0) := by
  induction n with
  | zero =>
    convert Forecast.const 0 using 1
    · funext k s; simp [means]
    · simp
  | succ n ih =>
    have a := ih.add ((within_ok n).scale (g n))
    convert a using 1
    · funext k s
      simp [means,sum_range_succ]
    · by_cases hn : n = 13
      · subst n
        norm_num
        ring
      · have e : 13 < n+1 ↔ 13 < n := by omega
        simp [e,hn]

def expected (t : Token → ℝ) (g : ℕ → ℝ) : Count := fun k s =>
  bookedFee (fun j => t (.held j)) k s + t .mixed * norm mixed k s +
  means g 35 k s

theorem expected_ok (t : Token → ℝ) (g : ℕ → ℝ) (eq : g 13 = t .same) :
    Forecast (expected t g) (token.eval t) := by
  have e := forecast_match (fun j => t (.held j)) (t .mixed) 0
  have a := means_ok g 35
  rw [ite_eq_left (by decide),eq] at a
  rw [token_eval]
  convert e.add a using 1
  · funext k s
    rw [expected,matchCost,norm_mixed,zero_mul,add_zero]
  · unfold matchRate ThirtyOne.combine
    ring

structure Layer (Y : Count) (t : Token → ℝ) (g : ℕ → ℝ) where
  draws : Stream
  extra : ∀ k, Sample k → ℕ → ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  small : ∀ k s j, j < crossing k s → |extra k s j| ≤ bound
  observed : ∀ᶠ k in atTop, ∀ s, Y k s = Stream.tally draws.paid k s
  counted : ∀ᶠ k in atTop, ∀ s, Stream.tally draws.price k s =
    expected t g k s + (∑ j ∈ range (crossing k s), 32 * extra k s j)/(2:ℝ)^k

namespace Layer
variable {Y : Count} {t : Token → ℝ} {g : ℕ → ℝ} (a : Layer Y t g)

def update : Update Y (expected t g) := by
  apply a.draws.update 0 (35 * (32 * a.bound))
  · filter_upwards [a.observed] with k hk
    intro s
    simp [hk s]
  · filter_upwards [a.counted] with k hk
    intro s
    rw [hk,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each (j) (hj : j ∈ range (crossing k s)) : |32*a.extra k s j| ≤ 32*a.bound := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]
      exact mul_le_mul_of_nonneg_left (a.small k s j (mem_range.mp hj)) (by norm_num)
    refine (sum_le_sum each).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (crossing_bound k s).2)
      (mul_nonneg (by norm_num) a.nonneg)

include a in
theorem forecast (h : g 13 = t .same) : Forecast Y (token.eval t) :=
  (expected_ok t g h).step a.update

end Layer

local instance : Fintype State := alphabet
set_option linter.concreteInstances false

structure Record [LinearOrder State] (p : Parents) (normal : State → State) (extra : Count) where
  mark : ∀ i, Layer (norm (p.population i))
    (fun t => (output t).eval (fun x => point i (normal x)))
    (fun j => (normalPair j j).eval (fun x => point i (normal x)))
  fee : Layer extra (fun t => (Paid.next t).fee) (fun j => (Paid.pair j j).fee)

variable [LinearOrder State] {p : Parents} {normal : State → State} {extra : Count}

theorem Record.correct (u : Record p normal extra) :
    Law p.population (law31.map normal) 1 := by
  intro i
  rw [one_mul]
  exact (u.mark i).forecast rfl

def birth (extra : Count) : Count := fun k s => readyBase k s + extra k s

theorem Record.build (u : Record p normal extra) : Forecast (birth extra) ThirtyOne.build := by
  rw [← Paid.predicted_price]
  exact ready_forecasts.1.add (u.fee.forecast rfl)

end Runs

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Runs.Record.correct
#print axioms HeapBounds.Inventory.Lower.Sorting.Runs.Record.build
