import HeapBounds.SortingLaw

/-! Two disjoint classes compete for matches. The unselected
histogram counts every copy left after both proportional cuts. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete

variable {α : Type} [Fintype α] [LinearOrder α]

structure Candidates (α : Type) [Fintype α] where
  population : Batch α
  left : α → Bool
  right : α → Bool
  separate : ∀ i, left i = true → right i = false
  bound : ∀ k s, total population k s ≤ 2^k/32

namespace Candidates

variable (a : Candidates α)

def L := select a.population a.left
def R := select a.population a.right
def pairs : Raw := fun k s => min (total a.L k s) (total a.R k s)
def first := take a.pairs a.L
def second := take a.pairs a.R
def rest : Batch α := fun i k s => a.population i k s - a.first i k s - a.second i k s

omit [LinearOrder α] in
theorem pairs_bound (k : ℕ) (s : Sample k) : a.pairs k s ≤ 2^k/32 := by
  refine (min_le_left _ _).trans (le_trans ?_ (a.bound k s))
  exact sum_le_sum (fun i _ => by unfold L select; split <;> simp)

theorem first_total : total a.first = a.pairs := total_take (fun _ _ => min_le_left _ _)
theorem second_total : total a.second = a.pairs := total_take (fun _ _ => min_le_right _ _)

theorem used (i : α) (k : ℕ) (s : Sample k) :
    a.first i k s + a.second i k s ≤ a.population i k s := by
  refine (Nat.add_le_add
    (take_le (p:=a.pairs) (A:=a.L) (fun _ _ => min_le_left _ _) i k s)
    (take_le (p:=a.pairs) (A:=a.R) (fun _ _ => min_le_right _ _) i k s)).trans ?_
  by_cases h : a.left i = true
  · simp [L,R,select,h,a.separate i h]
  · simp only [L,R,select,ite_eq_right h,zero_add]; split <;> simp

theorem rest_total (k : ℕ) (s : Sample k) :
    total a.rest k s + 2*a.pairs k s = total a.population k s := by
  rw [two_mul,← a.first_total]
  conv_lhs => rhs; rhs; rw [a.first_total,← a.second_total]
  simp only [total,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by have := a.used i k s; unfold rest; omega)

theorem rest_bound (k : ℕ) (s : Sample k) : total a.rest k s ≤ 2^k/32 := by
  have e := a.rest_total k s
  have b := a.bound k s
  omega

variable {d : Concrete.Dist α}

theorem pairs_forecast (h : Law a.population d 1)
    (hp : 0 < d.probability a.right) (hl : d.probability a.right < d.probability a.left) :
    Forecast (norm a.pairs) (d.probability a.right) := by
  have t := min_raw (h.selected a.left (hp.trans hl)).total_eq
    (h.selected a.right hp).total_eq hl.ne'
  rw [min_eq_right hl.le] at t
  exact t

theorem first_law (h : Law a.population d 1)
    (hp : 0 < d.probability a.right) (hl : d.probability a.right < d.probability a.left) :
    Law a.first (d.given a.left) (d.probability a.right) :=
  sampled (hp.trans hl) (h.selected a.left (hp.trans hl))
    (a.pairs_forecast h hp hl) a.pairs_bound

theorem second_law (h : Law a.population d 1)
    (hp : 0 < d.probability a.right) (hl : d.probability a.right < d.probability a.left) :
    Law a.second (d.given a.right) (d.probability a.right) :=
  sampled hp (h.selected a.right hp) (a.pairs_forecast h hp hl) a.pairs_bound

theorem rest_law (h : Law a.population d 1)
    (hp : 0 < d.probability a.right) (hl : d.probability a.right < d.probability a.left)
    {e : Concrete.Dist α} {m : ℝ} (law : ∀ f, d.eval f =
      d.probability a.right * ((d.given a.left).eval f + (d.given a.right).eval f) + m * e.eval f) :
    Law a.rest e m := by
  intro i
  have q := sub_raw (sub_raw (h i) (a.first_law h hp hl i)
    (fun k s => by have := a.used i k s; omega)) (a.second_law h hp hl i)
      (fun k s => by have := a.used i k s; omega)
  rw [law (point i)] at q
  rw [show m * e.eval (point i) =
    1 * (d.probability a.right * ((d.given a.left).eval (point i) +
      (d.given a.right).eval (point i)) + m * e.eval (point i)) -
    d.probability a.right * (d.given a.left).eval (point i) -
    d.probability a.right * (d.given a.right).eval (point i) by ring]
  exact q

end Candidates

end
end HeapBounds.Inventory.Lower.Sorting
