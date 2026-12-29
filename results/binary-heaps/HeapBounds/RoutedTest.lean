import HeapBounds.RoutedPairs

/-! Observations on a finite alphabet. The table can be random and
its entries do not have to converge individually. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Lower.Sorting (point forecast_sum weights)
variable {α : Type} [Fintype α]
def cost (A : α → Count) (f : α → ℝ) : Count :=
  fun k s => ∑ i, f i * A i k s

theorem cost_add (A : α → Count) (f g : α → ℝ) :
    cost A (fun i => f i + g i) = fun k s => cost A f k s + cost A g k s := by
  funext k s
  simp only [cost,add_mul,sum_add_distrib]

theorem cost_mul (A : α → Count) (a : ℝ) (f : α → ℝ) :
    cost A (fun i => a * f i) = fun k s => a * cost A f k s := by
  funext k s
  simp only [cost,mul_assoc,mul_sum]

theorem subtract (A : α → Count) (f g : α → ℝ) (a : ℝ) :
    cost A (fun i => f i - a * g i) = fun k s => cost A f k s - a * cost A g k s := by
  funext k s
  simp only [cost,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem bill_cost (A : α → Count) (p : α → ℕ → ℝ) (k : ℕ) :
    bill A p k = avg (cost A (fun i => p i k) k) := by
  unfold cost bill
  rw [avg_sum (fun i s => p i k * A i k s)]
  exact sum_congr rfl fun i _ => by rw [avg_scale,mul_comm]

variable {A : α → Count} {d : Concrete.Dist α} {r : ℝ} {f g : α → ℝ}

def Good (A : α → Count) (d : Concrete.Dist α) (r : ℝ) (f : α → ℝ) :=
  Forecast (cost A f) (r * d.eval f)

theorem Good.add (h : Good A d r f) (l : Good A d r g) :
    Good A d r (fun i => f i + g i) := by
  unfold Good at *
  rw [cost_add,Dist.add,mul_add]
  exact h.add l

theorem Good.mul (h : Good A d r f) (b : ℝ) :
    Good A d r (fun i => b * f i) := by
  unfold Good at *
  rw [cost_mul,Dist.mul,mul_left_comm]
  exact h.scale b

theorem Good.sub (h : Good A d r f) (l : Good A d r g) (b : ℝ) :
    Good A d r (fun i => f i - b * g i) := by
  unfold Good at *
  rw [subtract,Dist.sub,Dist.mul,mul_sub,mul_left_comm r b]
  exact h.sub (l.scale b)

variable [DecidableEq α]
theorem Follows.good (h : Follows A d r) (p : α → ℝ) : Good A d r p := by
  unfold Good cost
  rw [← weights d p,mul_sum]
  apply forecast_sum
  intro i
  rw [mul_left_comm]
  exact (h i).scale (p i)


end
end HeapBounds.Inventory.Routed
