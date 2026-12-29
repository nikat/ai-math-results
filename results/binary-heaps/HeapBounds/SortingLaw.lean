import HeapBounds.SortingMatrix
import HeapBounds.Conserve31
import HeapBounds.ScoreKernel

/-! Transfer finite measures through the integer allocation. The
forecast for each product is obtained without independence of the
empirical histograms, including when the same histogram is used twice. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete

variable {α : Type} [Fintype α] [DecidableEq α]

def point (i j : α) : ℝ := if j = i then 1 else 0

def Law (A : Batch α) (d : Concrete.Dist α) (m : ℝ) :=
  ∀ i, Forecast (norm (A i)) (m * d.eval (point i))

def eval (A : Batch α) (f : α → ℝ) : Count := fun k s =>
  ∑ i, f i * norm (A i) k s

theorem eval_point (A : Batch α) (i : α) :
    eval A (point i) = norm (A i) := by
  funext k s
  simp [eval,point]

omit [DecidableEq α] in
theorem eval_total (A : Batch α) : eval A (fun _ => 1) = norm (total A) := by
  funext k s
  simp only [eval,norm,total,units,one_mul,Nat.cast_sum,div_eq_mul_inv,← sum_mul,← mul_sum]

theorem forecast_sum (C : α → Count) (c : α → ℝ) (h : ∀ i, Forecast (C i) (c i)) :
    Forecast (fun k s => ∑ i, C i k s) (∑ i, c i) := by
  suffices ∀ t : Finset α, Forecast (fun k s => ∑ i ∈ t, C i k s) (∑ i ∈ t, c i) from
    this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using Forecast.const 0
  | @insert i t hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem weights (d : Concrete.Dist α) (f : α → ℝ) :
    ∑ i, f i * d.eval (point i) = d.eval f := by
  have g (t : Finset α) :
      ∑ i ∈ t, f i * d.eval (point i) = d.eval (fun x => ∑ i ∈ t, f i * point i x) := by
    induction t using Finset.induction_on with
    | empty => simp [Dist.const]
    | @insert i t hi ih => simp only [sum_insert hi,Dist.add,Dist.mul,ih]
  rw [g]
  simp [point]

variable {A B : Batch α} {d e : Concrete.Dist α} {m n : ℝ}

theorem Law.price (h : Law A d m) (f : α → ℝ) :
    Forecast (eval A f) (m * d.eval f) := by
  rw [← weights d f,mul_sum]
  unfold eval
  apply forecast_sum
  intro i
  rw [mul_left_comm]
  exact (h i).scale (f i)

theorem Law.total_eq (h : Law A d m) : Forecast (norm (total A)) m := by
  simpa only [eval_total,Dist.const,mul_one] using h.price (fun _ => 1)

def select (A : Batch α) (p : α → Bool) : Batch α := fun i k s => if p i then A i k s else 0

theorem Law.selected (h : Law A d 1) (p : α → Bool) (hp : 0 < d.probability p) :
    Law (select A p) (d.given p) (d.probability p) := by
  intro i
  rw [mul_comm,Dist.given_eval _ _ hp]
  have g : norm (select A p i) = eval A (fun x => Dist.indicator p x * point i x) := by
    funext k s
    simp [eval,point,select,Dist.indicator,norm,units,ite_div]
  rw [g]
  simpa only [one_mul] using h.price (fun x => Dist.indicator p x * point i x)

def charge (b : Bool) (A B : Batch α) (f : α → α → ℝ) : Count :=
  fun k s => ∑ i, ∑ j, f i j * norm (matrix b A B i j) k s

theorem Law.product (a : Law A d m) (r : Law B e m) (hm : 0 < m)
    (bound : ∀ k s, total A k s ≤ 2^k/32) (b : Bool) (f : α → α → ℝ) :
    Forecast (charge b A B f) (m * d.eval (fun x => e.eval (f x))) := by
  rw [← weights d _,mul_sum]
  unfold charge
  apply forecast_sum
  intro i
  rw [← weights e _,sum_mul,mul_sum]
  apply forecast_sum
  intro j
  have z := (matrix_forecast b i j bound (a i) (r j) r.total_eq hm).scale (f i j)
  convert z using 1
  field_simp

section
variable {β : Type} [Fintype β] [LinearOrder β] {P : Batch β} {D : Concrete.Dist β}

theorem sampled {p : Raw} (hm : 0 < m) (h : Law P D m)
    (hp : Forecast (norm p) n) (bound : ∀ k s, p k s ≤ 2^k/32) :
    Law (take p P) D n := by
  intro i
  convert take_forecast bound hp h.total_eq hm i (h i) using 1
  field_simp
end

end
end HeapBounds.Inventory.Lower.Sorting
