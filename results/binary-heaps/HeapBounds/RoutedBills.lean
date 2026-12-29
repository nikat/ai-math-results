import HeapBounds.RoutedAverage
import HeapBounds.SortingLaw

/-! Pricing a finite population at every height. The empirical table
may depend on all the preceding comparisons. The height-dependent
price only needs a uniform bound. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Lower.Sorting (point weights)
variable {α : Type} [Fintype α]

def bill (A : α → Count) (p : α → ℕ → ℝ) (k : ℕ) :=
  ∑ i, avg (A i k) * p i k

def assemble (A : α → Count) (a : α → ℝ) (p : α → ℕ → ℝ)
    (f : ∀ i, Forecast (A i) (a i)) (B : ℝ) (hb : 0 ≤ B) (hp : ∀ i k, |p i k| ≤ B)
    {actual ideal : ℕ → ℝ} (common : ℕ → ℝ) (pool : Count) (m : ℝ)
    (h : ∀ᶠ k in atTop, actual k = common k + bill A p k)
    (e : ∀ᶠ k in atTop, ideal (k-1) = common k + ∑ i, a i * p i k) :
    Mix actual ideal pool m where
  classes := Fintype.card α
  freq i := A ((Fintype.equivFin α).symm i)
  weight i := a ((Fintype.equivFin α).symm i)
  predicted i := f _
  common := common
  main _ := 0
  price i := p ((Fintype.equivFin α).symm i)
  cap := B
  single _ := by simpa
  bounded _ _ := hp _ _
  finite := by
    filter_upwards [h] with k hk
    rw [hk,bill,mul_zero,add_zero]
    exact congrArg (common k + ·)
      ((Fintype.equivFin α).symm.sum_comp (fun i => avg (A i k) * p i k)).symm
  fixed := by
    filter_upwards [e] with k hk
    rw [hk,mul_zero,add_zero]
    exact congrArg (common k + ·)
      ((Fintype.equivFin α).symm.sum_comp (fun i => a i * p i k)).symm

variable [DecidableEq α]
def Follows (A : α → Count) (d : Concrete.Dist α) (r : ℝ) :=
  ∀ i, Forecast (A i) (r * d.eval (point i))

theorem total (d : Concrete.Dist α) (r : ℝ) (p : α → ℝ) :
    (∑ i, r * d.eval (point i) * p i) = r * d.eval p := by
  rw [← weights d p,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def single (A : α → Count) (d : Concrete.Dist α) (r : ℝ) (p : α → ℕ → ℝ)
    (f : Follows A d r) (B : ℝ) (hb : 0 ≤ B) (hp : ∀ i k, |p i k| ≤ B)
    {actual ideal : ℕ → ℝ} (common : ℕ → ℝ) (pool : Count) (m : ℝ)
    (h : ∀ᶠ k in atTop, actual k = common k + bill A p k)
    (e : ∀ᶠ k in atTop, ideal (k-1) = common k + r * d.eval (fun i => p i k)) :
    Mix actual ideal pool m :=
  assemble A _ p f B hb hp common pool m h (by
    filter_upwards [e] with k hk
    rw [hk,total d r (fun i => p i k)])

end
end HeapBounds.Inventory.Routed
