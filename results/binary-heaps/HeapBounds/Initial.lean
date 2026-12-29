import HeapBounds.FifteenProof
import HeapBounds.ReadyFees

/-! The normalized charges and ready inventory use the same uniform
rank assignment. The unit is one group of 31 eventual keys. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
open scoped Classical
noncomputable section

open Filter Topology

theorem ready_forecasts :
    Forecast readyBase (304/9) ∧ Forecast readyCost (214/63) ∧
    ∀ Z : ℕ → ℝ, Forecast (value15 allRows Z) (rate15 Z) :=
  ⟨forecast_readyBase fresh,forecast_readyCost fresh,forecast_readyPrice fresh⟩

theorem ready_convergence :
    Tendsto (fun k => avg (readyBase k)) atTop (𝓝 (304/9)) ∧
    ∀ Z : ℕ → ℝ, Tendsto (fun k => avg (value15 allRows Z k)) atTop (𝓝 (rate15 Z)) :=
  ⟨ready_forecasts.1.tracks.mean,fun Z => (ready_forecasts.2.2 Z).tracks.mean⟩


end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.ready_convergence
