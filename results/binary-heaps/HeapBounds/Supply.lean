import HeapBounds.Collect
import HeapBounds.QuotaSum

/-!
# The four inputs for the higher layers

The prediction uses the limiting proportional cut on the left.
An update from each prediction to a realized inventory needs to
account for finite sampling, including fluctuations of this cut.
-/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

namespace Score
open Finset Filter Topology

def residual : Count := fun k s => 1 - 2 * min (leftCount k s) (rightCount k s)
def mass : ℝ := 311/315

theorem positive : 0 < mass := by norm_num [mass]

theorem residual_forecast : Forecast residual mass := by
  have h := (Forecast.const 1).sub ((forecastLeft.minimum forecastRight (by rw [left_exact,right_exact]; norm_num)).scale 2)
  rw [min_eq_right surplus,right_exact] at h
  norm_num [mass] at h ⊢
  exact h

def lowScore := uptoCount (coeffCount false) (coeffCount true) residual
def nine := convCount (coeffCount false) (coeffCount true) residual 9

set_option maxHeartbeats 4000000 in
theorem bounds (j : ℕ) (hj : j ≤ 9) :
    (0 ≤ weightA j ∧ weightA j < 1) ∧ (0 < weightB j ∧ weightB j < mass) := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [weightA,weightB,ind,mass]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem x_value : upto weightA weightB mass = Pricing.x := by
  norm_num [upto,conv,sum_range_succ,weightA,weightB,mass,ind,Pricing.x]

set_option maxHeartbeats 3000000 in
theorem z_value : conv weightA weightB mass 9 = Pricing.z := by
  norm_num [conv,sum_range_succ,weightA,weightB,mass,ind,Pricing.z]

theorem forecastX : Forecast lowScore Pricing.x := by
  rw [← x_value]
  exact forecastUpto_exact before_coeff after_coeff residual_forecast positive
    (fun j hj => (bounds j (by omega)).1) (fun j hj => (bounds j (by omega)).2) prior_nonneg

theorem forecastZ : Forecast nine Pricing.z := by
  rw [← z_value]
  exact forecastConv_exact before_coeff after_coeff residual_forecast positive 9
    (fun j hj => (bounds j hj).1) (fun j hj => (bounds j hj).2) prior_nonneg

theorem four_means :
    Tendsto (fun k => avg (lowScore k)) atTop (𝓝 Pricing.x) ∧
    Tendsto (fun k => avg (Probe.highPool k)) atTop (𝓝 Pricing.y) ∧
    Tendsto (fun k => avg (nine k)) atTop (𝓝 Pricing.z) ∧
    Tendsto (fun k => avg (Probe.freePool k)) atTop (𝓝 Pricing.t) :=
  ⟨forecastX.tracks.mean,Probe.forecastY.tracks.mean,forecastZ.tracks.mean,
    Probe.forecastT.tracks.mean⟩

/-- Allow a predictable adjustment for the realized proportional cut
and for exceptional pairs. Its forecast must be derived by the same
rules. The remaining fluctuation requires an orthogonality proof. -/
structure Adjusted (Y X : Count) where
  offset : Count
  small : Forecast offset 0
  step : Update Y (fun k s => X k s + offset k s)

theorem Adjusted.forecast {Y X : Count} {x : ℝ} (d : Adjusted Y X)
    (h : Forecast X x) : Forecast Y x := by
  simpa only [add_zero] using (h.add d.small).step d.step

/-- There is no assumption about the limits of the realized pools. -/
structure Steps (P : Pools) where
  makeX : Adjusted P.X lowScore
  makeY : Adjusted P.Y Probe.highPool
  makeZ : Adjusted P.Z nine
  makeT : Adjusted P.T Probe.freePool
  l7 : Update P.left7 (fun k s => (126/127)*(P.X k s - P.take6 k s + P.Z k s))
  r7 : Update P.right7 (fun k s => (1/127)*P.pool5 k s)
  l8 : Update P.left8 (fun k s => (254/255)*(P.left7 k s - P.take7 k s))
  r8 : Update P.right8 (fun k s => (1/255)*P.pool6 k s)
  w6step : Update P.pool6 (fun k s => (126/127*(62/63))*P.pool5 k s)
  w7step : Update P.pool7 (fun k s => (254/255*(126/127))*P.pool6 k s)

def Steps.rules {P : Pools} (h : Steps P) : Rules P :=
  ⟨h.makeX.forecast forecastX,h.makeY.forecast Probe.forecastY,h.makeZ.forecast forecastZ,
    h.makeT.forecast Probe.forecastT,h.l7,h.r7,h.l8,h.r8,h.w6step,h.w7step⟩

theorem Steps.forecasts {P : Pools} (h : Steps P) :
    Forecast P.take6 Pricing.y ∧ Forecast P.take7 Pricing.q7 ∧ Forecast P.take8 Pricing.q8 ∧
    Forecast P.pool5 Pricing.v ∧ Forecast P.pool6 Pricing.w6 ∧ Forecast P.pool7 Pricing.w7 :=
  h.rules.forecasts

end Score

end
end HeapBounds.Inventory.Lower.ThirtyOne

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.four_means
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.Steps.forecasts

