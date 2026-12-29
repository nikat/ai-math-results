import HeapBounds.SortingPush

/-! Incidence at 31 and equivariance at 63 suffice for the four
inventory updates and for the formation-price estimate. -/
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

namespace Observation
variable [LinearOrder State] {p : Parents} {f : Join.Input → ℝ} {Y : Count} (o : p.Observation f Y)

def stable_adjust (h : p.Classified) (hf : Stable f) {X : Count} (x : Forecast X (Join.inputs.eval f)) :
    Score.Adjusted Y X where
  offset k s := p.principal f k s - X k s
  small := by simpa only [sub_self] using (h.principal hf).sub x
  step := by
    rw [show (fun k s => X k s + (p.principal f k s - X k s)) = p.principal f by
      funext k s; ring]
    exact o.update

end Observation

variable [LinearOrder State] {p : Parents} {P : Pools} {extra : Count}

def Events.from_record (obs : p.Events P) (u : Runs.Record p normal extra) (b : Selection.Batches P) :
    Score.Steps P :=
  b.steps
    (obs.x.stable_adjust u.correct stableX (by rw [event_mean,scoreX_probability]; exact Score.forecastX))
    (obs.y.stable_adjust u.correct stableY (by change Forecast _ (law63.probability highPrefix); erw [inventory_t_y.2]; exact Probe.forecastY))
    (obs.z.stable_adjust u.correct stableZ (by rw [event_mean,scoreZ_probability]; exact Score.forecastZ))
    (obs.t.stable_adjust u.correct stableT (by change Forecast _ (law63.probability unreserved); erw [inventory_t_y.1]; exact Probe.forecastT))

def from_birth {added : Count} (u : Runs.Record p normal extra)
    (o : p.Observation joinCharge added) :
    Score.Adjusted (fun k s => 2 * Runs.birth extra k s + added k s) predicted63 where
  offset k s := 2 * Runs.birth extra k s + p.principal joinCharge k s - predicted63 k s
  small := by
    have z := ((u.build.scale 2).add ((show p.Classified from u.correct).principal stable_fee)).sub forecast63
    rw [charges,sub_self] at z
    exact z
  step := by
    refine ⟨o.update.noise,o.update.round,?_⟩
    filter_upwards [o.update.budget] with k hk
    intro s
    convert hk s using 2
    ring

end Parents

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.Events.from_record
#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.from_birth
