import HeapBounds.SortingCarry
import HeapBounds.Selection
import HeapBounds.ScoreClasses

/-! Construct the four lower inventory updates and the formation
adjustment from observable prices on the same 31-key population. -/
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

def event (a : layer5.S → Bool) (i : Join.Input) :=
  (Join.applyJoin i).out.probability a

theorem event_mean (a : layer5.S → Bool) :
    Join.inputs.eval (event a) = law63.probability a := rfl

structure Events [LinearOrder State] (p : Parents) (P : Pools) where
  x : p.Observation (event scoreX) P.X
  y : p.Observation (event highPrefix) P.Y
  z : p.Observation (event scoreZ) P.Z
  t : p.Observation (event unreserved) P.T

variable [LinearOrder State] {p : Parents} {P : Pools}

def Events.steps (obs : p.Events P) (h : p.Correct) (b : Selection.Batches P) :
    Score.Steps P :=
  b.steps
    (obs.x.adjust h (by rw [event_mean,scoreX_probability]; exact Score.forecastX))
    (obs.y.adjust h (by change Forecast _ (law63.probability highPrefix); erw [inventory_t_y.2]; exact Probe.forecastY))
    (obs.z.adjust h (by rw [event_mean,scoreZ_probability]; exact Score.forecastZ))
    (obs.t.adjust h (by change Forecast _ (law63.probability unreserved); erw [inventory_t_y.1]; exact Probe.forecastT))

def joinCharge (i : Join.Input) := 1 + (Join.applyJoin i).fee

omit [LinearOrder State] in
theorem charges : 2 * ThirtyOne.build + Join.inputs.eval joinCharge = b63 := by
  have e : Join.inputs.eval joinCharge = Join.stage.fee := by
    change Join.inputs.eval (fun i => 1 + (Join.applyJoin i).fee) =
      Join.inputs.eval (fun i => (Join.applyJoin i).fee) + (1 : ℕ)
    rw [Dist.add,Dist.const,Nat.cast_one,add_comm]
  rw [e,Join.stage_fee,← ThirtyOne.exact63,ThirtyOne.formation]
  ring

/-- The earlier formation charge is measured per 31-key group. Its
realized value enters the predictable part of the 63-key calculation. -/
def formation {prev added : Count} (h : p.Correct) (a : Forecast prev ThirtyOne.build)
    (o : p.Observation joinCharge added) :
    Score.Adjusted (fun k s => 2 * prev k s + added k s) predicted63 where
  offset k s := 2 * prev k s + p.principal joinCharge k s - predicted63 k s
  small := by
    have z := ((a.scale 2).add (p.forecast_principal h joinCharge)).sub forecast63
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

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.Events.steps
#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.formation
