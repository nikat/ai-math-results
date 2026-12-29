import HeapBounds.AdaptiveEndpoints
import HeapBounds.ReduceChecks

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The five adaptive high rows need no separate endpoint hypothesis. -/

theorem all_high : Reduce.adaptiveHigh.all Execute.change = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨h,hh⟩ := List.mem_filter.mp he
  apply change_high e h
  simp [Reduce.high,Reduce.hasLow] at hh
  exact hh.1

theorem reduced : Execute.tested = true ↔ Reduce.remaining = true :=
  Reduce.reduced all_high

theorem endpoint_prices (h : Reduce.remaining = true) : EndpointPrices :=
  Reduce.endpoint_prices all_high h

#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.all_high
#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.reduced

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
