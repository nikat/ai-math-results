import ClockSpectra.Cap3

/-! Regression tests for the public decision interface. -/
namespace ClockSpectra.Decision
open Pump

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

example : recognize (table ([0],[0,1,2],[1,2])) = some .IV := by decide +kernel
example : recognize (table ([0],[0,2,1],[2,1])) = some .I := by decide +kernel
example : recognize (table ([1,1,2],[0,0],[2])) = some .II := by decide +kernel
example : recognize (table ([0,1],[2],[1,0,0,1])) = some .II := by decide +kernel

/-- Unequal split rows with equal directed gaps in the original ordering. -/
theorem affine_example :
    recognize (table ([0,1,2],[0,1,2,2],[2])) = some .IV := by decide +kernel

/-- The nonaffine inverse branch. Its period does not divide twice
the difference of the two row lengths. -/
theorem inverse_example :
    recognize (table ([0,2,2,1,2],[1,2,2,2,2,0],[2])) = some .II := by decide +kernel

end ClockSpectra.Decision
