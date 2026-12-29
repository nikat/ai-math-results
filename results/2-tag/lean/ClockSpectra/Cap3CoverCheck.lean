import ClockSpectra.Cap3CoverBase

/-! Check the 27 × 9 × 39 tables with two distinguished lengths. -/
namespace ClockSpectra.Decision.Cap3

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 5000 in
theorem checked : (blocks 3).all row = true := by decide +kernel

end ClockSpectra.Decision.Cap3
