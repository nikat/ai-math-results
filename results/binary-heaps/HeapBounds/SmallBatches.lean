import HeapBounds.SmallVerify

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option Elab.async false

theorem g0 : group 0 = true := by decide +kernel
theorem g1 : group 1 = true := by decide +kernel
theorem g2 : group 2 = true := by decide +kernel
theorem g3 : group 3 = true := by decide +kernel
theorem g4 : group 4 = true := by decide +kernel
theorem g5 : group 5 = true := by decide +kernel
theorem g6 : group 6 = true := by decide +kernel
theorem g7 : group 7 = true := by decide +kernel
theorem g8 : group 8 = true := by decide +kernel
theorem g9 : group 9 = true := by decide +kernel
theorem g10 : group 10 = true := by decide +kernel
theorem g11 : group 11 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
