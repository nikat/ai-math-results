import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem picked_feeG : opened .picked .fee = true := by decide +kernel
theorem picked_regG : opened .picked .reg = true := by decide +kernel
theorem picked_h0G : opened .picked .h0 = true := by decide +kernel
theorem picked_h1G : opened .picked .h1 = true := by decide +kernel
theorem picked_h2G : opened .picked .h2 = true := by decide +kernel
theorem picked_a1G : opened .picked .a1 = true := by decide +kernel
theorem picked_a2G : opened .picked .a2 = true := by decide +kernel

theorem picked_unit : trial .picked .unit = true := by decide +kernel
theorem picked_fee : trial .picked .fee = true := by decide +kernel
theorem picked_reg : trial .picked .reg = true := by decide +kernel
theorem picked_h0 : trial .picked .h0 = true := by decide +kernel
theorem picked_h1 : trial .picked .h1 = true := by decide +kernel
theorem picked_h2 : trial .picked .h2 = true := by decide +kernel
theorem picked_t0 : trial .picked .t0 = true := by decide +kernel
theorem picked_t1 : trial .picked .t1 = true := by decide +kernel
theorem picked_t2 : trial .picked .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
