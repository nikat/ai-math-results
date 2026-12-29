import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem left_feeG : opened .left .fee = true := by decide +kernel
theorem left_regG : opened .left .reg = true := by decide +kernel
theorem left_h0G : opened .left .h0 = true := by decide +kernel
theorem left_h1G : opened .left .h1 = true := by decide +kernel
theorem left_h2G : opened .left .h2 = true := by decide +kernel
theorem left_a1G : opened .left .a1 = true := by decide +kernel
theorem left_a2G : opened .left .a2 = true := by decide +kernel

theorem left_unit : trial .left .unit = true := by decide +kernel
theorem left_fee : trial .left .fee = true := by decide +kernel
theorem left_reg : trial .left .reg = true := by decide +kernel
theorem left_h0 : trial .left .h0 = true := by decide +kernel
theorem left_h1 : trial .left .h1 = true := by decide +kernel
theorem left_h2 : trial .left .h2 = true := by decide +kernel
theorem left_t0 : trial .left .t0 = true := by decide +kernel
theorem left_t1 : trial .left .t1 = true := by decide +kernel
theorem left_t2 : trial .left .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
