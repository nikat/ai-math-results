import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem right_feeG : opened .right .fee = true := by decide +kernel
theorem right_regG : opened .right .reg = true := by decide +kernel
theorem right_h0G : opened .right .h0 = true := by decide +kernel
theorem right_h1G : opened .right .h1 = true := by decide +kernel
theorem right_h2G : opened .right .h2 = true := by decide +kernel
theorem right_a1G : opened .right .a1 = true := by decide +kernel
theorem right_a2G : opened .right .a2 = true := by decide +kernel

theorem right_unit : trial .right .unit = true := by decide +kernel
theorem right_fee : trial .right .fee = true := by decide +kernel
theorem right_reg : trial .right .reg = true := by decide +kernel
theorem right_h0 : trial .right .h0 = true := by decide +kernel
theorem right_h1 : trial .right .h1 = true := by decide +kernel
theorem right_h2 : trial .right .h2 = true := by decide +kernel
theorem right_t0 : trial .right .t0 = true := by decide +kernel
theorem right_t1 : trial .right .t1 = true := by decide +kernel
theorem right_t2 : trial .right .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
