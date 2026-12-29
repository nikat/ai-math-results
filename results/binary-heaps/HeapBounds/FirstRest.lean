import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem rest_feeG : opened .rest .fee = true := by decide +kernel
theorem rest_regG : opened .rest .reg = true := by decide +kernel
theorem rest_h0G : opened .rest .h0 = true := by decide +kernel
theorem rest_h1G : opened .rest .h1 = true := by decide +kernel
theorem rest_h2G : opened .rest .h2 = true := by decide +kernel
theorem rest_a1G : opened .rest .a1 = true := by decide +kernel
theorem rest_a2G : opened .rest .a2 = true := by decide +kernel

theorem rest_unit : trial .rest .unit = true := by decide +kernel
theorem rest_fee : trial .rest .fee = true := by decide +kernel
theorem rest_reg : trial .rest .reg = true := by decide +kernel
theorem rest_h0 : trial .rest .h0 = true := by decide +kernel
theorem rest_h1 : trial .rest .h1 = true := by decide +kernel
theorem rest_h2 : trial .rest .h2 = true := by decide +kernel
theorem rest_t0 : trial .rest .t0 = true := by decide +kernel
theorem rest_t1 : trial .rest .t1 = true := by decide +kernel
theorem rest_t2 : trial .rest .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
