import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem opened_feeG : opened .opened .fee = true := by decide +kernel
theorem opened_regG : opened .opened .reg = true := by decide +kernel
theorem opened_h0G : opened .opened .h0 = true := by decide +kernel
theorem opened_h1G : opened .opened .h1 = true := by decide +kernel
theorem opened_h2G : opened .opened .h2 = true := by decide +kernel
theorem opened_a1G : opened .opened .a1 = true := by decide +kernel
theorem opened_a2G : opened .opened .a2 = true := by decide +kernel

theorem opened_unit : trial .opened .unit = true := by decide +kernel
theorem opened_fee : trial .opened .fee = true := by decide +kernel
theorem opened_reg : trial .opened .reg = true := by decide +kernel
theorem opened_h0 : trial .opened .h0 = true := by decide +kernel
theorem opened_h1 : trial .opened .h1 = true := by decide +kernel
theorem opened_h2 : trial .opened .h2 = true := by decide +kernel
theorem opened_t0 : trial .opened .t0 = true := by decide +kernel
theorem opened_t1 : trial .opened .t1 = true := by decide +kernel
theorem opened_t2 : trial .opened .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
