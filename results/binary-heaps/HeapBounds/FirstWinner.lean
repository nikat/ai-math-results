import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem winner_feeG : opened .winner .fee = true := by decide +kernel
theorem winner_regG : opened .winner .reg = true := by decide +kernel
theorem winner_h0G : opened .winner .h0 = true := by decide +kernel
theorem winner_h1G : opened .winner .h1 = true := by decide +kernel
theorem winner_h2G : opened .winner .h2 = true := by decide +kernel
theorem winner_a1G : opened .winner .a1 = true := by decide +kernel
theorem winner_a2G : opened .winner .a2 = true := by decide +kernel

theorem winner_unit : trial .winner .unit = true := by decide +kernel
theorem winner_fee : trial .winner .fee = true := by decide +kernel
theorem winner_reg : trial .winner .reg = true := by decide +kernel
theorem winner_h0 : trial .winner .h0 = true := by decide +kernel
theorem winner_h1 : trial .winner .h1 = true := by decide +kernel
theorem winner_h2 : trial .winner .h2 = true := by decide +kernel
theorem winner_t0 : trial .winner .t0 = true := by decide +kernel
theorem winner_t1 : trial .winner .t1 = true := by decide +kernel
theorem winner_t2 : trial .winner .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
