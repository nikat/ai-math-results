import HeapBounds.FirstSum

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option maxHeartbeats 60000000
set_option maxRecDepth 110000

theorem loser_feeG : opened .loser .fee = true := by decide +kernel
theorem loser_regG : opened .loser .reg = true := by decide +kernel
theorem loser_h0G : opened .loser .h0 = true := by decide +kernel
theorem loser_h1G : opened .loser .h1 = true := by decide +kernel
theorem loser_h2G : opened .loser .h2 = true := by decide +kernel
theorem loser_a1G : opened .loser .a1 = true := by decide +kernel
theorem loser_a2G : opened .loser .a2 = true := by decide +kernel

theorem loser_unit : trial .loser .unit = true := by decide +kernel
theorem loser_fee : trial .loser .fee = true := by decide +kernel
theorem loser_reg : trial .loser .reg = true := by decide +kernel
theorem loser_h0 : trial .loser .h0 = true := by decide +kernel
theorem loser_h1 : trial .loser .h1 = true := by decide +kernel
theorem loser_h2 : trial .loser .h2 = true := by decide +kernel
theorem loser_t0 : trial .loser .t0 = true := by decide +kernel
theorem loser_t1 : trial .loser .t1 = true := by decide +kernel
theorem loser_t2 : trial .loser .t2 = true := by decide +kernel

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
