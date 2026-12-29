import HeapBounds.FirstLeft
import HeapBounds.FirstRight
import HeapBounds.FirstRest
import HeapBounds.FirstPicked
import HeapBounds.FirstOpened
import HeapBounds.FirstWinner
import HeapBounds.FirstLoser

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Initial observations for the seven starting measures. -/
open Serial.Hist (Group rows eval)

theorem age0 (g : Group) (z : Serial.Tag) :
    (value0 g z : ℝ) = scale0 * eval (Serial.value z) (rows g) := by
  apply agree_ok (amountV z)
  change trial g z = true
  cases g <;> cases z
  · exact left_unit
  · exact left_fee
  · exact left_reg
  · exact left_h0
  · exact left_h1
  · exact left_h2
  · exact left_t0
  · exact left_t1
  · exact left_t2
  · exact right_unit
  · exact right_fee
  · exact right_reg
  · exact right_h0
  · exact right_h1
  · exact right_h2
  · exact right_t0
  · exact right_t1
  · exact right_t2
  · exact rest_unit
  · exact rest_fee
  · exact rest_reg
  · exact rest_h0
  · exact rest_h1
  · exact rest_h2
  · exact rest_t0
  · exact rest_t1
  · exact rest_t2
  · exact picked_unit
  · exact picked_fee
  · exact picked_reg
  · exact picked_h0
  · exact picked_h1
  · exact picked_h2
  · exact picked_t0
  · exact picked_t1
  · exact picked_t2
  · exact opened_unit
  · exact opened_fee
  · exact opened_reg
  · exact opened_h0
  · exact opened_h1
  · exact opened_h2
  · exact opened_t0
  · exact opened_t1
  · exact opened_t2
  · exact winner_unit
  · exact winner_fee
  · exact winner_reg
  · exact winner_h0
  · exact winner_h1
  · exact winner_h2
  · exact winner_t0
  · exact winner_t1
  · exact winner_t2
  · exact loser_unit
  · exact loser_fee
  · exact loser_reg
  · exact loser_h0
  · exact loser_h1
  · exact loser_h2
  · exact loser_t0
  · exact loser_t1
  · exact loser_t2

theorem start0 (g : Group) (z : Field) :
    (gate0 g z : ℝ) = scale0 * eval (guardOnly (observe z) 0) (rows g) := by
  apply agree_ok (gateV z)
  change opened g z = true
  cases g <;> cases z
  · exact left_feeG
  · exact left_regG
  · exact left_h0G
  · exact left_h1G
  · exact left_h2G
  · exact left_a1G
  · exact left_a2G
  · exact right_feeG
  · exact right_regG
  · exact right_h0G
  · exact right_h1G
  · exact right_h2G
  · exact right_a1G
  · exact right_a2G
  · exact rest_feeG
  · exact rest_regG
  · exact rest_h0G
  · exact rest_h1G
  · exact rest_h2G
  · exact rest_a1G
  · exact rest_a2G
  · exact picked_feeG
  · exact picked_regG
  · exact picked_h0G
  · exact picked_h1G
  · exact picked_h2G
  · exact picked_a1G
  · exact picked_a2G
  · exact opened_feeG
  · exact opened_regG
  · exact opened_h0G
  · exact opened_h1G
  · exact opened_h2G
  · exact opened_a1G
  · exact opened_a2G
  · exact winner_feeG
  · exact winner_regG
  · exact winner_h0G
  · exact winner_h1G
  · exact winner_h2G
  · exact winner_a1G
  · exact winner_a2G
  · exact loser_feeG
  · exact loser_regG
  · exact loser_h0G
  · exact loser_h1G
  · exact loser_h2G
  · exact loser_a1G
  · exact loser_a2G

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.First.age0
#print axioms HeapBounds.Truncation.Concrete.Count.Roll.First.start0

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
