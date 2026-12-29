import HeapBounds.ReflectStep

namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast
set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option Elab.async false

theorem depth7 : (report level7 13).all (fun e => decide (e.1.length ≤ 8)) = true := by
  decide +kernel

theorem depth8 : (report level8 13).all (fun e => decide (e.1.length ≤ 8)) = true := by
  decide +kernel

theorem ready7 (p : Guard.Phase) : enough 10 (start 127 level7 p) = true := by
  cases p <;> decide +kernel

theorem ready8 (p : Guard.Phase) : enough 10 (start 255 level8 p) = true := by
  cases p <;> decide +kernel

theorem middle (p : Guard.Phase) : enough 12 (mid p) = true := by
  cases p <;> decide +kernel

end HeapBounds.TermCheck.PrefixData.Reflect
