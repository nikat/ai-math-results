import HeapBounds.ReflectLiteral

namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast
set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option Elab.async false

private def g8Mid : Form := formationWitness
private def j8Mid : Form := visitWitness

private theorem gm : mid .formation = g8Mid := by
  apply same_eq
  decide +kernel

private theorem jm : mid .firstVisit = j8Mid := by
  apply same_eq
  decide +kernel

theorem g8_check : verify (eight .formation) (eightScale .formation)
    233279382375555355815850725699039920606581791676711387515234489
    1594773882120574973700310667509627982020760242282888122226180096 g8l g8r = true := by
  rw [eight,gm]
  decide +kernel

theorem j8_check : combined (eight .firstVisit) (eightScale .firstVisit)
    2866803666453718689555944814723150636055091754470051503771
    12286961509165099879041486259069201827671234743384810717184 j8c = true := by
  rw [eight,jm]
  decide +kernel

end HeapBounds.TermCheck.PrefixData.Reflect
