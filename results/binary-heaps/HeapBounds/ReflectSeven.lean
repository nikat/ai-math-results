import HeapBounds.ReflectStep

namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast
set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option Elab.async false

theorem g7_check : verify (seven .formation) (sevenScale .formation)
    34530470196530180319764168664467817747213466077259515989
    117427951109503468826977100438733910515199770624000000000 g7l g7r = true := by
  decide +kernel

theorem j7_check : combined (seven .firstVisit) (sevenScale .firstVisit)
    215736218115885245786235218967700564490184682427609557
    460501769056876348341086668387191805941959884800000000 j7c = true := by
  decide +kernel

end HeapBounds.TermCheck.PrefixData.Reflect
