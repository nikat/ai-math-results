import HeapBounds.RollRecover
import HeapBounds.FirstComplete
import HeapBounds.RollLeftPanel
import HeapBounds.RollRightPanel
import HeapBounds.RollRestPanel
import HeapBounds.RollPickedPanel
import HeapBounds.RollOpenedPanel
import HeapBounds.RollWinnerPanel
import HeapBounds.RollLoserPanel

/-! The full unnormalized moment table. Each group has seven direct
observations for the nine positive ages. Combining the terminal
observation with the next high row recovers its exact price. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


theorem all_pass : Wide.passed := by
  intro g
  cases g
  · exact Wide.left_ok
  · exact Wide.right_ok
  · exact Wide.rest_ok
  · exact Wide.picked_ok
  · exact Wide.opened_ok
  · exact Wide.winner_ok
  · exact Wide.loser_ok

theorem established : Settled outcomes factor := by
  apply Wide.settle _ all_pass
  intro g z
  simpa only [First.scale0,Int.cast_one,one_mul,Wide.guardCharge] using First.start0 g z

end
end HeapBounds.Truncation.Concrete.Count.Roll

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.established

