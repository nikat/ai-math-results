import HeapBounds.LowCorrection
import HeapBounds.LowRowsA
import HeapBounds.LowRowsB
import HeapBounds.LowRowsC
import HeapBounds.LowRowsD
import HeapBounds.LowRowsE
import HeapBounds.LowRowsF
import HeapBounds.LowRowsLast

/-!
# The ordinary low price at the 63-key boundary

The two contributions are the price averaged over every original token
and the adjustment for the small fraction reassigned to guarded pairs.
-/
namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
set_option Elab.async false

theorem twin_mean : law31.eval twin = 13453047015197/1685941897500 := by
  change token.eval (fun t => (output t).eval twin) = _
  simp only [token,Dist.mix,Dist.point]
  rw [row0,row1,row2,row3,row4,row6,row8,row9,row18,
    row19,row24,row25,row28,row30,row31,row33,row34,row100,row101]
  norm_num [Prob.ratio,Prob.combine]

theorem price_1 : plainCost law63 [.L] = 820662082212017/102842455747500 := by
  rw [balance,twin_mean,exact_correction]
  norm_num

end
end HeapBounds.Truncation.Concrete.Count.Low

#print axioms HeapBounds.Truncation.Concrete.Count.Low.price_1
