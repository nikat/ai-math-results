import HeapBounds.HighOneA
import HeapBounds.HighOneB
import HeapBounds.HighOneC
import HeapBounds.HighOneD
import HeapBounds.HighOneE
import HeapBounds.HighOneF

/-! Averages of the exact 31-key rows with the original matching weights. -/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem projection_1 : law31.eval (projection 1) = 131322738313/8920327500 := by
  change token.eval (fun t => (output t).eval (projection 1)) = _
  simp only [token,Dist.mix,Dist.point]
  rw [first0,first1,first2,first3,first4,first6,first8,first9,first18,
    first19,first24,first25,first28,first30,first31,first33,first34,first100,first101]
  norm_num [Prob.ratio,Prob.combine]

theorem price_1 : plainCost law63 [.H] = 2045000092531/181379992500 :=
  one.mpr projection_1

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.price_1
