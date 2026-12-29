import HeapBounds.HighTwoA
import HeapBounds.HighTwoB
import HeapBounds.HighTwoC
import HeapBounds.HighTwoD
import HeapBounds.HighTwoE
import HeapBounds.HighTwoF

/-! Averages of the exact 31-key rows with the original matching weights. -/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem projection_2 : law31.eval (projection 2) = 206795620813/8920327500 := by
  change token.eval (fun t => (output t).eval (projection 2)) = _
  simp only [token,Dist.mix,Dist.point]
  rw [second0,second1,second2,second3,second4,second6,second8,second9,second18,
    second19,second24,second25,second28,second30,second31,second33,second34,second100,second101]
  norm_num [Prob.ratio,Prob.combine]

theorem price_2 : plainCost law63 [.H,.H] = 9399978321593/544139977500 :=
  two.mpr projection_2

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.price_2
