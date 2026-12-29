import HeapBounds.SmallOwed
import HeapBounds.SmallRows

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! All 240 states and all sixteen scaled observations. -/

set_option maxHeartbeats 40000000
set_option maxRecDepth 75000

theorem repaid : (List.range 240).all bills = true := by decide +kernel

theorem correct (i : ℕ) (h : i < 240) (z : Pay) :
    (data i z : ℝ) = scale * pay z (unrank i) := by
  obtain ⟨n,i1,i2,a1,a2⟩ := of_decide_eq_true (show bills i = true from
    List.all_eq_true.mp repaid _ (List.mem_range.mpr h))
  cases z
  all_goals try exact checked (tested i h) _ (by decide)
  · exact average_ok tested i .normal (by decide) .on n
  · exact average_ok tested i .inc1 (by decide) .oi1 i1
  · exact average_ok tested i .inc2 (by decide) .oi2 i2
  · exact average_ok tested i .adj1 (by decide) .oa1 a1
  · exact average_ok tested i .adj2 (by decide) .oa2 a2

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.Small.correct

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
