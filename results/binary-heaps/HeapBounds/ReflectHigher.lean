import HeapBounds.ReflectCombine
import HeapBounds.ReflectDepth

/-! Exact affine forms at heights seven and eight, expressed in terms
of prices on the size-63 states. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard
noncomputable section

theorem seven_positive (p : Phase) : 0 < (sevenScale p:ℝ) :=
  up_pos (by decide) _ (factor_pos (by decide) _ _)

theorem eight_positive (p : Phase) : 0 < (eightScale p:ℝ) :=
  up_pos (by decide) _ (up_pos (by decide) _ (factor_pos (by decide) _ _))

theorem seven_value (p : Phase) (f g : Price) :
    (seven p).value f g = sevenScale p *
    priceChange 127 p (Concrete.Level.table 7) (firstLeft 63 p f) (firstRight 63 p g) := by
  rw [seven,first_value (by decide) (ready7 p),start,
    source_ok (by decide) depth7 (table7 13),sevenScale,up]
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

theorem eight_value (p : Phase) (f g : Price) :
    (eight p).value f g = eightScale p *
    priceChange 255 p (Concrete.Level.table 8)
      (firstLeft 127 p (secondLeft p f)) (firstRight 127 p (secondRight g)) := by
  rw [eight,second_value (middle p),mid,first_value (by decide) (ready8 p),start,
    source_ok (by decide) depth8 (table8 13),eightScale,up,up]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.seven_value
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.eight_value
