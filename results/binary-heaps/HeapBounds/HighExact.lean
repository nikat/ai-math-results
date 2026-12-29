import HeapBounds.HighOne
import HeapBounds.HighTwo
import HeapBounds.HighSteady

/-!
# Exact ordinary prices for every high-only word

The coefficients are derived by checking all 19 formation tokens twice.
The unchanged state after a high call supplies all further lengths.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
set_option Elab.async false

theorem all_high (n : ℕ) :
    plainCost law63 (word (n+1)) =
      2045000092531/181379992500 + n*(6529956088/1088279955) := by
  have e := Steady.average law63 [] n
  rw [List.append_nil,price_1,price_2] at e
  rw [e]
  ring

theorem price_3 : plainCost law63 [.H,.H,.H] = 258468497257/11104897500 := by
  refine (all_high 2).trans ?_
  norm_num

theorem price_4 : plainCost law63 [.H,.H,.H,.H] = 1769992712177/60459997500 := by
  refine (all_high 3).trans ?_
  norm_num

theorem price_5 : plainCost law63 [.H,.H,.H,.H,.H] = 19194912453593/544139977500 := by
  refine (all_high 4).trans ?_
  norm_num

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.all_high
#print axioms HeapBounds.Truncation.Concrete.Count.High.price_5
