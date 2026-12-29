import HeapBounds.ReflectHigher
import HeapBounds.ReflectSixProof
import HeapBounds.ReflectSeven
import HeapBounds.ReflectEight

/-! The full six identities use the original signed guard law.
All are independent of the endpoint price implementation. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard
noncomputable section

theorem formation7 (f g : Price) :
    priceChange 127 .formation (Concrete.Level.table 7)
      (firstLeft 63 .formation f) (firstRight 63 .formation g) =
    34530470196530180319764168664467817747213466077259515989 /
    117427951109503468826977100438733910515199770624000000000 +
    g7l.value f + g7r.value g := by
  simpa only [Nat.cast_ofNat] using
    verify_ok g7_check (by decide) (seven_positive .formation) (seven_value .formation f g)

theorem formation8 (f g : Price) :
    priceChange 255 .formation (Concrete.Level.table 8)
      (firstLeft 127 .formation (secondLeft .formation f))
      (firstRight 127 .formation (secondRight g)) =
    233279382375555355815850725699039920606581791676711387515234489 /
    1594773882120574973700310667509627982020760242282888122226180096 +
    g8l.value f + g8r.value g := by
  simpa only [Nat.cast_ofNat] using
    verify_ok g8_check (by decide) (eight_positive .formation) (eight_value .formation f g)

theorem visit7 (f : Price) :
    priceChange 127 .firstVisit (Concrete.Level.table 7)
      (firstLeft 63 .firstVisit f) (firstRight 63 .firstVisit f) =
    215736218115885245786235218967700564490184682427609557 /
    460501769056876348341086668387191805941959884800000000 + j7c.value f := by
  simpa only [Nat.cast_ofNat] using
    combined_ok j7_check (by decide) (seven_positive .firstVisit) (seven_value .firstVisit f f)

theorem visit8 (f : Price) :
    priceChange 255 .firstVisit (Concrete.Level.table 8)
      (firstLeft 127 .firstVisit (secondLeft .firstVisit f))
      (firstRight 127 .firstVisit (secondRight f)) =
    2866803666453718689555944814723150636055091754470051503771 /
    12286961509165099879041486259069201827671234743384810717184 + j8c.value f := by
  simpa only [Nat.cast_ofNat] using
    combined_ok j8_check (by decide) (eight_positive .firstVisit) (eight_value .firstVisit f f)

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.formation7
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.formation8
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.visit7
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.visit8
