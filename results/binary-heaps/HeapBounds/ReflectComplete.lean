import HeapBounds.ReflectPrices
import HeapBounds.ReflectBoundary
import HeapBounds.Accepted

/-! Passage to the concrete price book. Only equalities of conditional
price increments remain here. All six integer expansions apply to the
actual checked routing tables. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Concrete Boundary Guard
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem sealed6 : IsEmpty layer6.Pending := ⟨fun z => Empty.elim z⟩
theorem sealed7 : IsEmpty layer7.Pending := ⟨fun z => Empty.elim z⟩

structure PriceLinks : Prop where
  g7 : Paired layer6 sealed6 guard7
    (firstLeft 63 .formation (formationLeft charges))
    (firstRight 63 .formation (formationRight charges))
  g8 : Paired layer7 sealed7 guard8
    (firstLeft 127 .formation (secondLeft .formation (formationLeft charges)))
    (firstRight 127 .formation (secondRight (formationRight charges)))
  j7 : Paired layer6 sealed6 first7
    (firstLeft 63 .firstVisit (charges .pool).price)
    (firstRight 63 .firstVisit (charges .pool).price)
  j8 : Paired layer7 sealed7 first8
    (firstLeft 127 .firstVisit (secondLeft .firstVisit (charges .pool).price))
    (firstRight 127 .firstVisit (secondRight (charges .pool).price))

theorem visit_pair (hv : VisitClasses) :
    Paired layer5 sealed5 first6 (acceptedLeft charges) (acceptedRight charges) :=
  ⟨.of_eq (visit_prices hv).1,.of_eq (visit_prices hv).2.1⟩

theorem PriceLinks.marginals (h : PriceLinks) (hv : VisitClasses) :
    Marginals kernels charges where
  formation6 := concrete_formation6
  formation7 := six.2.1.trans ((h.g7.price (by decide) 7 .formation).trans
    (formation7 (formationLeft charges) (formationRight charges)))
  formation8 := six.2.2.1.trans ((h.g8.price (by decide) 8 .formation).trans
    (formation8 (formationLeft charges) (formationRight charges)))
  visit6 := six.2.2.2.1.trans (((visit_pair hv).price (by decide) 6 .firstVisit).trans
    (visit6 (acceptedLeft charges) (acceptedRight charges)))
  visit7 := six.2.2.2.2.1.trans ((h.j7.price (by decide) 7 .firstVisit).trans
    (visit7 (charges .pool).price))
  visit8 := six.2.2.2.2.2.trans ((h.j8.price (by decide) 8 .firstVisit).trans
    (visit8 (charges .pool).price))

theorem PriceLinks.expansions (h : PriceLinks) (hv : VisitClasses) : Expansions kernels charges :=
  (h.marginals hv).scaled

end
end HeapBounds.TermCheck.PrefixData.Reflect

#print axioms HeapBounds.TermCheck.PrefixData.Reflect.PriceLinks.expansions
