import HeapBounds.ReducePure

/-!
# Reduced endpoint obligations

The ordinary and adaptive lists retain only words containing at least
one low call and no run of three high calls. The five nonempty high
inputs of the adaptive experiment are listed separately.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce
open TermCheck.Payload Boundary Execute
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option Elab.async false

def ordinary := ordinaryRows.all Execute.plain
def adaptive := adaptiveRows.all Execute.change
def remaining := ordinary && adaptive && mergesCheck && visitsCheck

theorem ordinary_iff : ordinaryCheck = true ↔ ordinary = true := by
  constructor
  · intro h
    exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp h e (List.mem_filter.mp he).1
  · intro h
    exact List.all_eq_true.mpr (complete baseData5 ordinary_links plain_step
      (List.all_eq_true.mp ordinary_high) (List.all_eq_true.mp h))

theorem adaptive_iff : adaptiveCheck = true ↔
    adaptiveHigh.all Execute.change = true ∧ adaptive = true := by
  constructor
  · intro h
    constructor <;> exact List.all_eq_true.mpr fun e he =>
      List.all_eq_true.mp h e (List.mem_filter.mp he).1
  · rintro ⟨hh,h⟩
    exact List.all_eq_true.mpr (complete adaptiveData5 adaptive_links adaptive_step
      (List.all_eq_true.mp (adaptive_high hh)) (List.all_eq_true.mp h))

theorem reduced (hh : adaptiveHigh.all Execute.change = true) :
    Execute.tested = true ↔ remaining = true := by
  simp only [Execute.tested,remaining,Bool.and_eq_true,ordinary_iff,adaptive_iff,hh,true_and]

theorem endpoint_prices (hh : adaptiveHigh.all Execute.change = true)
    (h : remaining = true) : EndpointPrices :=
  prices_of_checks ((reduced hh).mpr h)

end
end HeapBounds.Truncation.Concrete.Count.Reduce

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.reduced
#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.endpoint_prices
