import HeapBounds.ReduceShort
import HeapBounds.LowExact

/-! Validation of every short reference, including the adaptive row
whose second high reference is absent. The single ordinary low row
has already been evaluated independently. -/
namespace HeapBounds.Truncation.Concrete.Count.Reduce.Short
open TermCheck.Payload Routing Boundary Execute
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option Elab.async false

def ordinaryRows := baseData5.filter (fun e => terminal false e && e.word != [false])
def adaptiveRows := adaptiveData5.filter (terminal true)
def ordinary := ordinaryRows.all plain
def adaptive := adaptiveRows.all Execute.change
def remaining := ordinary && adaptive && mergesCheck && visitsCheck

theorem ordinary_links : baseData5.all (checkRow false baseData5) = true := by decide +kernel
theorem adaptive_links : adaptiveData5.all (checkRow true adaptiveData5) = true := by decide +kernel

theorem row_counts : ordinaryRows.length = 20 ∧ adaptiveRows.length = 21 ∧
    (adaptiveRows.filter fun e => !simple e.word).map Call.word = [extra] := by
  decide +kernel

theorem low_complete : (baseData5.filter (fun e => e.word == [false])).all plain = true := by
  have h : baseData5.filter (fun e => e.word == [false]) =
      [⟨[false],2381773679155997133789747330463928,⟨820662082212017,102842455747500⟩,⟨0,1⟩⟩] := by rfl
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  apply agree_of_price _ _ (by decide)
  refine Low.price_1.trans ?_
  norm_num [Slice.real]

theorem base_terminal (h : ordinary = true) :
    ∀ e ∈ baseData5.filter (terminal false), plain e = true := by
  intro e he
  obtain ⟨m,s⟩ := List.mem_filter.mp he
  by_cases hl : e.word = [false]
  · exact List.all_eq_true.mp low_complete e (List.mem_filter.mpr ⟨m,by simp [hl]⟩)
  · exact List.all_eq_true.mp h e (List.mem_filter.mpr ⟨m,by simp [s,hl]⟩)

end
end HeapBounds.Truncation.Concrete.Count.Reduce.Short

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.Short.ordinary_links
#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.Short.adaptive_links
