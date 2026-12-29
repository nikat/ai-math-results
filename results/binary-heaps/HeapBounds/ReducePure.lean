import HeapBounds.ReduceDerive
import HeapBounds.CloseTwin

/-!
# Unconditional ordinary prices for the rows with no low call

The empty call is the completion cost. The five other entries are the
values certified by the high continuation calculation.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce
open TermCheck.Payload Boundary Execute
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem ordinary_high : (baseData5.filter high).all plain = true := by
  have h : baseData5.filter high = [
    ⟨[], 1508753032991807861339943266084254, ⟨6066896, 3075975⟩, ⟨0, 1⟩⟩,
    ⟨[true], 14231665274660886596266088525863, ⟨2045000092531, 181379992500⟩, ⟨0, 1⟩⟩,
    ⟨[true, true], 163246390335474405940048543586, ⟨9399978321593, 544139977500⟩, ⟨0, 1⟩⟩,
    ⟨[true, true, true], 1095943825593424700329828927, ⟨258468497257, 11104897500⟩, ⟨0, 1⟩⟩,
    ⟨[true, true, true, true], 4324740553908803848652774, ⟨1769992712177, 60459997500⟩, ⟨0, 1⟩⟩,
    ⟨[true, true, true, true, true], 9990361041111635348104, ⟨19194912453593, 544139977500⟩, ⟨0, 1⟩⟩] := by rfl
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply agree_of_price _ _ (by decide)
    refine Closing.ordinary_empty.trans ?_
    norm_num [Slice.real]
  · apply agree_of_price _ _ (by decide)
    refine High.price_1.trans ?_
    norm_num [Slice.real]
  · apply agree_of_price _ _ (by decide)
    refine High.price_2.trans ?_
    norm_num [Slice.real]
  · apply agree_of_price _ _ (by decide)
    refine High.price_3.trans ?_
    norm_num [Slice.real]
  · apply agree_of_price _ _ (by decide)
    refine High.price_4.trans ?_
    norm_num [Slice.real]
  · apply agree_of_price _ _ (by decide)
    refine High.price_5.trans ?_
    norm_num [Slice.real]

def adaptiveHigh := adaptiveData5.filter fun e => high e && !e.word.isEmpty

theorem high_count : adaptiveHigh.length = 5 := by decide +kernel

theorem adaptive_high (h : adaptiveHigh.all Execute.change = true) :
    (adaptiveData5.filter high).all Execute.change = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨ht,hh⟩ := List.mem_filter.mp he
  by_cases hw : e.word = []
  · simp [Execute.change,hw]
  · exact List.all_eq_true.mp h e (List.mem_filter.mpr ⟨ht,by simp [hh,hw]⟩)

end
end HeapBounds.Truncation.Concrete.Count.Reduce

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.ordinary_high
