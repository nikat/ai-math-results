import HeapBounds.OpenEndpoints
import HeapBounds.AdaptiveReduced
import HeapBounds.ReduceShortProof

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The remaining adaptive terminal obligations all involve at least two low calls. -/

open TermCheck.Payload

def rows := Reduce.Short.adaptiveRows.filter fun e => 2 ≤ e.word.count false

theorem count : rows.length = 18 := by decide +kernel

theorem filter_iff (t : List Call) (ht : t ⊆ adaptiveData5) :
    t.all Execute.change = true ↔
      (t.filter (fun e => 2 ≤ e.word.count false)).all Execute.change = true := by
  constructor
  · intro h
    exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp h e (List.mem_filter.mp he).1
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    by_cases hz : e.word.count false = 0
    · exact change_high e (ht he) (List.count_eq_zero.mp hz)
    by_cases ho : e.word.count false = 1
    · exact change_single e (ht he) ho
    · exact List.all_eq_true.mp h e (List.mem_filter.mpr ⟨he,decide_eq_true (by omega)⟩)

theorem reduced (h : Reduce.Short.One) : Execute.adaptiveCheck = true ↔
    rows.all Execute.change = true := by
  rw [Reduce.Short.alt_iff h (Reduce.Short.twice h) all_high]
  exact filter_iff _ (fun _ he => (List.mem_filter.mp he).1)

#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.Open.reduced

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
