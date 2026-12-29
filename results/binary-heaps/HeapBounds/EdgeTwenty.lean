import HeapBounds.FaceContract
import HeapBounds.DirectedValid
import HeapBounds.FreeCheck

/-! The last twenty price checks and their projection to the common list. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData Unique.Short
noncomputable section
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
set_option Elab.async false

def openTable : Source → Joint
  | .directed => Directed.table
  | s => Face.table s

theorem open_ok (items : Face.ItemsOk) (s : Source)
    (ho : s ≠ .oriented) (hs : s ≠ .safe) (h : unexposed s = false) :
    Valid s (openTable s) := by
  cases s <;> first | contradiction | exact Directed.valid |
    exact Face.valid items ScoreRoll.exact _ rfl

theorem scanned :
    (independent.filter fun e => !unexposed e.source).all (check openTable) = true := by
  decide +kernel

theorem priced (items : Face.ItemsOk) : independent.all Unique.test = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  cases h : unexposed e.source with
  | true => exact Free.correct e he h
  | false =>
    obtain ⟨ho,hs⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    have u := List.all_eq_true.mp scanned e (List.mem_filter.mpr ⟨he,by simp [h]⟩)
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at u
    obtain ⟨⟨b,ha⟩,q⟩ := u
    obtain ⟨hk,hn,hw⟩ := of_decide_eq_true b
    have a := fraction_ok (open_ok items e.source ho hs h) ho hs _ _ hn hk ha
    obtain ⟨p,m⟩ := equal_price q a
    rw [← Plain.letters,← hw,Unique.word_of_bits] at m
    exact Reduce.agree_of_price _ _ p m

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
