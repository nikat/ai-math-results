import HeapBounds.FreeParts

/-! The thirty endpoint tests from the three unexposed sources. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


open TermCheck.Payload Unique.Short

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 60000 in
theorem tested :
    (independent.filter (fun t => unexposed t.source)).all (check table) = true := by
  decide +kernel

theorem correct (e : Unique.Demand) (he : e ∈ independent) (h : unexposed e.source = true) :
    Unique.test e = true := by
  obtain ⟨ho,hs⟩ := of_decide_eq_true (List.mem_filter.mp he).2
  have u := List.all_eq_true.mp tested e (List.mem_filter.mpr ⟨he,h⟩)
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at u
  obtain ⟨⟨b,ha⟩,q⟩ := u
  obtain ⟨hk,hn,hw⟩ := of_decide_eq_true b
  have a := fraction_ok (valid e.source h) ho hs _ _ hn hk ha
  obtain ⟨p,m⟩ := equal_price q a
  rw [← Plain.letters,← hw,Unique.word_of_bits] at m
  exact Reduce.agree_of_price _ _ p m

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free.correct
