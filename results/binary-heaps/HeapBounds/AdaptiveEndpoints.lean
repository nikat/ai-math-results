import HeapBounds.AdaptiveHigh

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open High TermCheck.Payload

def alt (n : ℕ) : Part :=
  ratio (51691120333492862+37989046957108125*n) 5834496143093125 (by decide)

def ref (n : ℕ) : Part :=
  ratio (60939882083071+39578266657500*n) 6596377776250 (by decide)

theorem alt_eq (n : ℕ) :
    (alt n).val = plainCost (thirtyOne.initial first5 true) (word (n+1)) := by
  rw [alt,ratio_val,high_adaptive]
  push_cast
  rfl

theorem ref_eq (n : ℕ) :
    (ref n).val = plainCost (thirtyOne.initial first5 false) (word (n+1)) := by
  rw [ref,ratio_val,high_control]
  push_cast
  rfl

def test (e : Call) : Bool :=
  if e.word = [] ∨ false ∈ e.word then true else
    Execute.agree (alt (e.word.length - 1)) e.first &&
    Execute.agree (ref (e.word.length - 1)) e.control

theorem passed : adaptiveData5.all test = true := by decide +kernel

theorem pure (w : Routing.Word) (h : false ∉ w) : Concrete.letters w = word w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp at h
    have hn : false ∉ w := by simpa using h
    change Guard.Letter.H :: Concrete.letters w = word (w.length + 1)
    rw [ih hn]
    exact List.replicate_succ.symm

theorem at_high (e : Call) (he : e ∈ adaptiveData5) (ne : e.word ≠ []) (hh : false ∉ e.word) :
    plainCost (thirtyOne.initial first5 true) (Concrete.letters e.word) = e.first.real ∧
    plainCost (thirtyOne.initial first5 false) (Concrete.letters e.word) = e.control.real := by
  have hn : e.word.length - 1 + 1 = e.word.length := by
    have := List.length_pos_iff.mpr ne
    omega
  have h := List.all_eq_true.mp passed e he
  simp only [test,ne,hh,or_self,ite_false,Bool.and_eq_true] at h
  rw [pure _ hh,← hn]
  exact ⟨Execute.match_value ⟨_,alt_eq _⟩ _ h.1,Execute.match_value ⟨_,ref_eq _⟩ _ h.2⟩

theorem agree_of_value {x : ℝ} (v : Value x) (q : Slice) (hq : 0 < q.den) (h : x = q.real) :
    Execute.agree v.part q = true := by
  have e := v.valid.trans h
  rw [Part.val,Slice.real,div_eq_div_iff
    (by exact_mod_cast v.part.pos.ne') (by exact_mod_cast hq.ne')] at e
  exact decide_eq_true ⟨hq,by exact_mod_cast e⟩

theorem change_high (e : Call) (he : e ∈ adaptiveData5) (hh : false ∉ e.word) :
    Execute.change e = true := by
  by_cases ne : e.word = []
  · rw [Execute.change,ite_eq_left ne]
  have h := List.all_eq_true.mp passed e he
  simp only [test,ne,hh,or_self,ite_false,Bool.and_eq_true] at h
  have p₁ : 0 < e.first.den := (of_decide_eq_true h.1).1
  have p₂ : 0 < e.control.den := (of_decide_eq_true h.2).1
  obtain ⟨a,b⟩ := at_high e he ne hh
  rw [Execute.change,ite_eq_right ne,Bool.and_eq_true]
  exact ⟨agree_of_value _ _ p₁ a,agree_of_value _ _ p₂ b⟩

theorem remaining (h : ∀ e ∈ adaptiveData5, false ∈ e.word → Execute.change e = true) :
    Execute.adaptiveCheck = true := by
  apply List.all_eq_true.mpr
  intro e he
  by_cases hh : false ∈ e.word
  · exact h e he hh
  · exact change_high e he hh

#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.at_high
#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.remaining

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
