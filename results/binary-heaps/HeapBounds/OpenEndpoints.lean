import HeapBounds.OpenGeneral
import HeapBounds.AdaptiveEndpoints

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-!
# Exact adaptive calls with one low

The reflective check uses only the closed formulas above. Its success establishes
both original endpoint equalities and removes the rows from the finite obligation.
-/

open High TermCheck.Payload

def before : Routing.Word → ℕ
  | true :: w => before w + 1
  | _ => 0

def after : Routing.Word → ℕ
  | [] => 0
  | true :: w => after w
  | false :: w => w.length

theorem decode (w : Routing.Word) (h : w.count false = 1) :
    Concrete.letters w = line (before w) (after w) := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · have e : false ∉ w := by
        rw [← List.count_eq_zero]
        simpa using h
      change Guard.Letter.L :: Concrete.letters w = Guard.Letter.L :: word w.length
      rw [Adaptive.pure _ e]
    · have e : w.count false = 1 := by simpa using h
      change Guard.Letter.H :: Concrete.letters w = line (before w + 1) (after w)
      rw [ih e]
      simp [line,word,List.replicate_succ]

def alt (m : ℕ) : ℕ → Part
  | 0 => ratio (5178211138783869043+7179929874893435625*m) 1102719771044600625 (by decide)
  | k+1 => ratio (13970929608097036543+7179929874893435625*m+6634211046858900000*k)
      1102719771044600625 (by decide)

def ref (m : ℕ) : ℕ → Part
  | 0 => ratio (72258039432378217+72309493183252500*m) 12051582197208750 (by decide)
  | k+1 => ratio (169667510552657592+72309493183252500*m+72343489759502500*k)
      12051582197208750 (by decide)

theorem alt_eq (m k : ℕ) :
    (alt m k).val = plainCost (thirtyOne.initial first5 true) (line m k) := by
  cases k with
  | zero => rw [alt,ratio_val,end_guard]; push_cast; rfl
  | succ k => rw [alt,ratio_val,long_guard]; push_cast; rfl

theorem ref_eq (m k : ℕ) :
    (ref m k).val = plainCost (thirtyOne.initial first5 false) (line m k) := by
  cases k with
  | zero => rw [ref,ratio_val,end_control]; push_cast; rfl
  | succ k => rw [ref,ratio_val,long_control]; push_cast; rfl

def test (e : Call) : Bool :=
  if e.word.count false = 1 then
    Execute.agree (alt (before e.word) (after e.word)) e.first &&
    Execute.agree (ref (before e.word) (after e.word)) e.control
  else true

theorem passed : adaptiveData5.all test = true := by decide +kernel

theorem single (e : Call) (he : e ∈ adaptiveData5) (hh : e.word.count false = 1) :
    plainCost (thirtyOne.initial first5 true) (Concrete.letters e.word) = e.first.real ∧
    plainCost (thirtyOne.initial first5 false) (Concrete.letters e.word) = e.control.real := by
  have h := List.all_eq_true.mp passed e he
  simp only [test,hh,ite_true,Bool.and_eq_true] at h
  rw [decode _ hh]
  exact ⟨Execute.match_value ⟨_,alt_eq _ _⟩ _ h.1,Execute.match_value ⟨_,ref_eq _ _⟩ _ h.2⟩

theorem change_single (e : Call) (he : e ∈ adaptiveData5) (hh : e.word.count false = 1) :
    Execute.change e = true := by
  have ne : e.word ≠ [] := by intro e'; simp [e'] at hh
  have h := List.all_eq_true.mp passed e he
  simp only [test,hh,ite_true,Bool.and_eq_true] at h
  have p₁ : 0 < e.first.den := (of_decide_eq_true h.1).1
  have p₂ : 0 < e.control.den := (of_decide_eq_true h.2).1
  obtain ⟨a,b⟩ := single e he hh
  rw [Execute.change,ite_eq_right ne,Bool.and_eq_true]
  exact ⟨agree_of_value _ _ p₁ a,agree_of_value _ _ p₂ b⟩

theorem remaining (h : ∀ e ∈ adaptiveData5, 2 ≤ e.word.count false → Execute.change e = true) :
    Execute.adaptiveCheck = true := by
  apply Adaptive.remaining
  intro e he hh
  have hn : e.word.count false ≠ 0 := fun e' => List.count_eq_zero.mp e' hh
  by_cases ht : e.word.count false = 1
  · exact change_single e he ht
  · exact h e he (by omega)

#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.Open.single
#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.Open.remaining

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
