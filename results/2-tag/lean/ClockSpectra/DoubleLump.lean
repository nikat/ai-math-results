import ClockSpectra.DoubleLumpParse
import ClockSpectra.PeriodTable
import ClockSpectra.PeriodClass

/-!
# The critical double pair

Mixed rows and infinite descent rule out a pulse. In every remaining
case we obtain a finite partition with translations in thirds and use
the exact finite-chart classifier.
-/
namespace ClockSpectra.DoubleLump
open Profile PeriodTable Same
variable {P : Rules}

def admissible (P : Rules) :=
  match gap? P false, gap? P true with
  | none, none => true
  | some m, some n => scan (E P initial) (D P initial (fun i => if i then n else m))
  | _,_ => false

theorem branch (h : Shape P) :
    if admissible P then Good P initial else Bad P initial := by
  have hl := parse h false
  have hr := parse h true
  unfold admissible
  cases ha : gap? P false <;> cases hb : gap? P true <;> rw [ha] at hl <;> rw [hb] at hr
  · apply split_good h.valid
    intro i
    cases i
    · exact hl
    · exact hr
  · exact mixed_bad h.valid (i:=false) hl hr
  · exact mixed_bad h.valid (i:=true) hr hl
  · rename_i m n
    apply scan_correct h.valid (a:=fun i => if i then n else m)
    intro i
    cases i
    · exact hl
    · exact hr

theorem Good.tokens (h : Good P initial) (hp : P 2=[2]) (i : Fin 3) :
    Bounded P (P i) ∧ ThirdGrade (op P true (P i)) := by
  match i with
  | 0 =>
    have ht := h false
    rw [start_eq] at ht
    exact ht
  | 1 =>
    have ht := h true
    rw [start_eq] at ht
    exact ht
  | 2 =>
    rw [hp]
    exact copies_good hp 1

def Good.classify (h : Good P initial) (hp : P 2=[2]) : Label :=
  (build3 P (fun i => (h.tokens hp i).1) (fun i => (h.tokens hp i).2)).classify

theorem Good.classify_correct (h : Good P initial) (hp : P 2=[2]) :
    HasClass P (h.classify hp) :=
  ShiftChart.classify_correct _ (fun i => (h.tokens hp i).1)

theorem approved (h : Shape P) (ha : admissible P=true) : Good P initial := by
  simpa only [ha,ite_true] using branch h

def classify (P : Rules) (h : Shape P) : Label :=
  if ha : admissible P then (approved h ha).classify h.1 else .I

theorem classify_correct (h : Shape P) : HasClass P (classify P h) := by
  unfold classify
  split
  next ha => exact (approved h ha).classify_correct h.1
  next ha =>
    have he := branch h
    rw [ite_eq_right ha] at he
    exact he.classI h.valid

def recognize (P : Rules) : Option Label :=
  if h : Shape P then some (classify P h) else none

theorem recognize_sound {c : Label} (h : recognize P = some c) : HasClass P c := by
  unfold recognize at h
  split at h
  next he => cases h;exact classify_correct he
  next => contradiction

theorem recognize_complete (hc : P 2=[2]) (ha : (P 0).count 0=0) (hx : (P 0).count 1=2)
    (hy : (P 1).count 0=2) (hb : (P 1).count 1=0) :
    ∃ c, recognize P=some c := by
  have h : Shape P := ⟨hc,ha,hx,hy,hb⟩
  exact ⟨classify P h,by rw [recognize,dite_eq_left h]⟩

end ClockSpectra.DoubleLump
