import ClockSpectra.Eraser
import ClockSpectra.ClosedSingleton
import ClockSpectra.NoneraseClosed
import ClockSpectra.Prune
import ClockSpectra.Singleton
import ClockSpectra.Trace
import ClockSpectra.MaskInput

/-! Executable recognition stages, each with its own exactness proof. -/
namespace ClockSpectra.Decision
open Profile
structure Stage where
  run : Rules → Option Label
  sound : ∀ {P c}, run P = some c → HasClass P c

variable {P : Rules}
def Stage.thenTry (a b : Stage) : Stage where
  run P := match a.run P with
    | some c => some c
    | none => b.run P
  sound := by
    intro P c h
    split at h
    next d e => cases h; exact a.sound e
    next => exact b.sound h

@[simp] theorem thenTry_none (a b : Stage) :
    (a.thenTry b).run P = none ↔ a.run P = none ∧ b.run P = none := by
  cases h : a.run P <;> simp [Stage.thenTry,h]

def Stage.renamed (a : Stage) : Stage where
  run P := NonErase.axes.findSome? fun t => a.run (NonErase.normalize P t)
  sound := by
    intro P c h
    obtain ⟨_,t,_,_,he,_⟩ := List.findSome?_eq_some_iff.mp h
    exact NonErase.normalize_back (t := t) (a.sound he)

theorem renamed_none {a : Stage} (h : a.renamed.run P = none) (i j : Fin 3) :
    a.run (NonErase.normalize P (i,j)) = none :=
  List.findSome?_eq_none_iff.mp h _ (NonErase.axes_mem i j)

def erase : Stage where
  run P := ((Prune.letters 3).find? fun i => decide (P i = [])).map (Eraser.withEraser P)
  sound := by
    intro P c h
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    have hh := List.find?_some hi
    exact (Eraser.withEraser_correct P (e := i) (of_decide_eq_true hh)).1

theorem erase_none (h : erase.run P = none) : ∀ i, P i ≠ [] := by
  intro i hi
  exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp h)
    i (Prune.mem_letters _) (decide_eq_true hi)

def doubleLetter (P : Rules) (i : Fin 3) : Option Label :=
  if h : P i = [i,i] then some (NonErase.closedSingleton P i h) else none

def doubling : Stage where
  run P := (Prune.letters 3).findSome? (doubleLetter P)
  sound := by
    intro P c h
    obtain ⟨_,i,_,_,he,_⟩ := List.findSome?_eq_some_iff.mp h
    unfold doubleLetter at he
    split at he
    next hi => cases he; exact NonErase.closedSingleton_correct hi
    next => contradiction

theorem doubling_none (h : doubling.run P = none) : ∀ i, P i ≠ [i,i] := by
  intro i hi
  have hh : doubleLetter P i = none := List.findSome?_eq_none_iff.mp h i (Prune.mem_letters _)
  simp [doubleLetter,hi] at hh

def prune : Stage := ⟨Prune.recognize,Prune.recognize_sound⟩
def closedPair : Stage := ⟨NonErase.closedCheck,NonErase.closedCheck_sound⟩
def singleton : Stage := ⟨Singleton.analyze,Singleton.analyze_sound⟩
def trace : Stage := ⟨Trace.recognize,Trace.recognize_sound⟩

def basic := erase.thenTry <| prune.thenTry <| closedPair.thenTry <| doubling.thenTry <|
  singleton.thenTry trace.renamed

structure Residual (P : Rules) : Prop where
  nonempty : ∀ i, P i ≠ []
  long : ∃ i, 2 < (P i).length
  proper : Prune.Proper P
  mixed : Prune.allEven P = false
  parity : Prune.parityTest P = false
  critical : Prune.positiveTerm P = Prune.negativeTerms P
  noDoubling : ∀ i, P i ≠ [i,i]
  noPair : ∀ i j, ¬ NonErase.CriticalPair P i j
  noSingleton : Singleton.analyze P = none
  noTrace : ∀ i j, Trace.recognize (NonErase.normalize P (i,j)) = none

theorem basic_none (h : basic.run P = none) : Residual P := by
  simp only [basic,thenTry_none] at h
  obtain ⟨he,hp,hc,hd,hs,ht⟩ := h
  have hn := erase_none he
  obtain ⟨proper,mixed,par,det⟩ := Prune.remaining hp
  refine ⟨hn,(NonErase.check_none (NonErase.closedCheck_none hc).1).1,proper,mixed,
    par,det.resolve_left ?_,doubling_none hd,?_,hs,renamed_none ht⟩
  · rintro ⟨i,hi⟩
    exact hn i hi
  · intro i j hij
    obtain ⟨c,hc'⟩ := NonErase.closedCheck_complete hij
    change NonErase.closedCheck P = none at hc
    rw [hc'] at hc
    contradiction

end ClockSpectra.Decision
