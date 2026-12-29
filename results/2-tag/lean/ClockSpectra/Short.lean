import ClockSpectra.ShortLift
import ClockSpectra.Ledger

/-! Additional signed-action obstructions and reversal of arbitrary stages. -/
namespace ClockSpectra.Decision
open Pump Profile

def Stage.reversed (a : Stage) : Stage where
  run P := a.run (back P)
  sound := by
    intro P c h
    have he : back (back P) = P := by funext i;simp [back]
    have hh := Exceptional.reverse_class (a.sound h)
    rw [he] at hh
    exact hh

def shortList : WeightList.Ledger := Lift.shortCases.map fun e => (e.rules,.I)
theorem short_sound {t c} (h : (t,c) ∈ shortList) : HasClass (table t) c := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  cases eq
  exact Lift.Cert.sound (List.all_eq_true.mp Lift.shortCases_ok e he)

def short := WeightList.stage short_sound

end ClockSpectra.Decision
