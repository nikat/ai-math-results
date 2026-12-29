import ClockSpectra.CycleSearch
import ClockSpectra.NoneraseEarly

/-! An executable classifier in the presence of a closed doubling letter. -/
namespace ClockSpectra.NonErase
open Profile

variable {P : Rules} {e : Fin 3}

def unavailable (P : Rules) (e : Fin 3) (hb : ∀ i, Bounded (project P e) [i]) :=
  (Prune.letters 3).find? fun i => !(boundedTest P e [i] (hb i))

def closedSingleton (P : Rules) (e : Fin 3) (he : P e = [e,e]) : Label :=
  match h : early P e with
  | some c => c
  | none =>
    match unavailable P e (early_none he h) with
    | some i => Binary.binary (Prune.delete P i)
    | none => projectedClass P e

theorem closedSingleton_correct (he : P e = [e,e]) : HasClass P (closedSingleton P e he) := by
  unfold closedSingleton
  split
  next c h => exact early_sound he h
  next h =>
    have hb := early_none he h
    cases hg : unavailable P e hb with
    | some i =>
      have bad := List.find?_some hg
      refine Prune.binary_reduction (e := i) ?_
      intro hi
      have hy := (boundedTest_correct P e he [i] (hb i)).mpr hi
      exact Bool.false_ne_true ((((Bool.not_eq_true' ..).mp bad).symm).trans hy)
    | none =>
      have full (u : W) : Bounded P u := by
        apply bounded_letters.mpr
        intro i _
        have ok := List.find?_eq_none.mp hg i (Prune.mem_letters i)
        exact (boundedTest_correct P e he [i] (hb i)).mp (by simpa using ok)
      have eq := project_spectrum (Binary.fixed_pair he).2 full
      intro m
      rw [eq]
      exact projectedClass_correct P e m

end ClockSpectra.NonErase
