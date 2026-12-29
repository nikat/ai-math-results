import ClockSpectra.Stages
import ClockSpectra.OddGeneral
import ClockSpectra.RadixGeneral
import ClockSpectra.PeriodClass
import ClockSpectra.PeriodSource
import ClockSpectra.EqualAffine

/-! Unrestricted-length tests for reducible tables. -/
namespace ClockSpectra.Decision
open Profile
variable {P : Rules}

def exclusion (test : Rules → Bool) (proof : ∀ {P}, test P = true → HasClass P .I) :
    Stage where
  run P := if test P then some .I else none
  sound := by
    intro P c h
    split at h
    next e => cases h;exact proof e
    next => contradiction

def oddDet := exclusion OddGeneral.check OddGeneral.check_sound
def unequalAffine : Stage := ⟨EqualAffine.recognize, EqualAffine.recognize_sound⟩

def radixDet := exclusion RadixGeneral.check RadixGeneral.check_sound

def sourceChart (h : PeriodSource.admissible P = true) :=
  PeriodTable.build P (PeriodSource.bounded h) (PeriodSource.graded h)

def periodStage : Stage where
  run P := if h : PeriodSource.admissible P then some (sourceChart h).classify else none
  sound := by
    intro P c h
    split at h
    next e => cases h;exact (sourceChart e).classify_correct (PeriodSource.bounded e)
    next => contradiction

def divergentStage : Stage := ⟨PeriodSource.exclude,PeriodSource.exclude_sound⟩
def supplement := oddDet.thenTry (radixDet.thenTry (unequalAffine.thenTry
  (divergentStage.thenTry periodStage)))

theorem supplement_fail (h : supplement.run P = none) :
    OddGeneral.check P = false ∧ RadixGeneral.check P = false ∧
    (Extra.sourceTest P 0 1 = true →
      (P 1).count 1 = 0 ∨ Extra.sourceTest P 1 0 = true → False) := by
  simp only [supplement,thenTry_none] at h
  obtain ⟨ho,hr,_,hd,hp⟩ := h
  refine ⟨?_,?_,?_⟩
  · simpa [oddDet,exclusion] using ho
  · simpa [radixDet,exclusion] using hr
  · intro ha hb
    have he := PeriodSource.complete ha hb hd
    simp [periodStage,he] at hp

end ClockSpectra.Decision
