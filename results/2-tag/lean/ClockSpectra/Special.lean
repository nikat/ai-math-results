import ClockSpectra.RadixThree
import ClockSpectra.AffineThree
import ClockSpectra.Short

/-! Radix and affine exceptions needed at cap three. -/
namespace ClockSpectra.Decision
open Profile Pump

def specialList : WeightList.Ledger :=
  (AffineThree.reflecting,.IV) :: (AffineThree.contracting,.I) ::
    RadixThree.casesList.map fun t => (t,.I)

theorem special_sound {t c} (h : (t,c) ∈ specialList) : HasClass (table t) c := by
  simp only [specialList,List.mem_cons,List.mem_map] at h
  rcases h with e|e|⟨u,hu,e⟩
  · cases e;exact AffineThree.reflecting_class
  · cases e;exact AffineThree.contracting_class
  · cases e;exact RadixThree.cases_sound hu

def exceptions := WeightList.stage special_sound
def finiteTests := (short.thenTry short.reversed).thenTry
  (exceptions.thenTry exceptions.reversed)

end ClockSpectra.Decision
