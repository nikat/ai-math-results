import ClockSpectra.ProfileGrowthPowers
import ClockSpectra.ProfileGrowthTrail

/-!
# Certified growth for coupled pairs

The first 38 cases use a doubling of blocks or the second iterate of a
Fibonacci substitution. Two further cases use powers with an odd
remainder. Four separate trails establish three-bit growth directly
in each orientation, avoiding conjugation or inversion arguments.
-/
namespace ClockSpectra.Profile
open Growth

private def substitutions : List (Word × Word × Word) :=
  [(A,A,AA),(B,B,AA),(AA,AA,AA),(AA,AA,AB),(BB,BB,AB),
   (AB,AB,A),(AB,AB,B),(BA,BA,A),(BA,BA,B),
   (AA,AB,AA),(AA,AB,BB),(AA,BA,AA),(AA,BA,BB),(A,BB,AA),(A,BB,BB)]

private def trails : List (Word × Word × Word) :=
  [(A,AB,[false,true,true]),(A,B,[false,false,true]),
   (B,A,[false,false,true]),(BA,A,[false,true,true])]

def grows (g : Pair) : Bool :=
  linked g && ((substitutions.any fun t => multiplies g t.1 t.2.1 t.2.2) ||
    alternating g AA || alternating g BB ||
    (trails.any fun t => trail g t.1 t.2.1 t.2.2))

theorem grows_sound {g : Pair} (h : grows g = true) : Resolved g .II 9 := by
  simp only [grows,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at h
  apply obstruction h.1
  rcases h.2 with ((⟨_,_,hs⟩|ha)|hb)|⟨_,_,ht⟩
  · exact multiplies_sound hs
  · exact alternating_sound ha
  · exact alternating_sound hb
  · exact trail_sound ht

end ClockSpectra.Profile
