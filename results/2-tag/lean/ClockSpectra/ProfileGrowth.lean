import ClockSpectra.ProfileGrowthPowers

/-! Forty profiles admit copy counts. The other four take A to AB
    on three bits and repeat a nonempty full tail within twelve steps. -/
namespace ClockSpectra.Profile
open Growth

def trails (g : Pair) : Bool :=
  [false,true].any fun x => [false,true].any fun y => trail g A B [x,y,!y]

def grows (g : Pair) : Bool := linked g && (powers g || trails g)

theorem grows_sound {g : Pair} (h : grows g = true) : Resolved g .II 9 := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp h
  apply obstruction hl
  rcases Bool.or_eq_true_iff.mp he with hp | ht
  · exact powers_sound hp
  · obtain ⟨_,_,hy⟩ := List.any_eq_true.mp ht
    obtain ⟨_,_,h⟩ := List.any_eq_true.mp hy
    exact trail_sound h

end ClockSpectra.Profile
