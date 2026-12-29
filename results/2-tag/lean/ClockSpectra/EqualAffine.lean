import ClockSpectra.EqualAffineExact
import ClockSpectra.EqualAffineFull

/-! Executable tests for a copying letter and two split source rows.
The first source is 1, the second is 2, and the copier is 0. -/
namespace ClockSpectra.EqualAffine

def recognize (P : Profile.Rules) : Option Label :=
  if checkRows P ∧ delta P ≠ 0 then
    if err P = 0 then some (if D P + delta P = 0 then .IV else .I)
    else if delta P%2 = 1 then
      if K P = 0 ∧ common P = 1 then
        some .II
      else some .I
    else none
  else none

theorem recognize_sound {P : Profile.Rules} {c : Label}
    (h : recognize P = some c) : HasClass P c := by
  unfold recognize at h
  split at h
  · rename_i hq
    obtain ⟨hc,hd⟩ := hq
    have hl := layout hc
    split at h
    · rename_i he
      split at h
      · cases h; exact hl.reflection he (by assumption)
      · cases h; exact hl.no_power he hd (by assumption)
    · rename_i he
      split at h
      · rename_i hm
        obtain ⟨n,hn⟩ := hl.level hm he
        split at h
        · rename_i hg
          cases h
          exact Relation.full hn hg.1 hg.2
        · rename_i hg
          cases h
          apply Singleton.no_class
          intro hp
          exact hg ⟨(hn.zeros hp).1,hn.gcd hp⟩
      · contradiction
  · contradiction

example : recognize (Pump.table ([0],[1,2,0],[1,2,0,0])) = some .IV := by decide

example : recognize (Pump.table ([0],[1,2,0],[1,0,0,0,0,2])) = some .I := by decide

theorem odd_complete (P : Rules) (hc : checkRows P = true) (hd : delta P % 2 = 1) :
    ∃ c, recognize P = some c := by
  have he : delta P ≠ 0 := by omega
  rw [recognize,ite_eq_left (show checkRows P = true ∧ delta P ≠ 0 from ⟨hc,he⟩)]
  split
  · exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

end ClockSpectra.EqualAffine
