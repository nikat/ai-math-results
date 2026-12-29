import ClockSpectra.Spaces
import ClockSpectra.Examples
import ClockSpectra.Characters

/-!
# Sharp alphabet sizes and classification on at most two symbols

Minimality for each listed spectrum is independent of the claim that
every ternary table has a listed spectrum.
-/

namespace ClockSpectra

theorem spectrum_laws {α : Type} (P : Table α) : SpectrumLaws (spectrum P) where
  zero_mem := spectrum_zero P
  shift_mem := spectrum_shift
  add_mem := spectrum_add
  clear_mem := spectrum_clear

open Window

-- Every label requiring at least two letters allows a nonzero first suffix bit.
private theorem first_bit (c : Label) (h : 2 ≤ Examples.letters c) :
    ∃ m, space c m ∧ m 1 = true := by
  cases c <;> simp only [Examples.letters] at h
  · omega
  · omega
  · exact ⟨read (false, one), (space_read _ _).mpr rfl, rfl⟩
  · exact ⟨read (false, flat), (space_read _ _).mpr rfl, rfl⟩
  · exact ⟨read (false, one), (space_read _ _).mpr rfl, rfl⟩
  · exact ⟨read (false, one), (space_read _ _).mpr rfl, rfl⟩
  · exact ⟨read (false, flat), (space_read _ _).mpr rfl, rfl⟩

-- The suffix prefix 01 occurs in each of the three largest spaces.
private theorem delayed_bit (c : Label) (h : 3 ≤ Examples.letters c) :
    ∃ m, space c m ∧ m 1 = false ∧ m 2 = true := by
  cases c <;> simp only [Examples.letters] at h
  · omega
  · omega
  · omega
  · omega
  · exact ⟨read (false, two), (space_read _ _).mpr rfl, rfl, rfl⟩
  · exact ⟨read (false, late), (space_read _ _).mpr rfl, rfl, rfl⟩
  · exact ⟨read (false, even), (space_read _ _).mpr rfl, rfl, rfl⟩

/-- The exact least positive alphabet size of each of the seven spectra. -/
theorem class_exists_iff (n : Nat) (hn : 0 < n) (c : Label) :
    (∃ P : Table (Fin n), HasClass P c) ↔ Examples.letters c ≤ n := by
  refine ⟨?_, Examples.sharpness_at c n⟩
  rintro ⟨P, hP⟩
  have hmax : Examples.letters c ≤ 3 := by cases c <;> decide
  apply Nat.le_of_not_gt
  intro hlt
  rcases show n = 1 ∨ n = 2 by omega with rfl|rfl
  · obtain ⟨m,hm,h⟩ := first_bit c hlt
    have hz := upper_one P 0 (by decide) m ((hP m).mpr hm) 0
    exact Bool.false_ne_true (hz.symm.trans h)
  · obtain ⟨m,hm,h₁,h₂⟩ := delayed_bit c hlt
    have hs := (hP m).mpr hm
    rcases upper_two P 0 1 (by decide) with he | he
    · exact Bool.false_ne_true ((he m hs 0).symm.trans h₂)
    · exact Bool.false_ne_true (h₁.symm.trans ((he m hs 0).symm.trans h₂))

/-- Exhaustion and uniqueness for every unary table. -/
theorem classification_one (P : Table (Fin 1)) :
    ∃ c : Label, HasClass P c ∧ (c = .I ∨ c = .II) ∧
      ∀ d : Label, HasClass P d → d = c := by
  have h := upper_one P 0 (by decide)
  obtain ⟨c,hc,hu⟩ := seven_of_mask_bound (spectrum_laws P)
    (fun m hm => space_bound (h m hm))
  have hmin := (class_exists_iff 1 (by decide) c).mp ⟨P,hc⟩
  refine ⟨c,hc,?_,hu⟩
  cases c <;> simp only [Examples.letters] at hmin <;> first | omega | decide

/-- Exhaustion and uniqueness for every binary table. -/
theorem classification_two (P : Table (Fin 2)) :
    ∃ c : Label, HasClass P c ∧ (c = .I ∨ c = .II ∨ c = .III ∨ c = .IV) ∧
      ∀ d : Label, HasClass P d → d = c := by
  have bound : ∀ m, spectrum P m → space .V m ∨ space .VI m ∨ space .VII m := by
    intro m hm
    rcases upper_two P 0 1 (by decide) with he | he <;> exact space_bound (he m hm)
  obtain ⟨c,hc,hu⟩ := seven_of_mask_bound (spectrum_laws P) bound
  have hmin := (class_exists_iff 2 (by decide) c).mp ⟨P,hc⟩
  refine ⟨c,hc,?_,hu⟩
  cases c <;> simp only [Examples.letters] at hmin <;> first | omega | decide

end ClockSpectra
