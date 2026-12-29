import ClockSpectra.Lower
import ClockSpectra.Minimum
import ClockSpectra.Primitive
import ClockSpectra.TwoMarks
import ClockSpectra.Fourth
import ClockSpectra.Sandwich

/-! Classification of bounded XOR spectra up to three symbols.
This is an existence and uniqueness theorem, separate from computing the label. -/
namespace ClockSpectra
variable {P : Table (Fin 3)}

private theorem noChild_bound (hf : FullProjection P)
    (hs : ∃ l, shear P (P l) = true) (span : Spanned P) (h : NoChildShear P) :
    ∀ m, spectrum P m → space .V m ∨ space .VI m ∨ space .VII m := by
  obtain ⟨r,s,hr⟩ := shear_recurrence span hf h
  intro m hm
  cases r <;> cases s
  · left
    intro n
    simpa using hr m hm n
  · right; left
    intro n
    simpa using hr m hm n
  · right; right
    intro n
    simpa using hr m hm n
  · exact (Primitive.exclude hf hs span h hr).elim

private theorem ternary_bound
    (exclude : ∀ Q : Table (Fin 3), FullProjection Q → (∃ l, shear Q (Q l) = true) →
      Spanned Q → Diagonal Q → False)
    (P : Table (Fin 3)) : ∀ m, spectrum P m → space .V m ∨ space .VI m ∨ space .VII m := by
  have cover : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases projection_or_low P with hf|h|h
  · by_cases hs : ∃ l, shear P (P l) = true
    · have span := spanned_of_shear 0 1 2 cover hf hs
      rcases shear_cases span hf with h|h
      · exact noChild_bound hf hs span h
      · exact (exclude P hf hs span h).elim
    · have hz (x w) : shear P (sweep P x w) = false :=
        Bool.eq_false_iff.mpr fun he => hs ((shear_character P).nonzero_gen he)
      intro m hm
      rcases upper_three_flat 0 1 2 cover hf hz with h|h|h
      · exact Or.inl (h m hm)
      · exact Or.inr (Or.inl (h m hm))
      · exact Or.inr (Or.inr (h m hm))
  · exact fun m hm => space_bound (h m hm)
  · exact fun m hm => space_bound (h m hm)


private theorem diagonal_exclusion (P : Table (Fin 3)) (hf : FullProjection P)
    (hs : ∃ l, shear P (P l) = true) (span : Spanned P) (hd : Diagonal P) : False := by
  obtain ⟨A,B,C,cover,ha,rb,hc,rc,h⟩ := diagonal_mark_cases hf hs hd
  rcases h with hb|⟨hb,ra⟩
  · rcases lower_dichotomy hf hd A B C cover ha hb hc rb rc with ⟨u,v⟩|⟨hz,ν,ht⟩
    · exact diagonal_exception span hf hd B C u v
    · exact one_mark_delay hf hd A B C cover ha hb hc hz ν ht
  · exact TwoMarks.exclude hf hd A B C cover ha hb hc ra rb rc

/-- No hypothesis on production lengths, incidence or erasure. -/
theorem mask_bound (P : Table (Fin 3)) :
    ∀ m, spectrum P m → space .V m ∨ space .VI m ∨ space .VII m :=
  ternary_bound diagonal_exclusion P

theorem classification_three (P : Table (Fin 3)) :
    ∃ c, HasClass P c ∧ ∀ d, HasClass P d → d = c :=
  seven_of_mask_bound (spectrum_laws P) (mask_bound P)

/-- Existence and uniqueness for every nonempty alphabet of size at most three.
See class_exists_iff for sharpness. -/
theorem classification {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 3) (Q : Table (Fin n)) :
    ∃ c, HasClass Q c ∧ ∀ d, HasClass Q d → d = c := by
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl|rfl|rfl
  · obtain ⟨c,h,_,hu⟩ := classification_one Q
    exact ⟨c,h,hu⟩
  · obtain ⟨c,h,_,hu⟩ := classification_two Q
    exact ⟨c,h,hu⟩
  · exact classification_three Q

theorem classification_named {α : Type} {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 3)
    (f : α → Fin n) (g : Fin n → α) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i)
    (Q : Table α) : ∃ c, HasClass Q c ∧ ∀ d, HasClass Q d → d = c := by
  let R : Table (Fin n) := fun i => (Q (g i)).map f
  have he : spectrum Q = spectrum R := spectrum_retract f g fg (by simp [R,gf])
  unfold HasClass
  rw [he]
  exact classification hn hn' R

theorem at_most_eight {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 3) (Q : Table (Fin n)) :
    ∃ ms : List Mask, ms.Nodup ∧ ms.length ≤ 8 ∧ ∀ m, spectrum Q m ↔ m ∈ ms := by
  obtain ⟨c,hc,_⟩ := classification hn hn' Q
  refine ⟨masks c,masks_nodup c,?_,fun m => (hc m).trans (mem_masks c m).symm⟩
  rw [masks_length]
  cases c <;> decide

theorem union_sixteen :
    allMasks.Nodup ∧ allMasks.length = 16 ∧
    ∀ m, m ∈ allMasks ↔ ∃ Q : Table (Fin 3), spectrum Q m := by
  refine ⟨allMasks_nodup,allMasks_length,fun m => ?_⟩
  rw [mem_allMasks]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨Q,hQ⟩ := Examples.sharpness_three c
    exact ⟨Q,(hQ m).mpr hc⟩
  · rintro ⟨Q,hQ⟩
    obtain ⟨c,hc,_⟩ := classification_three Q
    exact ⟨c,(hc m).mp hQ⟩

end ClockSpectra
