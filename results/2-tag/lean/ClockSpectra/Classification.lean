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

private theorem diagonal_exclusion (P : Table (Fin 3)) (hf : FullProjection P)
    (hs : ∃ l, shear P (P l) = true) (hd : Diagonal P) : False := by
  obtain ⟨A,B,C,cover,ha,rb,hc,rc,h⟩ := diagonal_mark_cases hf hs hd
  rcases h with hb|⟨hb,ra⟩
  · obtain ⟨hz,ν,ht⟩ := diagonal_lower hf hd A B C cover ha hb hc rb rc
    exact one_mark_delay hf hd A B C cover ha hb hc hz ν ht
  · exact TwoMarks.exclude hf hd A B C cover ha hb hc ra rb rc

/-- The earlier special obstruction follows from the whole diagonal exclusion. -/
theorem diagonal_exception (span : Spanned P) (hf : FullProjection P) (hd : Diagonal P)
    (B C : Fin 3) (hb : P B = [C]) (hc : P C = [B,B]) : False := by
  by_cases hs : ∃ i, shear P (P i) = true
  · exact diagonal_exclusion P hf hs hd
  have hz (x w) : shear P (sweep P x w) = false :=
    Bool.eq_false_iff.mpr fun he => hs ((shear_character P).nonzero_gen he)
  obtain ⟨r,s,he⟩ := span _ (second_character hz)
  simpa [second,shear,sweep,hb,hc] using he false [C]

/-- Full projection forces one common local law on the original tokens.
    This form also gives a direct test for the three maximal classes. -/
theorem FullProjection.law (hf : FullProjection P) :
    ∃ r s t : Bool, SectionLaw P r s t ∧ (r && s) = false := by
  have cover : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have found : ∃ r s t : Bool, SectionLaw P r s t := by
    by_cases hs : ∃ l, shear P (P l) = true
    · have span := spanned_of_shear 0 1 2 cover hf hs
      rcases shear_cases span hf with h|h
      · obtain ⟨r,s,t,_,next⟩ := shear_coefficients span hf h
        exact ⟨r,s,t,fun i x => by simpa [sweep] using h false [i] x,next⟩
      · exact (diagonal_exclusion P hf hs h).elim
    · have hz (x w) : shear P (sweep P x w) = false :=
        Bool.eq_false_iff.mpr fun he => hs ((shear_character P).nonzero_gen he)
      obtain ⟨r,s,he⟩ := Flat.evolution 0 1 2 cover hf hz
      exact ⟨r,s,false,SectionLaw.of_flat hz he⟩
  obtain ⟨r,s,t,g⟩ := found
  refine ⟨r,s,t,g,?_⟩
  cases r <;> cases s <;> try rfl
  exact (Primitive.obstruction 0 1 2 cover g hf).elim

/-- No hypothesis on production lengths, incidence or erasure. -/
theorem mask_bound (P : Table (Fin 3)) :
    ∀ m, spectrum P m → space .V m ∨ space .VI m ∨ space .VII m := by
  intro m hm
  rcases projection_or_low P with hf|h|h
  · obtain ⟨r,s,_,g,ok⟩ := hf.law
    have h := g.recurs m hm
    cases r <;> cases s
    · exact Or.inl (fun n => by simpa using h n)
    · exact Or.inr (Or.inl (fun n => by simpa using h n))
    · exact Or.inr (Or.inr (fun n => by simpa using h n))
    · contradiction
  · exact space_bound (h m hm)
  · exact space_bound (h m hm)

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
