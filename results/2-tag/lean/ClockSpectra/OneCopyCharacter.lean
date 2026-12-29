import ClockSpectra.Characters
import ClockSpectra.PruneOdd

/-!
# A single upper self-copy

When the lower token translates, its shear vanishes. The shear of an
arbitrary token product then equals the sum of its child shears. Hence
the defect of the second flip and that of the left-child shear are the
same. Their sum is additive. This avoids splitting on the upper shear.
-/
namespace ClockSpectra.OneCopy
abbrev Rules := Table (Fin 3)
variable {P : Rules} {χ : List (Fin 3) → Bool} {m : Mask}

structure Shape (P : Rules) : Prop where
  erase : P 2 = []
  lower : 0 ∉ P 1
  upper : (P 0).count 0 = 1

private theorem transfer_count (h : Shape P) (hc : TokenCharacter P χ)
    (hl : χ (P 1) = false) (w : List (Fin 3)) (hw : w.count 0 ≤ 1) :
    transfer P χ w = if w.count 0 = 1 then χ (P 0) else false := by
  have hi (i : Fin 3) : transfer P χ [i] = χ (P i) := by
    simp [transfer,sweep,hc.empty]
  induction w with
  | nil => simp [transfer,sweep]
  | cons i w ih =>
    have hs : transfer P χ (i::w) = (χ (P i) ^^ transfer P χ w) :=
      (hc.transfer_append [i] w).trans (by rw [hi])
    rw [hs,List.count_cons] at *
    rw [ih (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · simp at hw
      simp [hw]
    · simp [hl]
    · simp [h.erase,hc.empty]

theorem transfer_self (h : Shape P) (hc : TokenCharacter P χ)
    (hl : χ (P 1) = false) (x : Bool) (w : List (Fin 3)) :
    transfer P χ (sweep P x w) = χ (sweep P x w) := by
  apply hc.transfer_char.ext_sweep hc _ x w
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [transfer_count h hc hl _ (by simp [h.upper]),h.upper]; rfl
  · have hz := List.count_eq_zero.mpr h.lower
    rw [transfer_count h hc hl _ (by omega),hz,hl]; rfl
  · simp [h.erase,transfer,sweep,hc.empty]

theorem vanishes (h : Shape P) (hc : TokenCharacter P χ)
    (hl : χ (P 1) = false) {w} (hw : Realizes P w m) :
    χ (sweep P false w) = false := by
  rw [← transfer_self h hc hl]
  exact hc.transfer_translates (realizes_step hw false).2

theorem even_lower (h : Shape P) (hl : parity (P 1) = false)
    (hm : spectrum P m) : m 1 = false := by
  obtain ⟨w,hw⟩ := hm
  exact (hw.2 [false]).symm.trans (vanishes h (parity_character P) hl hw)

def corr (P : Rules) (ν : Bool) (w : List (Fin 3)) :=
  (shear P (sweep P false w) ^^ second P w) ^^ (ν && parity w)

theorem corr_eval (P : Rules) (ν : Bool) {w : List (Fin 3)} (hw : Translates P w m) :
    corr P ν w = (m 1 ^^ (ν && m 0)) := by
  have hs : Translates P (sweep P false w) (shift m) := fun xs => hw (false::xs)
  have h1 : second P w = m 1 := hw [false]
  have h0 : parity w = m 0 := hw []
  simp [corr,shear_translates hs,h1,h0]

theorem corr_character (h : Shape P) (hl : shear P (P 1) = false) (ν : Bool) :
    TokenCharacter P (corr P ν) where
  empty := by cases ν <;> rfl
  agrees hu hv := (corr_eval P _ hu).trans (corr_eval P _ hv).symm
  step i x w := by
    have ht := transfer_self h (shear_character P) hl x w
    unfold transfer at ht
    have hq : (shear P (sweep P false (sweep P x w)) ^^
        parity (sweep P false (sweep P x w))) =
        (shear P (sweep P true (sweep P x w)) ^^ parity (sweep P true (sweep P x w))) := by
      have hz : shear P (sweep P x w) =
          (parity (sweep P false (sweep P x w)) ^^ parity (sweep P true (sweep P x w))) := rfl
      exact (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
        (a ^^ c) = (b ^^ d)) _ _ _ _ (ht.trans hz)
    unfold corr second
    rw [sweep_append,shear_append,parity_append,parity_append,Bool.false_xor]
    have move : ∀ a b c d e f g : Bool, (((a ^^ b) ^^ (c ^^ d)) ^^ (g && (e ^^ f))) =
        (((a ^^ c) ^^ (g && e)) ^^ ((b ^^ d) ^^ (g && f))) := by decide
    rw [move]
    cases parity (P i)
    · rfl
    · rw [hq]

theorem recurrence (h : Shape P) {ν : Bool} {u : Mask} (hu : Realizes P (P 1) u)
    (h0 : u 0 = true) (h1 : u 1 = ν) (hm : spectrum P m) (j : Nat) :
    m (j+2) = (ν && m (j+1)) := by
  obtain ⟨w,hw⟩ := spectrum_drop hm j
  have hl : corr P ν (P 1) = false := by rw [corr_eval P ν hu.2,h0,h1]; simp
  have hh := vanishes h (corr_character h (shear_translates hu.2) ν) hl hw
  rw [corr_eval P ν (realizes_step hw false).2] at hh
  exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ hh

end ClockSpectra.OneCopy
