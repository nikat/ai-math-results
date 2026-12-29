import ClockSpectra.Terminal

/-! The one-copy exclusion in triangular tables. A single character
handles both values of the shear. -/
namespace ClockSpectra.Terminal
open Profile
variable {P : Rules} {i j : Fin 3} {ν : Bool} {w : L}

theorem transfer_eval {χ : L → Bool} (h : TokenCharacter P χ) (v : L) :
    transfer P χ v = χ (v.flatMap P) := by
  induction v with
  | nil => simp [transfer,sweep,h.empty]
  | cons a v ih =>
    rw [show a :: v = [a] ++ v from rfl,h.transfer_append,ih]
    simpa [transfer,sweep,h.empty] using (h.flatMap_cons a v).symm

theorem count_eval {χ : L → Bool} (h : TokenCharacter P χ)
    (hz : ∀ u, u ≠ i → χ (P u) = false) (v : L) :
    χ (v.flatMap P) = (χ (P i) && decide (v.count i % 2 = 1)) := by
  induction v with
  | nil => simp [h.empty]
  | cons a v ih =>
    rw [h.flatMap_cons,ih]
    by_cases he : a = i
    · rw [he,List.count_cons_self]
      cases χ (P i)
      · rfl
      · apply Bool.eq_iff_iff.mpr; simp; omega
    · simp [hz _ he,List.count_cons_of_ne he]

structure Single (P : Rules) (i j : Fin 3) : Prop where
  erases : P 2 = []
  cover : ∀ a, a = i ∨ a = j ∨ a = 2
  noSelf : i ∉ P j
  one : (P i).count i % 2 = 1

theorem transfer_single (hs : Single P i j) {χ : L → Bool} (h : TokenCharacter P χ)
    (hz : χ (P j) = false) (x : Bool) (v : L) :
    transfer P χ (sweep P x v) = χ (sweep P x v) := by
  have hl (a) (ha : a ≠ i) : χ (P a) = false := by
    rcases (hs.cover a).resolve_left ha with e|e
    · rw [e,hz]
    · rw [e,hs.erases,h.empty]
  apply h.transfer_char.ext_sweep h
  intro a
  rw [transfer_eval h,count_eval h hl]
  rcases hs.cover a with e|e|e
  · simp [e,hs.one]
  · simp [e,hz,List.count_eq_zero.mpr hs.noSelf]
  · simp [e,hs.erases,h.empty]

theorem vanish_single (hs : Single P i j) {χ : L → Bool} (h : TokenCharacter P χ)
    (hz : χ (P j) = false) {u : L} {m : Mask} (ht : Realizes P (u.flatMap P) m) :
    χ (u.flatMap P) = false := by
  have hx := transfer_single hs h hz false (double u)
  rw [sweep_double] at hx
  exact hx.symm.trans (h.transfer_translates ht.2)

def adjust (P : Rules) (w : L) : Bool := shear P (sweep P false w) ^^ second P w

theorem adjust_spec {w : L} {m : Mask} (hw : Translates P w m) : adjust P w = m 1 := by
  have h : Translates P (sweep P false w) (shift m) := fun xs => hw (false :: xs)
  rw [adjust,shear_translates h,Bool.false_xor]
  exact hw [false]

theorem adjust_char (hs : Single P i j) (hz : shear P (P j) = false) :
    TokenCharacter P (adjust P) where
  empty := rfl
  step a x w := by
    have he := transfer_single hs (shear_character P) hz x w
    unfold transfer at he
    rw [show shear P (sweep P x w) = _ from
      (show shear P (sweep P x w) = (parity (sweep P false (sweep P x w)) ^^
       parity (sweep P true (sweep P x w))) from rfl)] at he
    simp only [adjust,second,sweep_append,parity_append,shear_append,Bool.false_xor]
    cases parity (P a)
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
          ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
    · exact (by decide : ∀ a b c d e f : Bool, (b ^^ e) = (d ^^ f) →
          ((a ^^ e) ^^ (c ^^ f)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _ _ _ he
  agrees hw hu := (adjust_spec hw).trans (adjust_spec hu).symm

theorem one_line (hs : Single P i j) (ht : Realizes P (P j) (atom ν true)) :
    Settled P (line ν) 9 := by
  have hc := (adjust_char hs (shear_translates ht.2)).add ((parity_character P).scale ν)
  have hz : (adjust P (P j) ^^ (ν && parity (P j))) = false := by
    rw [adjust_spec ht.2,show parity (P j) = true from ht.2 []]
    cases ν <;> rfl
  apply lineCase hs.erases (Short.ofGen ht)
  rintro m ⟨u,hu⟩
  have h := vanish_single hs hc hz hu
  rw [adjust_spec hu.2,show parity (u.flatMap P) = m 0 from hu.2 []] at h
  exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ h

theorem one_null (hs : Single P i j) (hz : shear P (P j) = parity (P j)) :
    Settled P .II 9 := by
  have hc := (shear_character P).add (parity_character P)
  apply nullCase hs.erases
  rintro m ⟨u,hu⟩
  have h := vanish_single hs hc (by rw [hz,Bool.xor_self]) hu
  rw [shear_translates hu.2,Bool.false_xor] at h
  exact (hu.2 []).symm.trans h

def oneClass (P : Rules) (j : Fin 3) : Label :=
  match status (P j) j with
  | .dead => deleted P j
  | .flip ν => line ν
  | _ => .II

theorem one_correct (hs : Single P i j) (hj : Only j (P j)) :
    Settled P (oneClass P j) 9 := by
  have hh := status_correct hs.erases hj
  unfold oneClass
  cases hx : status (P j) j <;> rw [hx] at hh
  · exact deleted_case hs.erases hh
  · exact one_null hs ((shear_translates hh.2).trans (hh.2 []).symm)
  · apply one_null hs
    rw [shear,section_pow hs.erases hj,section_pow hs.erases hj]
    have h0 := Binary.count_stripe j (P j)
    have h1 := hh.2
    rcases (show (stripe false (P j)).count j = 0 ∧ (stripe true (P j)).count j = 1 ∨
      (stripe false (P j)).count j = 1 ∧ (stripe true (P j)).count j = 0 by omega)
      with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> simp [h₀,h₁]
  · exact one_line hs hh

theorem single_correct (he : P 2 = []) (h1 : 0 ∉ P 1) (h0 : (P 0).count 0 = 1) :
    Settled P (oneClass P 1) 9 := by
  have hj : Only 1 (P 1) := fun i hi => by
    have : i ≠ 0 := fun e => h1 (e ▸ hi)
    omega
  exact one_correct ⟨he,by decide,h1,by rw [h0]⟩ hj

end ClockSpectra.Terminal
