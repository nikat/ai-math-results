import ClockSpectra.Cap3

/-!
# Total recognition and membership, with no bound on rule length

The inverse separated pair supplies the final hypothesis of the
structural coverage theorem. No proof parameter occurs in the
three-letter API.
-/
namespace ClockSpectra.Decision
open Profile

theorem total (P : Rules) : ∃ c, recognize P = some c ∧ HasClass P c :=
  total_of_odd EqualAffine.odd_complete P

def classify (P : Rules) : Label :=
  (recognize P).get (by obtain ⟨c,hc,_⟩ := total P; rw [hc];rfl)

theorem recognize_eq (P : Rules) : recognize P = some (classify P) :=
  (Option.some_get _).symm

theorem classify_correct (P : Rules) : HasClass P (classify P) :=
  recognize_sound (recognize_eq P)

def accepts (P : Rules) (x : MaskInput) : Bool := MaskInput.contains (classify P) x

theorem accepts_correct (P : Rules) (x : MaskInput) :
    accepts P x = true ↔ spectrum P x.stream :=
  MaskInput.contains_iff_spectrum (classify_correct P) x

def classifyFinite : (n : Nat) → 1 ≤ n → n ≤ 3 → Table (Fin n) → Label
  | 1, _, _, P => Binary.unary P
  | 2, _, _, P => Binary.binary P
  | 3, _, _, P => classify P
  | 0, h, _, _ => False.elim (by omega)
  | _+4, _, h, _ => False.elim (by omega)

theorem classifyFinite_correct {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 3) (P : Table (Fin n)) :
    HasClass P (classifyFinite n lo hi P) := by
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl|rfl|rfl
  · exact Binary.unary_correct _
  · exact Binary.binary_correct _
  · exact classify_correct _

def named {α : Type} {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 3)
    (f : α → Fin n) (g : Fin n → α) (P : Table α) :=
  classifyFinite n lo hi (fun i => (P (g i)).map f)

theorem named_correct {α : Type} {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 3)
    (f : α → Fin n) (g : Fin n → α) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i)
    (P : Table α) : HasClass P (named lo hi f g P) := by
  let R : Table (Fin n) := fun i => (P (g i)).map f
  have he : spectrum P = spectrum R := spectrum_retract f g fg (by simp [R,gf])
  unfold HasClass
  rw [he]
  exact classifyFinite_correct lo hi R
end ClockSpectra.Decision
