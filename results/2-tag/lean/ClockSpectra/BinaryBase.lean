import ClockSpectra.Minimum
import ClockSpectra.Interleaving

/-! General certification lemmas for the unary and binary decision procedures. -/
namespace ClockSpectra.Binary
variable {α : Type} {P : Table α} {A B : α}

theorem classI (h : ¬ spectrum P pulse) : HasClass P .I := by
  intro m
  constructor
  · intro hm
    by_cases he : m = zero
    · rw [he]; exact fun _ => rfl
    · exact (h (spectrum_pulse hm he)).elim
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero _

theorem classII (h : spectrum P pulse) (hh : ∀ m, spectrum P m → m 1 = false) :
    HasClass P .II := by
  intro m
  constructor
  · exact fun hm n => hh _ (spectrum_drop hm n)
  · intro hm
    cases h₀ : m 0
    · have he : m = zero := by funext i; cases i; exact h₀; exact hm _
      rw [he]; exact spectrum_zero _
    · have he : m = pulse := by funext i; cases i; exact h₀; exact hm _
      rw [he]; exact h

def ones : Mask := fun _ => true

private theorem delayed {v : Mask} (h : Realizes P (P A) v) :
    spectrum P (prepend false v) := by
  refine ⟨[A,A],realizes_iff.mpr ⟨by simp [prepend],fun x => ?_⟩⟩
  cases x <;> simpa [sweep] using (show Realizes P (P A) (shift (prepend false v)) from h)

theorem classIII (cover : ∀ i, i = A ∨ i = B) (h : Realizes P (P A) pulse) :
    HasClass P .III := by
  have hd := delayed h
  have up : ∀ m, spectrum P m → space .III m := by
    rcases upper_two P A B cover with h' | h'
    · exact h'
    · exact (Bool.false_ne_true (h' _ hd 0)).elim
  intro m
  refine ⟨up m,fun hm => ?_⟩
  have hp : spectrum P pulse := ⟨_,h⟩
  cases h₀ : m 0 <;> cases h₁ : m 1
  · rw [show m = zero by funext i; match i with
        | 0 => exact h₀
        | 1 => exact h₁
        | i+2 => exact hm i]
    exact spectrum_zero P
  · rw [show m = prepend false pulse by funext i; match i with
        | 0 => exact h₀
        | 1 => exact h₁
        | i+2 => exact hm i]
    exact hd
  · rw [show m = pulse by funext i; match i with
        | 0 => exact h₀
        | 1 => exact h₁
        | i+2 => exact hm i]
    exact hp
  · rw [show m = add pulse (prepend false pulse) by funext i; match i with
        | 0 => exact h₀
        | 1 => exact h₁
        | i+2 => exact hm i]
    exact spectrum_add hp hd

theorem classIV (cover : ∀ i, i = A ∨ i = B) (h : Realizes P (P A) ones) :
    HasClass P .IV := by
  have hd := delayed h
  have up : ∀ m, spectrum P m → space .IV m := by
    rcases upper_two P A B cover with h' | h'
    · exact (Bool.false_ne_true (h' _ hd 0).symm).elim
    · exact h'
  intro m
  refine ⟨up m,fun hm => ?_⟩
  have eq (j : Nat) : m (j+1) = m 1 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hm j).trans ih
  have ho : spectrum P ones := ⟨_,h⟩
  cases h₀ : m 0 <;> cases h₁ : m 1
  · rw [show m = zero by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact spectrum_zero P
  · rw [show m = prepend false ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact hd
  · rw [show m = pulse by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact spectrum_pulse ho (by intro he; exact Bool.false_ne_true (congrFun he 0).symm)
  · rw [show m = ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact ho

theorem quiet (hp : ∀ i, parity (P i) = false) (m : Mask) (h : spectrum P m) :
    m 1 = false := by
  obtain ⟨w,hw⟩ := h
  exact (hw.2 [false]).symm.trans
    ((parity_character P).ext_sweep (zero_character P) hp false w)

theorem odd_only (hp : ∀ i, parity (P i) = true) : HasClass P .I :=
  classI (fun h => missing_character (parity_character P) h rfl hp)

theorem pulse_of_zero (h : Realizes P (P A) zero) : spectrum P pulse := by
  refine ⟨[A],realizes_iff.mpr ⟨rfl,fun x => ?_⟩⟩
  cases x
  · simpa [sweep] using (show Realizes P (P A) (shift pulse) from h)
  · exact realizes_nil P

theorem stable (w : List α) (h : ∀ x, sweep P x w = w) (m : Mask)
    (hm : ∀ i, m i = parity w) : Realizes P w m := by
  have he (xs) : run P w xs = w := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [run,h,ih]
  exact ⟨⟨w.length,by simp [he]⟩,fun xs => by rw [he,hm]⟩

theorem erased (h : P A = []) : Realizes P (P A) zero := by rw [h]; exact realizes_nil P

theorem fixed_pair (h : P A = [A,A]) : Realizes P (P A) zero := by
  apply stable
  · rw [h]; intro x; cases x <;> simp [sweep,h]
  · rw [h]; intro i; simp [zero]

end ClockSpectra.Binary
