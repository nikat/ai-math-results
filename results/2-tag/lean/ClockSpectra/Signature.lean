import ClockSpectra.Third
import ClockSpectra.Restricted

/-!
# Separating the three productions

With full projection and nonzero shear the pairs of root flip and shear
separate all letters. A primitive recurrence would also supply one bounded
witness from which all letters remain reachable after every history.
-/

namespace ClockSpectra
variable {P : Table (Fin 3)}

/-- A repeated pair would leave only two values available to the three
nonzero characters, each of which has to distinguish the same two letters. -/
theorem sig_injective (hf : FullProjection P) (hs : ∃ l, shear P (P l) = true)
    {i j : Fin 3} (a : parity (P i) = parity (P j))
    (b : shear P (P i) = shear P (P j)) : i = j := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨k,cover⟩ :=
    (by decide : ∀ u v : Fin 3, u ≠ v → ∃ t : Fin 3, ∀ l, l = u ∨ l = v ∨ l = t) i j hne
  obtain ⟨m,hm,h₁,_⟩ := hf true false
  have hp := spectrum_shift hm
  obtain ⟨w,hw⟩ := hm
  have ha : parity (sweep P false w) = true := (hw.2 [false]).trans h₁
  have hb : shear P (sweep P false w) = false := shear_translates (realizes_step hw false).2
  have neq {χ : List (Fin 3) → Bool} (hχ : TokenCharacter P χ)
      (he : χ (P i) = χ (P j)) (hn : ∃ l, χ (P l) = true) :
      χ (P i) ≠ χ (P k) := by
    intro hk
    have const (l : Fin 3) : χ (P l) = χ (P i) := by
      rcases cover l with h|h|h
      · rw [h]
      · rw [h, he]
      · rw [h, hk]
    obtain ⟨l,hl⟩ := hn
    exact missing_character hχ hp h₁ (fun t => (const t).trans ((const l).symm.trans hl))
  have pa := parity_character P
  have sh := shear_character P
  have na := neq pa a (pa.nonzero_gen ha)
  have nb := neq sh b hs
  have hab : (parity (sweep P false w) ^^ shear P (sweep P false w)) = true := by
    rw [ha,hb]; rfl
  apply neq (pa.add sh) (by rw [a,b]) ((pa.add sh).nonzero_gen hab)
  exact (by decide : ∀ x y u v : Bool, x ≠ y → u ≠ v → (x ^^ u) = (y ^^ v)) _ _ _ _ na nb

/-- The primitive recurrence has an invertible two-bit update. A nonzero
suffix pair survives every restriction of an input history. -/
private theorem primitive_after (hr : Recurs P true true)
    {w : List (Fin 3)} {m : Mask} (hw : Realizes P w m)
    (hn : ¬(m 1 = false ∧ m 2 = false)) (xs : List Bool) :
    ∃ u, Realizes P (run P w xs) u ∧ ¬(u 1 = false ∧ u 2 = false) := by
  induction xs generalizing m w with
  | nil => exact ⟨m,hw,hn⟩
  | cons x xs ih =>
    apply ih (realizes_step hw x)
    change ¬(m 2 = false ∧ m 3 = false)
    rintro ⟨h₂,h₃⟩
    have he : m 3 = (m 1 ^^ m 2) := by simpa using hr m ⟨w,hw⟩ 0
    exact hn ⟨by simpa [h₂,h₃] using he.symm,h₂⟩

/-- If any letter disappeared permanently, the descendant would have a
binary realization. Both binary upper bounds contradict a nonzero primitive
suffix pair. -/
theorem all_bounded_of_primitive (hf : FullProjection P) (hr : Recurs P true true) :
    ∃ w, Bounded P w ∧ ∀ xs i, ∃ ys, i ∈ run P (run P w xs) ys := by
  obtain ⟨m,⟨w,hw⟩,h₁,_⟩ := hf true false
  refine ⟨w,hw.1,?_⟩
  intro xs i
  obtain ⟨u,hu,hn⟩ := primitive_after hr hw (by simp [h₁]) xs
  apply Classical.byContradiction
  intro hmiss
  obtain ⟨Q,hQ⟩ := binary_of_omitted hu i (fun ys hy => hmiss ⟨ys,hy⟩)
  have he : u 3 = (u 1 ^^ u 2) := by simpa using hr u ⟨_,hu⟩ 0
  rcases upper_two Q false true (by decide) with h|h
  · have h₂ : u 2 = false := h u hQ 0
    have h₃ : u 3 = false := h u hQ 1
    exact hn ⟨by simpa [h₂,h₃] using he.symm,h₂⟩
  · have h₂ : u 2 = u 1 := h u hQ 0
    have h₃ : u 3 = u 2 := h u hQ 1
    have h₁ : u 1 = false := by simpa [h₃,h₂] using he
    exact hn ⟨h₁,h₂.trans h₁⟩

end ClockSpectra
