import ClockSpectra.Third
import ClockSpectra.Restricted

/-!
# Separating the three productions

With full projection the root flip and one more character separate the
three letters. Use the shear when nonzero, and the second flip otherwise. A primitive recurrence would also supply one bounded
witness from which all letters remain reachable after every history.
-/

namespace ClockSpectra
variable {P : Table (Fin 3)}

/-- A repeated pair would leave only two values available to the three
nonzero characters, each of which has to distinguish the same two letters. -/
private theorem independent_injective (hf : FullProjection P)
    {χ : List (Fin 3) → Bool} (hx : TokenCharacter P χ)
    (hs : ∃ l, χ (P l) = true) (hd : ∃ l, (parity (P l) ^^ χ (P l)) = true)
    {i j : Fin 3} (a : parity (P i) = parity (P j))
    (b : χ (P i) = χ (P j)) : i = j := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨k,cover⟩ :=
    (by decide : ∀ u v : Fin 3, u ≠ v → ∃ t : Fin 3, ∀ l, l = u ∨ l = v ∨ l = t) i j hne
  obtain ⟨m,hm,h₁,_⟩ := hf true false
  have hp := spectrum_shift hm
  obtain ⟨w,hw⟩ := hm
  have ha : parity (sweep P false w) = true := (hw.2 [false]).trans h₁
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
  have na := neq pa a (pa.nonzero_gen ha)
  have nb := neq hx b hs
  apply neq (pa.add hx) (by rw [a,b]) hd
  exact (by decide : ∀ x y u v : Bool, x ≠ y → u ≠ v → (x ^^ u) = (y ^^ v)) _ _ _ _ na nb

theorem sig_injective (hf : FullProjection P) (hs : ∃ l, shear P (P l) = true)
    {i j : Fin 3} (a : parity (P i) = parity (P j))
    (b : shear P (P i) = shear P (P j)) : i = j := by
  apply independent_injective hf (shear_character P) hs _ a b
  obtain ⟨m,⟨w,hw⟩,h₁,_⟩ := hf true false
  have ha : parity (sweep P false w) = true := (hw.2 [false]).trans h₁
  apply ((parity_character P).add (shear_character P)).nonzero_gen (x := false) (w := w)
  rw [ha,shear_translates (realizes_step hw false).2]
  rfl

theorem flat_injective (hf : FullProjection P) (hz : ∀ i, shear P (P i) = false)
    {i j : Fin 3} (a : parity (P i) = parity (P j))
    (c : second P (P i) = second P (P j)) : i = j := by
  have hc := second_character ((shear_character P).ext_sweep (zero_character P) hz)
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  have ha : parity (sweep P false w) = false := (hw.2 [false]).trans h₁
  have hb : second P (sweep P false w) = true := (hw.2 [false,false]).trans h₂
  apply independent_injective hf hc (hc.nonzero_gen hb) _ a c
  apply ((parity_character P).add hc).nonzero_gen (x := false) (w := w)
  rw [ha,hb]
  rfl

/-- The two invertible recurrences both have an orbit containing 01
    which never lies in either binary space. For s = 0 the suffix pair
    alternates. For s = 1 the orbit consists of all nonzero pairs. -/
theorem recurrent_support {s : Bool} (hf : FullProjection P) (hr : Recurs P true s) :
    ∃ w, Bounded P w ∧ ∀ xs i, ∃ ys, i ∈ run P (run P w xs) ys := by
  let live (u : Mask) := u 1 ≠ u 2 ∨ (s = true ∧ u 1 = true)
  have step {u : Mask} {w} (h : Realizes P w u) (hu : live u) : live (shift u) := by
    have he : u 3 = (u 1 ^^ (s && u 2)) := hr u ⟨w,h⟩ 0
    exact (by decide : ∀ s a b c : Bool, c = (a ^^ (s && b)) →
      a ≠ b ∨ (s = true ∧ a = true) → b ≠ c ∨ (s = true ∧ b = true)) _ _ _ _ he hu
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  refine ⟨w,hw.1,fun xs i => ?_⟩
  have after (v) (u) (hv : Realizes P v u) (hu : live u) (zs) :
      ∃ k, Realizes P (run P v zs) k ∧ live k := by
    induction zs generalizing v u with
    | nil => exact ⟨u,hv,hu⟩
    | cons x zs ih => exact ih _ _ (realizes_step hv x) (step hv hu)
  obtain ⟨u,hu,alive⟩ := after w m hw (Or.inl (by simp [h₁,h₂])) xs
  apply Classical.byContradiction
  intro hmiss
  obtain ⟨Q,hQ⟩ := binary_of_omitted hu i (fun ys hy => hmiss ⟨ys,hy⟩)
  have he : u 3 = (u 1 ^^ (s && u 2)) := hr _ ⟨_,hu⟩ 0
  have low : (u 2 = false ∧ u 3 = false) ∨ (u 2 = u 1 ∧ u 3 = u 2) := by
    rcases upper_two Q false true (by decide) with h|h
    · exact Or.inl ⟨h u hQ 0,h u hQ 1⟩
    · exact Or.inr ⟨h u hQ 0,h u hQ 1⟩
  exact (by decide : ∀ s a b c : Bool, c = (a ^^ (s && b)) →
    a ≠ b ∨ (s = true ∧ a = true) →
    (b = false ∧ c = false) ∨ (b = a ∧ c = b) → False) _ _ _ _ he alive low

theorem all_bounded_of_primitive (hf : FullProjection P) (hr : Recurs P true true) :
    ∃ w, Bounded P w ∧ ∀ xs i, ∃ ys, i ∈ run P (run P w xs) ys :=
  recurrent_support hf hr

end ClockSpectra
