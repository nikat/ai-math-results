import ClockSpectra.Characters
import ClockSpectra.Streams

/-! A witness with first two suffix bits 01 must reach the entire ternary alphabet. -/
namespace ClockSpectra

variable {α β : Type} {P : Table α} {Q : Table β} {w : List α} {m : Mask}

/-- A map of alphabets need only commute with the productions of letters
that occur in some descendant of the word under consideration. -/
theorem run_map_reachable (f : α → β)
    (h : ∀ xs, ∀ i ∈ run P w xs, (P i).map f = Q (f i)) (xs : List Bool) :
    (run P w xs).map f = run Q (w.map f) xs := by
  have aux (u : List α) (x : Bool) (hu : ∀ i ∈ u, (P i).map f = Q (f i)) :
      (sweep P x u).map f = sweep Q x (u.map f) := by
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      have hi := hu i (by simp)
      have ht := ih (hu := fun j hj => hu j (by simp [hj]))
      cases x <;> simp [sweep,hi,ht]
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have nextStep : ∀ ys, ∀ i ∈ run P (sweep P x w) ys, (P i).map f = Q (f i) :=
      fun ys => h (x :: ys)
    rw [run,run,ih nextStep,aux w x (h [])]

theorem realizes_map_reachable (f : α → β)
    (h : ∀ xs, ∀ i ∈ run P w xs, (P i).map f = Q (f i)) :
    Realizes Q (w.map f) m ↔ Realizes P w m := by
  simp only [Realizes, Bounded, Translates, ← run_map_reachable f h, parity, List.length_map]

/-- If one ternary symbol is absent at every depth, the same mask can be
realized by a binary table. No closure of the unused symbols is needed. -/
theorem binary_of_omitted {P : Table (Fin 3)} {w : List (Fin 3)}
    (hw : Realizes P w m) (i : Fin 3) (hi : ∀ xs, i ∉ run P w xs) :
    ∃ Q : Table Bool, spectrum Q m := by
  let f : Fin 3 → Bool := fun j => decide (j = (i+1))
  let g : Bool → Fin 3 := fun b => if b then i+1 else i+2
  have eq : ∀ j : Fin 3, j ≠ i → g (f j) = j := by
    unfold g f
    generalize i = k
    revert k
    decide
  let Q : Table Bool := fun b => (P (g b)).map f
  refine ⟨Q,w.map f,(realizes_map_reachable f ?_).mpr hw⟩
  intro xs j hj
  have hji : j ≠ i := by rintro rfl; exact hi xs hj
  unfold Q
  rw [eq _ hji]

theorem reaches_all {P : Table (Fin 3)} {w : List (Fin 3)}
    (hw : Realizes P w m) (h₁ : m 1 = false) (h₂ : m 2 = true) :
    ∀ i, ∃ xs, i ∈ run P w xs := by
  intro i
  apply Classical.byContradiction
  intro hmiss
  obtain ⟨Q,hQ⟩ := binary_of_omitted hw i (fun xs hi => hmiss ⟨xs,hi⟩)
  rcases upper_two Q false true (by decide) with he | he
  · exact Bool.false_ne_true ((he m hQ 0).symm.trans h₂)
  · exact Bool.false_ne_true (h₁.symm.trans ((he m hQ 0).symm.trans h₂))

theorem bounded_run (h : Bounded P w) (xs : List Bool) : Bounded P (run P w xs) := by
  induction xs generalizing w with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := h
    exact ih ⟨B,fun ys => hB (x :: ys)⟩

/-- Full two-bit projection already forces uniform boundedness of each
singleton block, with a possibly different bound for each singleton. -/
theorem full_bounded {P : Table (Fin 3)} (hf : FullProjection P) :
    ∀ i, Bounded P [i] := by
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  intro i
  obtain ⟨xs,hi⟩ := reaches_all hw h₁ h₂ i
  exact bounded_letters.mp (bounded_run hw.1 xs) i hi

end ClockSpectra
