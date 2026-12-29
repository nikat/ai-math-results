import ClockSpectra.Interleaving

/-!
# The copying letter at rule cap two

If A copies itself, no positive power of A can act by a translation. For
the tables here both sections of any token product consist entirely of A's.
Each nonempty production supplies an A to one of those sections.
-/

namespace ClockSpectra.Cost

private theorem copy_section {α : Type} {P : Table α} {A : α}
    (ha : P A = [A]) (w : List α) (hw : ∀ i ∈ w, i = A) (x : Bool) :
    sweep P x w = stripe x w ∧ ∀ i ∈ sweep P x w, i = A := by
  induction w generalizing x with
  | nil => simp [sweep,stripe]
  | cons i w ih =>
    obtain ⟨hi,hu⟩ := List.forall_mem_cons.mp hw
    subst i
    specialize ih hu
    cases x
    · exact ⟨by simp [sweep,stripe,ha,(ih true).1],
        by simpa [sweep,ha] using (ih true).2⟩
    · exact ih false

/-- The true section has half the letters, rounded down. Once it is empty,
equality of the two first section flips also excludes a singleton. -/
private theorem copy_empty {α : Type} {P : Table α} {A : α} {w : List α} {m : Mask}
    (ha : P A = [A]) (hw : ∀ i ∈ w, i = A) (ht : Translates P w m) : w = [] := by
  suffices ∀ k, w.length ≤ k → w = [] from this _ (Nat.le_refl _)
  intro k
  induction k generalizing w m with
  | zero => exact fun h => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  | succ k ih =>
    intro h
    obtain ⟨hs,hu⟩ := copy_section ha w hw true
    have hl : (sweep P true w).length = w.length / 2 := hs ▸ (stripe_lengths w).1
    have hz : sweep P true w = [] :=
      ih hu (m := shift m) (fun xs => ht (true :: xs)) (by omega)
    have hf : (sweep P false w).length = (w.length + 1) / 2 := by
      rw [(copy_section ha w hw false).1]
      exact (stripe_lengths w).2
    have he : parity (sweep P false w) = parity (sweep P true w) :=
      (ht [false]).trans (ht [true]).symm
    rw [hz,parity_nil] at he
    rw [hz,List.length_nil] at hl
    apply List.length_eq_zero_iff.mp
    simp only [parity, hf, decide_eq_false_iff_not] at he
    omega

theorem adder_case (P : Table (Fin 3)) (A B E : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = E)
    (ha : P A = [A]) (hb : P B = [A,E] ∨ P B = [E,A]) (he : P E = [])
    {m : Mask} {n : Nat} (h : TokenLength P m n) : m = zero := by
  obtain ⟨u,_,_,ht⟩ := h
  have child (i : Fin 3) (x : Bool) : ∀ j ∈ sweep P x (P i), j = A := by
    rcases cover i with rfl|rfl|rfl <;> rcases hb with hb|hb <;>
      cases x <;> simp [ha,hb,he,sweep]
  have sections (v : List (Fin 3)) (x : Bool) : ∀ j ∈ sweep P x (v.flatMap P), j = A := by
    induction v generalizing x with
    | nil => simp [sweep]
    | cons i v ih =>
      rw [List.flatMap_cons,sweep_append,List.forall_mem_append]
      exact ⟨child i x,ih _⟩
  have none (x : Bool) : sweep P x (u.flatMap P) = [] :=
    copy_empty ha (sections u x) (m := shift m) (fun xs => ht (x :: xs))
  have empty (v : List (Fin 3)) (hn : ∀ x, sweep P x (v.flatMap P) = []) :
      v.flatMap P = [] := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      have h₀ (x) : sweep P x (P i) = [] := by
        specialize hn x
        rw [List.flatMap_cons,sweep_append] at hn
        exact (List.append_eq_nil_iff.mp hn).1
      rcases cover i with hi|hi|hi
      · have := h₀ false
        simp [hi,ha,sweep] at this
      · rcases hb with hb|hb
        · have := h₀ false
          simp [hi,hb,ha,sweep] at this
        · have := h₀ true
          simp [hi,hb,ha,sweep] at this
      · rw [List.flatMap_cons,hi,he,List.nil_append] at hn ⊢
        exact ih hn
  rw [empty u none] at ht
  funext j
  simpa [zero] using (ht (List.replicate j false)).symm

end ClockSpectra.Cost
