import ClockSpectra.NonerasePair

/-! The sink 1 → 2, 2 → 1111 and one unrestricted source.
An identity production can be erased for an upper bound even when the
original source letter is unbounded. -/
namespace ClockSpectra.NonErase
open Profile Terminal
variable {P : Rules}

structure Radix (P : Rules) : Prop where
  one : P 1 = [2]
  two : P 2 = [1,1,1,1]

theorem Radix.zero (h : Radix P) : Realizes P (P 2) ClockSpectra.zero := by
  let orbit := fun w : List Letter => w = [1,1,1,1] ∨ w = [2,2]
  have step (w : List Letter) (hw : orbit w) (x) : orbit (sweep P x w) := by
    rcases hw with rfl|rfl <;> cases x <;> simp [orbit,sweep,h.one,h.two]
  have all (w : List Letter) (hw : orbit w) (xs) : orbit (run P w xs) := by
    induction xs generalizing w with
    | nil => exact hw
    | cons x xs ih => exact ih _ (step w hw x)
  have hs : orbit (P 2) := Or.inl h.two
  refine ⟨⟨4,fun xs => ?_⟩,fun xs => ?_⟩
  · rcases all _ hs xs with h'|h' <;> simp [h']
  · rcases all _ hs xs with h'|h' <;> simp [h',ClockSpectra.zero]

theorem Radix.active (h : Radix P) : Realizes P (P 1) pulse := by
  rw [h.one]
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  cases x
  · simpa [sweep] using (show Realizes P (P 2) (shift pulse) from h.zero)
  · exact realizes_nil P

theorem source_bound {e : Fin 3} (h : Bounded P (P e)) : Bounded P [e] := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K+1,?_⟩
  rintro (_|⟨x,xs⟩)
  · exact Nat.le_add_left _ _
  · cases x
    · simpa [run,sweep] using Nat.le_succ_of_le (hK xs)
    · simp [run,sweep]

theorem Radix.bounded (h : Radix P) (hn : 0 ∉ P 0) (u : List Letter) : Bounded P u := by
  have other (i) (hi : i ≠ 0) : Bounded P [i] := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact source_bound h.active.1
    · exact source_bound h.zero.1
  apply bounded_letters.mpr
  intro i _
  by_cases hi : i = 0
  · rw [hi]
    apply source_bound
    exact bounded_letters.mpr (fun j hj => other j (by intro e; exact hn (e ▸ hj)))
  · exact other i hi

theorem Radix.unavailable (h : Radix P) (h2 : 2 ≤ (P 0).count 0)
    (hm : P 0 ≠ [0,0]) : ¬Bounded P [0] := by
  by_cases hg : 2 < (P 0).count 0
  · exact fun hb => Nat.not_lt_of_le (Prune.diagonal_le hb) hg
  let q := fun i : Letter => if i = 0 then 0 else if i = 1 then 1 else 2
  have hz : 0 < Prune.mass q (P 0) := by
    by_cases he : ∀ i ∈ P 0, i = 0
    · have hlen := List.count_eq_length.mpr (show ∀ i ∈ P 0, (0 : Letter) = i from
        fun i hi => (he i hi).symm)
      exact (hm (Binary.pair_of_sole _ (by omega) he)).elim
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp he
      obtain ⟨hi,hn⟩ := Classical.not_imp.mp hi
      have hl := Prune.mass_member hi q
      exact Nat.lt_of_lt_of_le (show 0 < q i by unfold q; rw [ite_eq_right hn]; split <;> decide) hl
  have hd : Prune.Drift P q (Prune.mark 0) := by
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · change 2*0+1 ≤ Prune.mass q (P 0) ∧ 2*1 ≤ Prune.applyM P (Prune.mark 0) 0
      rw [Prune.applyM,Prune.mark_mass]; exact ⟨hz,h2⟩
    · simp [Prune.applyM,h.one,Prune.mass,q,Prune.mark]
    · simp [Prune.applyM,h.two,Prune.mass,q,Prune.mark]
  exact Prune.drift_unbounded hd (C := 2) (fun i => by unfold q; split; decide; split <;> decide)
    (i := 0) (by simp [Prune.mark])


theorem Radix.one_source (h : Radix P) (hc : (P 0).count 0 = 1) : HasClass P .III := by
  let Q := project P 2
  have hq : Q 1 = [2] := h.one
  have hs : Single Q 0 1 := ⟨rfl,by decide,by simp [hq],by change (P 0).count 0 % 2 = 1; rw [hc]⟩
  have ht : Realizes Q (Q 1) (atom false true) := realizes_project h.zero.2 h.active
  have up : HasClass Q .III := (one_line hs ht).1
  intro m
  exact ⟨fun ⟨w,hw⟩ => (up m).mp ⟨w,realizes_project h.zero.2 hw⟩,pulse_lower h.active⟩

def radixClass (P : Rules) : Label :=
  if 0 ∉ P 0 then Terminal.classify (project P 2)
  else if (P 0).count 0 = 1 ∨ P 0 = [0,0] then .III
  else Binary.binary (Prune.delete P 0)

theorem radix_correct (h : Radix P) : HasClass P (radixClass P) := by
  unfold radixClass
  split
  next hn =>
    have hv : 0 ∉ project P 2 1 := by change 0 ∉ P 1; simp [h.one]
    have hz : 0 ∉ project P 2 0 := hn
    exact (project_settled h.zero.2 (h.bounded hn) (Terminal.classify_correct rfl hv hz)).1
  next hn =>
    split
    next h0 =>
      rcases h0 with h0|h0
      · exact h.one_source h0
      apply pulse_table _ h.active
      intro i
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · apply atomic_of (a := false)
        rw [atom_false]; exact Binary.fixed_pair h0
      · exact atomic_of (a := true) h.active
      · apply atomic_of (a := false); rw [atom_false]; exact h.zero
    next h0 =>
      have hp := List.count_pos_iff.mpr (Classical.byContradiction hn)
      exact Prune.binary_reduction (h.unavailable (by omega) (fun he => h0 (.inr he)))

end ClockSpectra.NonErase
