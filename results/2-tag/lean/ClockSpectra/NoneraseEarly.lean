import ClockSpectra.NonerasePair
import ClockSpectra.Eraser

/-! Early decisions for a closed singleton. After an inconclusive result
both productive projected orbits are provably bounded. -/
namespace ClockSpectra.NonErase
open Profile
variable {P : Rules} {e : Fin 3}

def pureOdd (P : Rules) (e : Letter) : Bool :=
  (Prune.letters 3).any fun i => parity (P i) && (P i).all fun j => decide (j = e)

theorem pureOdd_iff : pureOdd P e = true ↔
    ∃ i, parity (P i) = true ∧ ∀ j ∈ P i, j = e := by
  simp [pureOdd,List.any_eq_true,Prune.mem_letters,List.all_eq_true]

theorem singleton_pulse (he : P e = [e,e]) (hp : pureOdd P e = true) :
    ∃ i, Realizes P (P i) pulse := by
  obtain ⟨i,hi,hh⟩ := pureOdd_iff.mp hp
  have hs (w : List Letter) (hw : ∀ j ∈ w, j = e) (x) : Realizes P (sweep P x w) zero := by
    induction w generalizing x with
    | nil => exact realizes_nil P
    | cons j w ih =>
      have h := ih (fun k hk => hw k (by simp [hk]))
      rw [hw j (by simp)]
      cases x
      · exact realizes_add (Binary.fixed_pair he) (h true)
      · exact h false
  exact ⟨i,realizes_iff.mpr ⟨hi,fun x => hs _ hh x⟩⟩

def projectedClass (P : Rules) (e : Fin 3) := Eraser.withEraser (project P e) e

theorem projectedClass_correct (P : Rules) (e : Fin 3) :
    HasClass (project P e) (projectedClass P e) :=
  (Eraser.withEraser_correct (project P e) (e := e) (by simp [project])).1

theorem project_upper (he : P e = [e,e]) (m : Mask) (hm : spectrum P m) :
    space (projectedClass P e) m := by
  obtain ⟨u,hu⟩ := hm
  exact (projectedClass_correct P e m).mp ⟨u,realizes_project (Binary.fixed_pair he).2 hu⟩

theorem avoidEdge (h : Prune.removeOne P = none) {i j : Fin 3} (hne : i ≠ j)
    (hi : 2 ≤ (P i).count i) (hj : 2 ≤ (P j).count j) : j ∉ P i := by
  intro hmem
  have hp := List.find?_eq_none.mp h i (Prune.mem_letters i)
  exact hp (Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨j,Prune.mem_letters j,decide_eq_true ⟨hne,.inr ⟨hi,hj,hmem⟩⟩⟩)))

private theorem delete_case (he : P e = [e,e]) (hn : Prune.removeOne P = none)
    {i j : Fin 3} (_hi : e ≠ i) (hj : j ≠ i) (ne : j ≠ e)
    (cv : ∀ k, k = i ∨ k = j ∨ k = e) :
    let Q := project P e
    let a := Prune.rename i j
    let D := Prune.delete Q i
    Binary.erasing D a = .II ∨ (Binary.erasing D a = .III ∧ pureOdd P e = true) := by
  intro Q a D
  have hj' : Prune.keep i a = j := Prune.keep_rename i j hj
  have he' : Q j = P j := ite_eq_right ne
  have eq : D a = if i ∈ P j then [a,a,a] else (P j).map (Prune.rename i) := by
    unfold D Prune.delete
    rw [hj',he']
  by_cases hmem : i ∈ P j
  · left
    unfold Binary.erasing
    rw [eq,ite_eq_left hmem]; simp
  rw [ite_eq_right hmem] at eq
  have hct : (D a).count a = (P j).count j := by
    rw [eq]
    have aux (w : List Letter) (h : i ∉ w) :
        (w.map (Prune.rename i)).count a = w.count j := by
      induction w with
      | nil => rfl
      | cons k w ih =>
        simp only [List.mem_cons,not_or] at h
        have heq : Prune.rename i k = a ↔ k = j := by
          constructor
          · intro hak
            exact (Prune.keep_rename i k (Ne.symm h.1)).symm.trans
              ((congrArg (Prune.keep i) hak).trans hj')
          · rintro rfl; rfl
        simp [List.count_cons,beq_iff_eq,heq,ih h.2]
    exact aux _ hmem
  have hp : parity (D a) = parity (P j) := by simp [parity,eq]
  unfold Binary.erasing
  rw [hp,hct]
  split
  next odd =>
    split
    next hz =>
      right
      refine ⟨rfl,pureOdd_iff.mpr ⟨j,odd,fun k hk => ?_⟩⟩
      rcases cv k with e|e|e
      · exact (hmem (e ▸ hk)).elim
      · exact (List.count_eq_zero.mp hz (e ▸ hk)).elim
      · exact e
    next =>
      split
      next hc =>
        have hn' := avoidEdge hn ne (Nat.le_of_eq hc.symm) (by simp [he])
        have all (k) (hk : k ∈ P j) : j = k := by
          rcases cv k with e|e|e
          · exact (hmem (e ▸ hk)).elim
          · exact e.symm
          · exact (hn' (e ▸ hk)).elim
        have hl := List.count_eq_length.mpr all
        simp [parity] at odd
        omega
      next => exact .inl rfl
  next => exact .inl rfl


theorem reduced_of_unbounded (he : P e = [e,e]) (hn : Prune.removeOne P = none)
    {i : Fin 3} (hi : ¬Bounded (project P e) [i]) :
    projectedClass P e = .II ∨ (projectedClass P e = .III ∧ pureOdd P e = true) := by
  have hh : project P e e = [] := by simp [project]
  have ne : e ≠ i := fun eq => hi (eq ▸ Prune.eraser_bounded hh)
  obtain ⟨j,hj,hk,cv⟩ := (by decide :
    ∀ i e : Fin 3, e ≠ i → ∃ j, j ≠ i ∧ j ≠ e ∧ ∀ k, k = i ∨ k = j ∨ k = e) i e ne
  let a := Prune.rename i j
  let b := Prune.rename i e
  let Q := project P e
  let D := Prune.delete Q i
  have ha : Prune.keep i a = j := Prune.keep_rename i _ hj
  have hb : Prune.keep i b = e := Prune.keep_rename i _ ne
  have hne : a ≠ b := fun h => hk (ha.symm.trans ((congrArg (Prune.keep i) h).trans hb))
  have cov : ∀ x, x = a ∨ x = b := by intro x; omega
  have h0 : D b = [] := by
    unfold D Prune.delete
    rw [hb,show Q e = [] from hh]; rfl
  have hc : HasClass Q (Binary.erasing D a) :=
    Prune.lift_class hi (Binary.erasing_correct hne cov h0)
  obtain ⟨c,_,hu⟩ := classification_three Q
  have eq := (hu _ (projectedClass_correct P e)).trans (hu _ hc).symm
  rw [eq]
  exact delete_case he hn ne hj hk cv

def early (P : Rules) (e : Letter) : Option Label :=
  match Prune.removeOne P with
  | some i => some (Binary.binary (Prune.delete P i))
  | none =>
    if projectedClass P e = .II then some .II
    else if projectedClass P e = .III ∧ pureOdd P e then some .III
    else none

theorem early_sound (he : P e = [e,e]) {c : Label} (h : early P e = some c) :
    HasClass P c := by
  unfold early at h
  split at h
  next i hi =>
    cases h
    exact Prune.binary_reduction (Prune.removeOne_sound hi)
  next =>
    split at h
    next h2 =>
      cases h
      apply Binary.classII (Binary.pulse_of_zero (Binary.fixed_pair he))
      intro m hm
      have hu := project_upper he m hm
      rw [h2] at hu
      exact hu 0
    next =>
      split at h
      next h3 =>
        cases h
        obtain ⟨i,hi⟩ := singleton_pulse he h3.2
        refine fun m => ⟨fun hm => ?_,pulse_lower hi⟩
        have hu := project_upper he m hm
        rw [h3.1] at hu
        exact hu
      next => contradiction

theorem early_none (he : P e = [e,e]) (h : early P e = none) :
    ∀ i, Bounded (project P e) [i] := by
  intro i
  apply Classical.byContradiction
  intro hi
  unfold early at h
  split at h
  · contradiction
  next hn =>
    rcases reduced_of_unbounded he hn hi with h2|h3
    · simp [h2] at h
    · simp [h3.1,h3.2] at h

end ClockSpectra.NonErase
