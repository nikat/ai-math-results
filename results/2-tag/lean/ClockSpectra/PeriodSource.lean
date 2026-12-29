import ClockSpectra.PeriodSourceBound

/-!
# Input tests for periodic sources

Letter 0 is critical, letter 2 copies itself, and letter 1 is an
independent critical source or has no self-copy. A divergent source
reduces the problem to two letters. In every other case all three
production actions are graded and physically bounded.
-/
namespace ClockSpectra.PeriodSource
open Profile Same Extra

variable {P : Rules} {i j : Letter} {q : Nat}

theorem graded_source (h : Source P i j q) (hb : Bounded P (P i)) :
    Grade (op P true (P i)) (1-(q:Int)) := by
  have he : clone P j i = P i := by simp [clone,h.ne]
  have hb' : Bounded (clone P j) (clone P j i) := by
    obtain ⟨K,hK⟩ := hb
    rw [he]
    exact ⟨K,fun xs => by rw [h.same h.closed]; exact hK xs⟩
  have hg := Extra.grade h.base (by rw [he,h.two])
    (by rw [he,h.len]; exact Nat.succ_lt_succ h.large) hb'
  rw [he] at hg
  rw [h.action h.closed]
  exact hg.reindex (by rw [h.len]; omega)

abbrev Eligible (P : Rules) : Prop :=
  sourceTest P 0 1 = true ∧ diverges P 0 1 = false ∧
    ((P 1).count 1 = 0 ∨ (sourceTest P 1 0 = true ∧ diverges P 1 0 = false))

def admissible (P : Rules) : Bool := decide (Eligible P)

theorem first (h : admissible P = true) : Source P 0 1 (period P 0) :=
  test_source (by decide) (by decide) (by decide) (of_decide_eq_true h).1

theorem bounded (h : admissible P = true) : ∀ i, Bounded P (P i) := by
  have a := first h
  obtain ⟨_,hd,he⟩ := of_decide_eq_true h
  have ha := bounded_source a hd
  intro i
  rcases a.cover i with rfl|rfl|rfl
  · exact ha
  · rcases he with hb|⟨hb,hd'⟩
    · apply bounded_letters.mpr
      intro i hi
      rcases a.cover i with rfl|rfl|rfl
      · exact NonErase.source_bound ha
      · exact (List.count_eq_zero.mp hb hi).elim
      · exact NonErase.source_bound a.unit.bounded
    · exact bounded_source (test_source (by decide) (by decide) (by decide) hb) hd'
  · exact a.unit.bounded

theorem graded (h : admissible P = true) : ∀ i, ∃ j, Grade (op P true (P i)) j := by
  have a := first h
  have hb := bounded h
  intro i
  rcases a.cover i with rfl|rfl|rfl
  · exact ⟨_,graded_source a (hb 0)⟩
  · rcases (of_decide_eq_true h : Eligible P).2.2 with hz|⟨hs,_⟩
    · refine ⟨Extra.mass (period P 0) (P 1),grade_word _ (by simp [Extra.mass]) (Extra.mass_cons _) ?_⟩
      intro i hi
      rcases a.cover i with rfl|rfl|rfl
      · exact (a.gradeA (NonErase.source_bound (hb 0))).reindex (by simp [Extra.mass])
      · exact (List.count_eq_zero.mp hz hi).elim
      · exact a.gradeC.reindex (by simp [Extra.mass])
    · exact ⟨_,graded_source (test_source (by decide) (by decide) (by decide) hs) (hb 1)⟩
  · rw [a.copy]; exact ⟨_,a.gradeC⟩

def exclude (P : Rules) : Option Label :=
  if sourceTest P 0 1 && diverges P 0 1 then some (Binary.binary (Prune.delete P 0))
  else if sourceTest P 1 0 && diverges P 1 0 then some (Binary.binary (Prune.delete P 1))
  else none

theorem exclude_sound {c : Label} (h : exclude P = some c) : HasClass P c := by
  unfold exclude at h
  split at h
  next ha =>
    cases h
    obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp ha
    exact Prune.binary_reduction
      (divergent (test_source (by decide) (by decide) (by decide) hs) hd)
  next =>
    split at h
    next hb =>
      cases h
      obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp hb
      exact Prune.binary_reduction
        (divergent (test_source (by decide) (by decide) (by decide) hs) hd)
    next => contradiction

theorem complete (ha : sourceTest P 0 1 = true)
    (hb : (P 1).count 1 = 0 ∨ sourceTest P 1 0 = true)
    (hn : exclude P = none) : admissible P = true := by
  have hd : diverges P 0 1 = false := by
    cases h : diverges P 0 1
    · rfl
    · simp [exclude,ha,h] at hn
  apply decide_eq_true
  refine ⟨ha,hd,hb.imp_right ?_⟩
  intro hs
  refine ⟨hs,?_⟩
  cases h : diverges P 1 0
  · rfl
  · simp [exclude,hd,hs,h] at hn

end ClockSpectra.PeriodSource

