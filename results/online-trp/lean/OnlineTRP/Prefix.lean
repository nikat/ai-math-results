module

public import OnlineTRP.Execution

/-!
# Common prefix of all return decisions

On each server we keep following the appointments of the initial plan until
the checkpoint or the last marked appointment, whichever comes later.
At the checkpoint the entire traveled segment can still be retraced.
A later stop is an actual marked location with time for direct return.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP.Instance

variable {J : Type*} {k : ℕ} [DecidableEq J] (I : Instance J k) (S : State J k)

def stops (b : Fin k) : Finset ℝ :=
  insert (S.H/2) (((I.M S).filter (fun i => (I.plan S).srv i = b)).image (I.plan S).time)

theorem stops_ne (b : Fin k) : (I.stops S b).Nonempty :=
  ⟨S.H/2, Finset.mem_insert_self _ _⟩

def stop (b : Fin k) : ℝ := (I.stops S b).max' (I.stops_ne S b)

def visits : Finset J :=
  (I.U S).filter fun i => (I.plan S).time i ≤ I.stop S ((I.plan S).srv i)

theorem early_mark (hH : 0 ≤ S.H) {i : J} (hi : i ∈ I.U S)
    (ht : (I.plan S).time i ≤ S.H/2) : i ∈ I.M S := by
  have hd := (I.plan_valid S hH).1 i hi
  have hr := (I.bounds S hH).1
  refine (I.mem_M S i).mpr ⟨hi, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith only [ht,hH]) Bpos.le).trans
      (m_lower S.H (I.d i))
  · linarith only [ht, hd, hr]

theorem checkpoint_le_stop (b : Fin k) : S.H/2 ≤ I.stop S b :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem mark_before_stop {i : J} (hi : i ∈ I.M S) :
    (I.plan S).time i ≤ I.stop S ((I.plan S).srv i) := by
  unfold stop
  apply Finset.le_max'
  unfold stops
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩, rfl⟩

theorem marks_visited : I.M S ⊆ I.visits S := fun i hi =>
  Finset.mem_filter.mpr ⟨((I.mem_M S i).mp hi).1, I.mark_before_stop S hi⟩

/-- If the server stops at the checkpoint, reversing its full movement
takes at most the elapsed time. Otherwise its final appointment allows
a direct return. Both deadlines are relative to the phase start. -/
theorem stop_spec (hH : 0 ≤ S.H) (b : Fin k) :
    (I.stop S b = S.H/2 ∧ I.stop S b + I.stop S b ≤ I.R S - S.H) ∨
    (S.H/2 < I.stop S b ∧ ∃ j ∈ I.M S, (I.plan S).srv j = b ∧
      (I.plan S).time j = I.stop S b ∧ I.stop S b + I.d j ≤ I.R S - S.H) := by
  rcases (I.checkpoint_le_stop S b).eq_or_lt with h | h
  · exact Or.inl ⟨h.symm, by linarith only [h, (I.bounds S hH).1]⟩
  have hm : I.stop S b ∈ I.stops S b := Finset.max'_mem _ _
  have hn := (Finset.mem_insert.mp hm).resolve_left h.ne'
  obtain ⟨j, hj, ht⟩ := Finset.mem_image.mp hn
  obtain ⟨hj, hb⟩ := Finset.mem_filter.mp hj
  refine Or.inr ⟨h,j,hj,hb,ht,?_⟩
  rw [← ht]
  exact ((I.mem_M S j).mp hj).2.2

/-- All appointments up to the actual stop are valid in the original
plan. Their direct return distances also fit before the next start. -/
theorem prefix_returns (hH : 0 ≤ S.H) :
    (I.plan S).Returns (I.visits S) I.d I.δ (I.R S - S.H) := by
  have hp := I.plan_valid S hH
  refine ⟨hp.restrict (Finset.filter_subset _ _), ?_⟩
  intro i hi
  obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
  rcases I.stop_spec S hH ((I.plan S).srv i) with h | ⟨_,j,hj,hb,he,hr⟩
  · linarith only [ht,h.2,hp.1 i hi]
  · have hu := ((I.mem_M S j).mp hj).1
    have leg := hp.leg hi hu hb.symm (ht.trans_eq he.symm)
    linarith only [leg, I.radial i j, he, hr]

theorem stop_congr (I' : Instance J k) (_hu : I.U S = I'.U S)
    (hp : I.plan S = I'.plan S) (hm : I.M S = I'.M S) (b : Fin k) :
    I.stop S b = I'.stop S b := by
  have hs : I.stops S b = I'.stops S b := by simp only [stops, hp, hm]
  exact le_antisymm (Finset.le_max' _ _ (hs ▸ Finset.max'_mem _ (I.stops_ne S b)))
    (Finset.le_max' _ _ (hs.symm ▸ Finset.max'_mem _ (I'.stops_ne S b)))

theorem visits_congr (I' : Instance J k) (hu : I.U S = I'.U S)
    (hp : I.plan S = I'.plan S) (hm : I.M S = I'.M S) :
    I.visits S = I'.visits S := by
  simp only [visits, hu, hp, I.stop_congr S I' hu hp hm]

end OnlineTRP.Instance
