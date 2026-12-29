module

public import OnlineTRP.Prefix

/-!
# Causality

The job universe is fixed. Inputs may differ in the number of jobs, their
data, and the metric on unreleased locations. Equal release histories through
the start of a phase force the same tentative plan. Equal histories through
the checkpoint force the same entire phase and next state.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP.Instance

variable {J : Type*} {k : ℕ}

/-- Equality of observable data through time t, including arrivals at t. -/
structure Agrees (I I' : Instance J k) (t : ℝ) : Prop where
  jobs : ∀ i, (i ∈ I.jobs ∧ I.a i ≤ t) ↔ (i ∈ I'.jobs ∧ I'.a i ≤ t)
  data : ∀ i ∈ I.jobs, I.a i ≤ t → I.a i = I'.a i ∧ I.d i = I'.d i ∧ I.w i = I'.w i
  dist : ∀ i ∈ I.jobs, I.a i ≤ t → ∀ j ∈ I.jobs, I.a j ≤ t → I.δ i j = I'.δ i j

variable {I I' : Instance J k} {t t' : ℝ}

namespace Agrees

theorem symm (h : I.Agrees I' t) : I'.Agrees I t := by
  refine ⟨fun i => (h.jobs i).symm,?_,?_⟩
  · intro i hi hx
    obtain ⟨hi,hx⟩ := (h.jobs i).mpr ⟨hi,hx⟩
    obtain ⟨a,d,w⟩ := h.data i hi hx
    exact ⟨a.symm,d.symm,w.symm⟩
  · intro i hi hx j hj hy
    obtain ⟨hi,hx⟩ := (h.jobs i).mpr ⟨hi,hx⟩
    obtain ⟨hj,hy⟩ := (h.jobs j).mpr ⟨hj,hy⟩
    exact (h.dist i hi hx j hj hy).symm

theorem mono (h : I.Agrees I' t) (ht : t' ≤ t) : I.Agrees I' t' := by
  refine ⟨?_,fun i hi hx => h.data i hi (hx.trans ht),
    fun i hi hx j hj hy => h.dist i hi (hx.trans ht) j hj (hy.trans ht)⟩
  intro i
  constructor
  · rintro ⟨hi,hx⟩
    exact ⟨((h.jobs i).mp ⟨hi,hx.trans ht⟩).1, (h.data i hi (hx.trans ht)).1.symm.le.trans hx⟩
  · rintro ⟨hi,hx⟩
    exact ⟨((h.jobs i).mpr ⟨hi,hx.trans ht⟩).1,
      (h.symm.data i hi (hx.trans ht)).1.symm.le.trans hx⟩

theorem activated (h : I.Agrees I' t) (i : J) (hi : i ∈ I.jobs) (hx : I.τ i ≤ t) :
    i ∈ I'.jobs ∧ I.τ i = I'.τ i ∧ I.d i = I'.d i ∧ I.w i = I'.w i := by
  have ha := (I.known i).trans hx
  obtain ⟨a,d,w⟩ := h.data i hi ha
  exact ⟨((h.jobs i).mp ⟨hi,ha⟩).1,by rw [τ,τ,a,d],d,w⟩

theorem zero_subset (h : I.Agrees I' 0) : I.start.done ⊆ I'.start.done := by
  intro i hi
  obtain ⟨hj,ht⟩ := (I.mem_start i).mp hi
  obtain ⟨hj',ht',_⟩ := h.activated i hj ht.le
  exact (I'.mem_start i).mpr ⟨hj',ht'.symm.trans ht⟩

theorem initial_marks (h : I.Agrees I' 0) : I.start.done = I'.start.done :=
  Finset.Subset.antisymm h.zero_subset h.symm.zero_subset

theorem activation (h : I.Agrees I' t) {x : ℝ} (hx : x ∈ I.activations) (ht : x ≤ t) :
    x ∈ I'.activations := by
  obtain ⟨⟨i,hi,he⟩,hp⟩ := I.mem_activations.mp hx
  obtain ⟨hi',he',_⟩ := h.activated i hi (he.le.trans ht)
  exact I'.mem_activations.mpr ⟨⟨i,hi',he'.symm.trans he⟩,hp⟩

theorem first_le {x : ℝ} (hx : x ∈ I.activations) : I.start.H ≤ x := by
  have hp : I.activations.Nonempty := ⟨x,hx⟩
  simp only [start,dite_eq_left hp]
  exact Finset.min'_le _ _ hx

/-- Waiting ends at the first positive activation, detected from the
history through that instant. -/
theorem start (h : I.Agrees I' I.start.H) (hp : I.activations.Nonempty) :
    I.start = I'.start := by
  have hm := h.activation (I.clock_mem hp) le_rfl
  have le := first_le hm
  have ge := first_le (h.symm.activation (I'.clock_mem ⟨_,hm⟩) le)
  have he := (h.mono I.start_pos.le).initial_marks
  exact congrArg₂ (fun x D => (⟨x,D,I.start.P⟩ : State J k)) (le_antisymm ge le) he

variable [DecidableEq J] {S : State J k}

theorem U_subset (h : I.Agrees I' S.H) : I.U S ⊆ I'.U S := by
  intro i hi
  obtain ⟨hj,hn,ht⟩ := (I.mem_U S i).mp hi
  obtain ⟨hj',he,_⟩ := h.activated i hj ht
  exact (I'.mem_U S i).mpr ⟨hj',hn,he.symm.le.trans ht⟩

theorem U (h : I.Agrees I' S.H) : I.U S = I'.U S :=
  Finset.Subset.antisymm h.U_subset h.symm.U_subset

theorem active_data (h : I.Agrees I' S.H) (i : J) (hi : i ∈ I.U S) :
    I.d i = I'.d i ∧ I.w i = I'.w i := by
  obtain ⟨hj,_,ht⟩ := (I.mem_U S i).mp hi
  exact (h.activated i hj ht).2.2

theorem active_dist (h : I.Agrees I' S.H) (i : J) (hi : i ∈ I.U S) (j : J) (hj : j ∈ I.U S) :
    I.δ i j = I'.δ i j := by
  obtain ⟨hi,_,ht⟩ := (I.mem_U S i).mp hi
  obtain ⟨hj,_,ht'⟩ := (I.mem_U S j).mp hj
  exact h.dist i hi ((I.known i).trans ht) j hj ((I.known j).trans ht')

theorem plan (h : I.Agrees I' S.H) : I.plan S = I'.plan S := by
  unfold Instance.plan
  rw [← h.U]
  refine chooseRoute_congr (fun i hi => (h.active_data i hi).1) h.active_dist ?_
  intro i hi
  obtain ⟨d,w⟩ := h.active_data i hi
  rw [d,w]

omit [DecidableEq J] in
theorem fresh_data (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) (i : J)
    (hi : i ∈ I.N S) :
    i ∈ I'.N S ∧ I.τ i = I'.τ i ∧ I.w i = I'.w i := by
  obtain ⟨hj,ht,he⟩ := (I.mem_N S i).mp hi
  obtain ⟨hj',eq,_,w⟩ := h.activated i hj (by linarith only [he,hH])
  exact ⟨(I'.mem_N S i).mpr (by rw [← eq]; exact ⟨hj',ht,he⟩),eq,w⟩

omit [DecidableEq J] in
theorem N (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) : I.N S = I'.N S :=
  Finset.Subset.antisymm (fun i hi => (h.fresh_data hH i hi).1)
    (fun i hi => (h.symm.fresh_data hH i hi).1)

omit [DecidableEq J] in
theorem before (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) : I.Agrees I' S.H :=
  h.mono (by linarith only [hH])

theorem cut (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) : I.R S = I'.R S := by
  have g := h.before hH
  unfold Instance.R
  rw [← g.U, ← h.N hH, ← g.plan]
  exact chooseCut_congr (fun i hi => (g.active_data i hi).2)
    (fun i hi => (h.fresh_data hH i hi).2.2)
    (fun i hi => (g.active_data i hi).1) (fun _ _ => rfl)
    (fun i hi => (h.fresh_data hH i hi).2.1)

theorem marks (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) : I.M S = I'.M S := by
  have g := h.before hH
  apply Finset.ext
  intro i
  rw [I.mem_M, I'.mem_M, ← g.U, ← h.cut hH, ← g.plan]
  by_cases hi : i ∈ I.U S
  · rw [(g.active_data i hi).1]
  · simp only [hi,false_and]

theorem step (h : I.Agrees I' (S.H + S.H/2)) (hH : 0 ≤ S.H) : I.step S = I'.step S := by
  unfold Instance.step
  rw [h.cut hH,h.marks hH,(h.before hH).plan]

/-- The previous checkpoint lies strictly before the next phase start. -/
theorem checkpoint (n : ℕ) :
    (I.run n).H + (I.run n).H/2 < (I.run (n+1)).H := by
  change (I.run n).H + (I.run n).H/2 < I.R (I.run n)
  have hH := (I.run_feasible n).1
  linarith only [hH,(I.bounds _ hH.le).1]

/-- Runs stay synchronized up through all decisions made from the same history. -/
theorem state (hp : I.activations.Nonempty) (n : ℕ) (h : I.Agrees I' (I.run n).H) :
    I.run n = I'.run n := by
  induction n with
  | zero => exact h.start hp
  | succ n ih =>
    have hc := h.mono (checkpoint n).le
    have hH := (I.run_feasible n).1.le
    rw [Instance.run,Instance.run,← ih (hc.before hH)]
    exact hc.step hH

/-- At phase start the entire tentative plan is determined. -/
theorem at_start (hp : I.activations.Nonempty) (n : ℕ) (h : I.Agrees I' (I.run n).H) :
    I.run n = I'.run n ∧ I.U (I.run n) = I'.U (I'.run n) ∧
      I.plan (I.run n) = I'.plan (I'.run n) := by
  rw [← h.state hp n]
  exact ⟨rfl,h.U,h.plan⟩

/-- By the checkpoint the stopping rule needs no further observations,
including in a phase that straddles several releases. -/
theorem at_checkpoint (hp : I.activations.Nonempty) (n : ℕ)
    (h : I.Agrees I' ((I.run n).H + (I.run n).H/2)) :
    I.U (I.run n) = I'.U (I'.run n) ∧ I.plan (I.run n) = I'.plan (I'.run n) ∧
    I.M (I.run n) = I'.M (I'.run n) ∧ I.R (I.run n) = I'.R (I'.run n) ∧
    I.run (n+1) = I'.run (n+1) := by
  have hH := (I.run_feasible n).1.le
  have g := h.before hH
  rw [show I.run (n+1) = I.step (I.run n) from rfl,
    show I'.run (n+1) = I'.step (I'.run n) from rfl,← g.state hp n]
  exact ⟨g.U,g.plan,h.marks hH,h.cut hH,h.step hH⟩

/-- Both the actual stopping times and the appointments traversed by each
server are fixed by the checkpoint history. -/
theorem execution (hp : I.activations.Nonempty) (n : ℕ)
    (h : I.Agrees I' ((I.run n).H + (I.run n).H/2)) :
    I.stop (I.run n) = I'.stop (I'.run n) ∧ I.visits (I.run n) = I'.visits (I'.run n) := by
  have hH := (I.run_feasible n).1.le
  have g := h.before hH
  rw [← g.state hp n]
  exact ⟨funext (I.stop_congr _ I' g.U g.plan (h.marks hH)),
    I.visits_congr _ I' g.U g.plan (h.marks hH)⟩

end Agrees

/-- There is no positive start to wait for precisely when the depot
appointments at time zero already solve the entire instance. -/
theorem no_phase : ¬ I.activations.Nonempty ↔ I.start.done = I.jobs := by
  constructor
  · intro hn
    refine Finset.Subset.antisymm I.start_feasible.2.1 ?_
    intro i hi
    refine (I.mem_start i).mpr ⟨hi,?_⟩
    rcases (I.τ_nonneg i).eq_or_lt with h|h
    · exact h.symm
    · exact False.elim (hn ⟨I.τ i, I.mem_activations.mpr ⟨⟨i,hi,rfl⟩,h⟩⟩)
  · rintro he ⟨x,hx⟩
    obtain ⟨⟨i,hi,eq⟩,hp⟩ := I.mem_activations.mp hx
    have h₀ := ((I.mem_start i).mp (he.symm ▸ hi)).2
    exact hp.ne (h₀.symm.trans eq)

end OnlineTRP.Instance

namespace OnlineTRP.Instance

variable {J : Type*} {k : ℕ} [DecidableEq J] (I : Instance J k)

/-- The appointment is either an initial depot mark, or a planned visit
on the portion actually followed by the specified server. -/
def Witnessed (n : ℕ) (i : J) (b : Fin k) (t : ℝ) : Prop :=
  (i ∈ I.start.done ∧ t = 0 ∧ b = ⟨0,I.hk⟩) ∨
  ∃ m < n, i ∈ I.visits (I.run m) ∧ (I.plan (I.run m)).srv i = b ∧
    t = (I.run m).H + (I.plan (I.run m)).time i

theorem witnessed (n : ℕ) {i : J} (hi : i ∈ (I.run n).done) :
    I.Witnessed n i ((I.run n).P.srv i) ((I.run n).P.time i) := by
  induction n with
  | zero => exact .inl ⟨hi,rfl,rfl⟩
  | succ n ih =>
    let S := I.run n
    change i ∈ S.done ∪ I.M S at hi
    change I.Witnessed (n+1) i ((S.P.join (I.plan S) (I.M S) S.H).srv i)
      ((S.P.join (I.plan S) (I.M S) S.H).time i)
    by_cases hm : i ∈ I.M S
    · rw [Route.join_srv_of_mem hm,Route.join_time_of_mem hm]
      exact .inr ⟨n,Nat.lt_succ_self n,I.marks_visited S hm,rfl,rfl⟩
    · rw [Route.join_srv_of_notMem hm,Route.join_time_of_notMem hm]
      rcases ih ((Finset.mem_union.mp hi).resolve_right hm) with h|⟨m,hlt,h⟩
      · exact .inl h
      · exact .inr ⟨m,Nat.lt_succ_of_lt hlt,h⟩

end OnlineTRP.Instance
