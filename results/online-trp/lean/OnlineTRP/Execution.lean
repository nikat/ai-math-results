module

public import OnlineTRP.Routes
public import OnlineTRP.Cut

/-!
# Depot phases

All appointments are in absolute time except for the tentative plan of a
phase. The plan is computed at H. Only its continuation past elapsed time
H/2 may depend on the later observations used to select the return time.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OnlineTRP

/-- Job labels come from a fixed universe. The actual input is a finite set.
The distance hypotheses are exactly the consequences of the metric used here. -/
structure Instance (J : Type*) (k : ℕ) where
  jobs : Finset J
  d : J → ℝ
  δ : J → J → ℝ
  w : J → ℝ
  a : J → ℝ
  hk : 0 < k
  hd : ∀ i, 0 ≤ d i
  hw : ∀ i, 0 < w i
  ha : ∀ i, 0 ≤ a i
  self : ∀ i, δ i i = 0
  symm : ∀ i j, δ i j = δ j i
  via : ∀ i j, δ i j ≤ d i + d j
  radial : ∀ i j, d i ≤ δ i j + d j

/-- The state retained between phases. -/
structure State (J : Type*) (k : ℕ) where
  H : ℝ
  done : Finset J
  P : Route J k

variable {J : Type*} {k : ℕ}

namespace Instance

def ofMetric {X : Type*} [PseudoMetricSpace X] (o : X) (pos : J → X)
    (jobs : Finset J) (w a : J → ℝ) (hk : 0 < k)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i) : Instance J k where
  jobs := jobs
  d i := dist o (pos i)
  δ i j := dist (pos i) (pos j)
  w := w
  a := a
  hk := hk
  hd _ := dist_nonneg
  hw := hw
  ha := ha
  self _ := dist_self _
  symm _ _ := dist_comm _ _
  via _ _ := dist_triangle_left _ _ _
  radial i j := by rw [add_comm]; exact dist_triangle_right _ _ _

variable (I : Instance J k) (S : State J k)

def τ (i : J) : ℝ := max (I.a i) (I.d i)

theorem hτ (i : J) : I.d i ≤ I.τ i := le_max_right _ _
theorem known (i : J) : I.a i ≤ I.τ i := le_max_left _ _
theorem τ_nonneg (i : J) : 0 ≤ I.τ i := (I.hd i).trans (I.hτ i)

def cost (P : Route J k) : ℝ := ∑ i ∈ I.jobs, I.w i * P.time i

/-- Lower bounds τ enforce both the release dates and travel from the depot. -/
def offline : Route J k :=
  chooseRoute k I.hk I.jobs I.τ I.δ (fun i x => I.w i * x)

theorem offline_optimal : I.offline.Optimal I.jobs I.τ I.δ (fun i x => I.w i * x) :=
  chooseRoute_optimal k I.hk _ _ _ _ (fun i _ => I.self i) (fun i _ j _ => I.symm i j)
    (fun i _ _ _ h => mul_le_mul_of_nonneg_left h (I.hw i).le)

theorem offline_valid : I.offline.Valid I.jobs I.τ I.δ := I.offline_optimal.1

theorem offline_min {P : Route J k} (hp : P.Valid I.jobs I.τ I.δ) :
    I.cost I.offline ≤ I.cost P := I.offline_optimal.2 P hp

/-- Any services obtained earlier than the marks only improve the cost. -/
theorem cost_bound {P : Route J k} {C : J → ℝ} (hc : ∀ i ∈ I.jobs, C i ≤ P.time i) :
    ∑ i ∈ I.jobs, I.w i * C i ≤ I.cost P :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (I.hw i).le

def Feasible : Prop :=
  0 < S.H ∧ S.done ⊆ I.jobs ∧ S.P.Returns S.done I.d I.δ S.H ∧
    ∀ i ∈ S.done, I.τ i ≤ S.P.time i

theorem ready_of_done (hs : I.Feasible S) (i : J) (hi : i ∈ S.done) : I.τ i ≤ S.H :=
  (hs.2.2.2 i hi).trans ((le_add_of_nonneg_right (I.hd i)).trans (hs.2.2.1.2 i hi))

def activations : Finset ℝ := (I.jobs.image I.τ).filter (0 < ·)

theorem mem_activations {x : ℝ} : x ∈ I.activations ↔ (∃ i ∈ I.jobs, I.τ i = x) ∧ 0 < x :=
  by simp [activations]

/-- If no positive activation occurs, every job is marked at zero. The
dummy clock 1 is used only to totalize the recursion in that case. -/
def start : State J k where
  H := if h : I.activations.Nonempty then I.activations.min' h else 1
  done := I.jobs.filter (fun i => I.τ i = 0)
  P := ⟨fun _ => ⟨0,I.hk⟩,fun _ => 0⟩

theorem mem_start (i : J) : i ∈ I.start.done ↔ i ∈ I.jobs ∧ I.τ i = 0 :=
  Finset.mem_filter

theorem clock_mem (h : I.activations.Nonempty) : I.start.H ∈ I.activations := by
  simp only [start, dite_eq_left h]
  exact Finset.min'_mem _ _

theorem start_pos : 0 < I.start.H := by
  by_cases h : I.activations.Nonempty
  · exact (I.mem_activations.mp (I.clock_mem h)).2
  · simp [start,h]

theorem start_first (i : J) (hi : i ∈ I.jobs) : I.τ i = 0 ∨ I.start.H ≤ I.τ i := by
  rcases (I.τ_nonneg i).eq_or_lt with h|h
  · exact .inl h.symm
  · have m : I.τ i ∈ I.activations := I.mem_activations.mpr ⟨⟨i,hi,rfl⟩,h⟩
    have n : I.activations.Nonempty := ⟨_,m⟩
    right
    simp only [start,dite_eq_left n]
    exact Finset.min'_le _ _ m

theorem start_feasible : I.Feasible I.start := by
  have d0 (i : J) (hi : i ∈ I.start.done) : I.d i = 0 :=
    le_antisymm ((I.hτ i).trans_eq ((I.mem_start i).mp hi).2) (I.hd i)
  refine ⟨I.start_pos, fun i hi => ((I.mem_start i).mp hi).1, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun i hi => (d0 i hi).le
  · intro i hi j hj _
    have h := I.via i j
    rw [d0 i hi, d0 j hj, zero_add] at h
    exact h.trans (abs_nonneg _)
  · intro i hi
    rw [d0 i hi,add_zero]
    exact I.start_pos.le
  · exact fun i hi => ((I.mem_start i).mp hi).2.le

variable [DecidableEq J]

def U : Finset J := I.jobs.filter (fun i => i ∉ S.done ∧ I.τ i ≤ S.H)
def N : Finset J := I.jobs.filter (fun i => S.H < I.τ i ∧ 100*I.τ i ≤ 127*S.H)

theorem mem_U (i : J) : i ∈ I.U S ↔ i ∈ I.jobs ∧ i ∉ S.done ∧ I.τ i ≤ S.H :=
  Finset.mem_filter
omit [DecidableEq J] in
theorem mem_N (i : J) :
    i ∈ I.N S ↔ i ∈ I.jobs ∧ S.H < I.τ i ∧ 100*I.τ i ≤ 127*S.H := Finset.mem_filter

def plan : Route J k :=
  chooseRoute k I.hk (I.U S) I.d I.δ (fun i c => I.w i * W S.H (I.d i) c)

theorem plan_optimal (hH : 0 ≤ S.H) :
    (I.plan S).Optimal (I.U S) I.d I.δ (fun i c => I.w i * W S.H (I.d i) c) :=
  chooseRoute_optimal k I.hk _ _ _ _ (fun i _ => I.self i) (fun i _ j _ => I.symm i j)
    (fun i _ _ _ h => mul_le_mul_of_nonneg_left (routeMono hH h) (I.hw i).le)

theorem plan_valid (hH : 0 ≤ S.H) : (I.plan S).Valid (I.U S) I.d I.δ :=
  (I.plan_optimal S hH).1

theorem plan_comparison (hH : 0 ≤ S.H) :
    ∑ i ∈ I.U S, I.w i * W S.H (I.d i) ((I.plan S).time i) ≤
    ∑ i ∈ I.U S, I.w i * W S.H (I.d i) (I.offline.time i) := by
  have hp := I.offline_valid.restrict (show I.U S ⊆ I.jobs from fun i hi =>
    ((I.mem_U S i).mp hi).1)
  exact (I.plan_optimal S hH).2 I.offline ⟨fun i hi => (I.hτ i).trans (hp.1 i hi),hp.2⟩

def R : ℝ := chooseCut (I.U S) (I.N S) I.w I.d (I.plan S).time I.τ S.H

theorem bounds (hH : 0 ≤ S.H) : 2*S.H ≤ I.R S ∧ I.R S ≤ 3*S.H := by
  have h := chooseCut_spec (U := I.U S) (N := I.N S) (e := I.τ) (c := (I.plan S).time)
    hH (fun i => (I.hw i).le) (fun i _ => I.hd i)
  exact ⟨h.1,h.2.1⟩

def M : Finset J := (I.U S).filter (fun i => mark S.H (I.R S) (I.d i) ((I.plan S).time i))

theorem mem_M (i : J) :
    i ∈ I.M S ↔ i ∈ I.U S ∧ mark S.H (I.R S) (I.d i) ((I.plan S).time i) :=
  Finset.mem_filter

def step : State J k :=
  ⟨I.R S,S.done ∪ I.M S,S.P.join (I.plan S) (I.M S) S.H⟩

theorem step_feasible (hs : I.Feasible S) : I.Feasible (I.step S) := by
  have hvisible : I.M S ⊆ I.U S := fun i hi => ((I.mem_M S i).mp hi).1
  have hu (i : J) (hi : i ∈ I.M S) := (I.mem_U S i).mp (hvisible hi)
  have hdis : Disjoint S.done (I.M S) := Finset.disjoint_left.mpr
    fun i hi hm => (hu i hm).2.1 hi
  have hval := I.plan_valid S hs.1.le
  have hr := (I.bounds S hs.1.le).1
  have hle : S.H ≤ I.R S := by linarith only [hr,hs.1]
  have hp := hs.2.2.1.join hval hvisible hdis
    (fun i hi => ((I.mem_M S i).mp hi).2.2) hle I.via hs.1.le
  refine ⟨hs.1.trans_le hle,Finset.union_subset hs.2.1 (fun i hi => (hu i hi).1),hp,?_⟩
  intro i hi
  change I.τ i ≤ (S.P.join (I.plan S) (I.M S) S.H).time i
  rcases Finset.mem_union.mp hi with hi|hi
  · rw [Route.join_time_of_notMem (Finset.disjoint_left.mp hdis hi)]
    exact hs.2.2.2 i hi
  · rw [Route.join_time_of_mem hi]
    exact (hu i hi).2.2.trans (le_add_of_nonneg_right ((I.hd i).trans (hval.1 i (hvisible hi))))

def run : ℕ → State J k
  | 0 => I.start
  | n+1 => I.step (run n)

theorem run_feasible (n : ℕ) : I.Feasible (I.run n) := by
  induction n with
  | zero => exact I.start_feasible
  | succ n ih => exact I.step_feasible _ ih

end Instance

end OnlineTRP
