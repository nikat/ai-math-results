module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

/-!
# Metric routes, minimization and return feasibility

An appointment specifies a server and time for each job. Only the entries on the
finite job set matter. On one server, scheduling the appointments in time order
gives travel legs of length at most the available time. Equal times can only occur
at zero distance. This representation allows arbitrary waiting times, including
those in an offline solution. A finite family of schedules without inserted waits
suffices to minimize every nondecreasing sum of arrival costs.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace OnlineTRP

/-- Service assignments. Entries outside the current job set are immaterial. -/
structure Route (J : Type*) (k : ℕ) where
  srv : J → Fin k
  time : J → ℝ

variable {J : Type*} {k : ℕ}

/-- Every appointment is reachable from the depot, and each pair in
time order on a common server is separated by at least its metric distance. -/
def Route.Valid (P : Route J k) (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ) : Prop :=
  (∀ i ∈ U, d i ≤ P.time i) ∧
  ∀ i ∈ U, ∀ j ∈ U, P.srv i = P.srv j → δ i j ≤ |P.time i - P.time j|

/-- Return to the depot is possible by a common deadline. -/
def Route.Returns (P : Route J k) (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ)
    (H : ℝ) : Prop :=
  P.Valid U d δ ∧ ∀ i ∈ U, P.time i + d i ≤ H

theorem Route.Valid.restrict {P : Route J k} {U V : Finset J}
    {d : J → ℝ} {δ : J → J → ℝ} (hp : P.Valid U d δ) (hs : V ⊆ U) :
    P.Valid V d δ :=
  ⟨fun i hi => hp.1 i (hs hi), fun i hi j hj => hp.2 i (hs hi) j (hs hj)⟩

theorem Route.Valid.leg {P : Route J k} {U : Finset J} {d : J → ℝ} {δ : J → J → ℝ}
    (hp : P.Valid U d δ) {i j : J} (hi : i ∈ U) (hj : j ∈ U)
    (he : P.srv i = P.srv j) (hle : P.time i ≤ P.time j) :
    P.time i + δ i j ≤ P.time j := by
  have h := hp.2 i hi j hj he
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  exact (le_sub_iff_add_le'.mp h)

theorem metric_routes {X : Type*} [PseudoMetricSpace X] (o : X) (x : J → X) :
    (∀ i, 0 ≤ dist o (x i)) ∧ (∀ i, dist (x i) (x i) = 0) ∧
    (∀ i j, dist (x i) (x j) = dist (x j) (x i)) ∧
    (∀ i j, dist (x i) (x j) ≤ dist o (x i) + dist o (x j)) :=
  ⟨fun _ => dist_nonneg, fun _ => dist_self _, fun _ _ => dist_comm _ _,
    fun _ _ => dist_triangle_left _ _ _⟩

section Join

variable [DecidableEq J]

def Route.join (P Q : Route J k) (V : Finset J) (H : ℝ) : Route J k :=
  ⟨fun i => if i ∈ V then Q.srv i else P.srv i,
    fun i => if i ∈ V then H + Q.time i else P.time i⟩

variable {P Q : Route J k} {U A V : Finset J} {H R : ℝ} {d : J → ℝ} {δ : J → J → ℝ}

@[simp] theorem Route.join_time_of_mem {i : J} (hi : i ∈ V) :
    (P.join Q V H).time i = H + Q.time i := ite_eq_left hi
@[simp] theorem Route.join_srv_of_mem {i : J} (hi : i ∈ V) :
    (P.join Q V H).srv i = Q.srv i := ite_eq_left hi
@[simp] theorem Route.join_time_of_notMem {i : J} (hi : i ∉ V) :
    (P.join Q V H).time i = P.time i := ite_eq_right hi
@[simp] theorem Route.join_srv_of_notMem {i : J} (hi : i ∉ V) :
    (P.join Q V H).srv i = P.srv i := ite_eq_right hi

theorem Route.Returns.join (hp : P.Returns U d δ H) (hq : Q.Valid A d δ)
    (sub : V ⊆ A) (dis : Disjoint U V) (hr : ∀ i ∈ V, Q.time i + d i ≤ R-H)
    (le : H ≤ R) (via : ∀ i j, δ i j ≤ d i + d j) (hH : 0 ≤ H) :
    (P.join Q V H).Returns (U ∪ V) d δ R := by
  have hn : ∀ i ∈ U, i ∉ V := fun _ hi => Finset.disjoint_left.mp dis hi
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [Route.join_time_of_notMem (hn i hi)]
      exact hp.1.1 i hi
    · rw [Route.join_time_of_mem hi]
      exact (hq.1 i (sub hi)).trans (le_add_of_nonneg_left hH)
  · intro i hi j hj e
    rcases Finset.mem_union.mp hi with hi|hi <;>
      rcases Finset.mem_union.mp hj with hj|hj
    · rw [Route.join_time_of_notMem (hn i hi), Route.join_time_of_notMem (hn j hj)]
      rw [Route.join_srv_of_notMem (hn i hi), Route.join_srv_of_notMem (hn j hj)] at e
      exact hp.1.2 i hi j hj e
    · rw [Route.join_time_of_notMem (hn i hi), Route.join_time_of_mem hj, abs_sub_comm]
      exact (via i j).trans (le_trans (by linarith [hp.2 i hi, hq.1 j (sub hj)]) (le_abs_self _))
    · rw [Route.join_time_of_mem hi, Route.join_time_of_notMem (hn j hj)]
      exact (via i j).trans (le_trans (by linarith [hp.2 j hj, hq.1 i (sub hi)]) (le_abs_self _))
    · rw [Route.join_time_of_mem hi, Route.join_time_of_mem hj, add_sub_add_left_eq_sub]
      rw [Route.join_srv_of_mem hi, Route.join_srv_of_mem hj] at e
      exact hq.2 i (sub hi) j (sub hj) e
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [Route.join_time_of_notMem (hn i hi)]
      exact (hp.2 i hi).trans le
    · rw [Route.join_time_of_mem hi]
      linarith [hr i hi]

end Join

/-- Assign one more job, after the other jobs on its chosen server. -/
def arrivals (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ)
    (j : J) (w : Fin k) (P : Route J k) : Finset ℝ :=
  insert (d j) ((U.filter (fun i => P.srv i = w)).image (fun i => P.time i + δ i j))

def lastTime (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ)
    (j : J) (w : Fin k) (P : Route J k) : ℝ :=
  (arrivals U d δ j w P).max' ⟨d j, Finset.mem_insert_self _ _⟩

def addJob (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ)
    (j : J) (w : Fin k) (P : Route J k) : Route J k :=
  ⟨fun i => if i = j then w else P.srv i,
    fun i => if i = j then lastTime U d δ j w P else P.time i⟩

private theorem addJob_valid (U : Finset J) (d : J → ℝ) (δ : J → J → ℝ)
    (j : J) (w : Fin k) (P : Route J k) (hne : j ∉ U)
    (hp : P.Valid U d δ) (hzero : δ j j = 0)
    (hsymm : ∀ i ∈ U, δ j i = δ i j) :
    (addJob U d δ j w P).Valid (insert j U) d δ := by
  have hlast : d j ≤ lastTime U d δ j w P :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hleg : ∀ i ∈ U, P.srv i = w →
      δ i j ≤ |P.time i - lastTime U d δ j w P| := by
    intro i hi he
    have h : P.time i + δ i j ≤ lastTime U d δ j w P :=
      by
        apply Finset.le_max' (arrivals U d δ j w P)
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,he⟩, rfl⟩
    rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr h).trans (le_abs_self _)
  have neq : ∀ i ∈ U, i ≠ j := fun _ hi h => hne (h ▸ hi)
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [addJob, ↓reduceIte] using hlast
    · simpa only [addJob, ite_eq_right (neq i hi)] using hp.1 i hi
  · intro i hi l hl he
    rcases Finset.mem_insert.mp hi with hi | hi <;>
      rcases Finset.mem_insert.mp hl with hl | hl
    · subst i; subst l
      rw [hzero]
      exact abs_nonneg _
    · subst i
      simp only [addJob, ↓reduceIte, ite_eq_right (neq l hl)] at he ⊢
      rw [hsymm l hl, abs_sub_comm]
      exact hleg l hl he.symm
    · subst l
      simp only [addJob, ↓reduceIte, ite_eq_right (neq i hi)] at he ⊢
      exact hleg i hi he
    · simp only [addJob, ite_eq_right (neq i hi), ite_eq_right (neq l hl)] at he ⊢
      exact hp.2 i hi l hl he

def enumerateRoutes (k : ℕ) (hk : 0 < k) (d : J → ℝ) (δ : J → J → ℝ) :
    ℕ → Finset J → Finset (Route J k)
  | 0, _ => {⟨fun _ => ⟨0, hk⟩, fun _ => 0⟩}
  | n+1, U => U.biUnion fun j =>
      Finset.univ.biUnion fun w : Fin k =>
        (enumerateRoutes k hk d δ n (U.erase j)).image (addJob (U.erase j) d δ j w)

/-- Nonemptiness of the feasible set for every nonzero fleet. -/
theorem exists_valid (k : ℕ) (hk : 0 < k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ)
    (self : ∀ i ∈ U, δ i i = 0)
    (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i) :
    ∃ P : Route J k, P.Valid U d δ := by
  induction U using Finset.induction_on with
  | empty => exact ⟨⟨fun _ => ⟨0, hk⟩, fun _ => 0⟩, by simp [Route.Valid]⟩
  | @insert j U hj ih =>
    have sub := Finset.subset_insert j U
    obtain ⟨P, hp⟩ := ih (fun i hi => self i (sub hi))
      (fun i hi l hl => symm i (sub hi) l (sub hl))
    exact ⟨_, addJob_valid U d δ j ⟨0,hk⟩ P hj hp (self j (Finset.mem_insert_self _ _))
      (fun i hi => symm j (Finset.mem_insert_self _ _) i (sub hi))⟩

/-- For each feasible assignment, one of the finitely many schedules generated
by appending a last job reaches every job no later on the same server. -/
private theorem tighten (k : ℕ) (hk : 0 < k) (d : J → ℝ) (δ : J → J → ℝ)
    (P : Route J k) (n : ℕ) (U : Finset J) (hc : U.card = n)
    (self : ∀ i ∈ U, δ i i = 0) (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i)
    (hp : P.Valid U d δ) :
    ∃ Q ∈ enumerateRoutes k hk d δ n U, Q.Valid U d δ ∧
      ∀ i ∈ U, Q.srv i = P.srv i ∧ Q.time i ≤ P.time i := by
  induction n generalizing U with
  | zero =>
    rw [Finset.card_eq_zero.mp hc]
    simp [enumerateRoutes, Route.Valid]
  | succ n ih =>
    obtain ⟨j, hj, hmax⟩ := U.exists_max_image P.time
      (Finset.card_pos.mp (hc ▸ Nat.succ_pos _))
    let A := U.erase j
    have sub : A ⊆ U := Finset.erase_subset j U
    have ca : A.card = n := by rw [Finset.card_erase_of_mem hj, hc, Nat.succ_sub_one]
    obtain ⟨Q,hQ,valid,earlier⟩ := ih A ca (fun i hi => self i (sub hi))
      (fun i hi l hl => symm i (sub hi) l (sub hl)) (hp.restrict sub)
    have last : lastTime A d δ j (P.srv j) Q ≤ P.time j := by
      apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hp.1 j hj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hi, hw⟩ := Finset.mem_filter.mp hi
        obtain ⟨hs, ht⟩ := earlier i hi
        exact le_trans (add_le_add_left ht _) (hp.leg (sub hi) hj (hs.symm.trans hw)
          (hmax i (sub hi)))
    refine ⟨addJob A d δ j (P.srv j) Q, ?_, ?_, ?_⟩
    · rw [enumerateRoutes]
      exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
        ⟨P.srv j,Finset.mem_univ _, Finset.mem_image.mpr ⟨Q,hQ,rfl⟩⟩⟩
    · have h := addJob_valid A d δ j (P.srv j) Q (Finset.notMem_erase _ _) valid
        (self j hj) (fun i hi => symm j hj i (sub hi))
      rwa [show insert j A = U from Finset.insert_erase hj] at h
    · intro i hi
      by_cases lij : i = j
      · subst i
        simpa [addJob] using last
      · simpa [addJob, lij] using earlier i (Finset.mem_erase.mpr ⟨lij,hi⟩)

def Route.Optimal (P : Route J k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ) (f : J → ℝ → ℝ) : Prop :=
  P.Valid U d δ ∧ ∀ Q : Route J k, Q.Valid U d δ →
    ∑ i ∈ U, f i (P.time i) ≤ ∑ i ∈ U, f i (Q.time i)

private theorem exists_optimal (k : ℕ) (hk : 0 < k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ) (f : J → ℝ → ℝ)
    (self : ∀ i ∈ U, δ i i = 0) (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i)
    (mono : ∀ i ∈ U, Monotone (f i)) :
    ∃ P ∈ enumerateRoutes k hk d δ U.card U, P.Optimal U d δ f := by
  let S := (enumerateRoutes k hk d δ U.card U).filter (fun P => P.Valid U d δ)
  obtain ⟨Q,hQ⟩ := exists_valid k hk U d δ self symm
  obtain ⟨T,hT,vT,_⟩ := tighten k hk d δ Q U.card U rfl self symm hQ
  obtain ⟨P,hP,best⟩ := S.exists_min_image (fun R => ∑ i ∈ U, f i (R.time i))
    ⟨T, Finset.mem_filter.mpr ⟨hT,vT⟩⟩
  refine ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2, ?_⟩
  intro R hR
  obtain ⟨T',hT',vT',earlier⟩ := tighten k hk d δ R U.card U rfl self symm hR
  refine le_trans (best T' (Finset.mem_filter.mpr ⟨hT',vT'⟩)) ?_
  exact Finset.sum_le_sum fun i hi => mono i hi (earlier i hi).2

/-- A fixed tie-breaking choice over a finite set of schedules. -/
def selectCandidate (k : ℕ) (hk : 0 < k) (U : Finset J) (d : J → ℝ)
    (δ : J → J → ℝ) (f : J → ℝ → ℝ) : Route J k :=
  letI : Nonempty (Route J k) := ⟨⟨fun _ => ⟨0,hk⟩, fun _ => 0⟩⟩
  Classical.epsilon fun P =>
    P ∈ enumerateRoutes k hk d δ U.card U ∧ P.Optimal U d δ f

/-- Mask every input outside the visible job set before applying the tie-break. -/
def chooseRoute (k : ℕ) (hk : 0 < k) (U : Finset J) (d : J → ℝ)
    (δ : J → J → ℝ) (f : J → ℝ → ℝ) : Route J k :=
  selectCandidate k hk U (fun i => if i ∈ U then d i else 0)
    (fun i j => if i ∈ U ∧ j ∈ U then δ i j else 0)
    (fun i => if i ∈ U then f i else fun _ => 0)

theorem chooseRoute_congr {k : ℕ} {hk : 0 < k} {U : Finset J}
    {d d' : J → ℝ} {δ δ' : J → J → ℝ} {f f' : J → ℝ → ℝ}
    (hd : ∀ i ∈ U, d i = d' i) (hδ : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ' i j)
    (hf : ∀ i ∈ U, f i = f' i) :
    chooseRoute k hk U d δ f = chooseRoute k hk U d' δ' f' := by
  unfold chooseRoute
  congr 1
  · funext i
    by_cases hi : i ∈ U
    · simp [hi, hd i hi]
    · simp [hi]
  · funext i j
    by_cases h : i ∈ U ∧ j ∈ U
    · simp [h.1, h.2, hδ i h.1 j h.2]
    · simp [h]
  · funext i
    by_cases hi : i ∈ U
    · simp [hi, hf i hi]
    · simp [hi]

theorem chooseRoute_optimal (k : ℕ) (hk : 0 < k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ) (f : J → ℝ → ℝ)
    (self : ∀ i ∈ U, δ i i = 0) (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i)
    (mono : ∀ i ∈ U, Monotone (f i)) :
    (chooseRoute k hk U d δ f).Optimal U d δ f := by
  let d' := fun i => if i ∈ U then d i else 0
  let δ' := fun i j => if i ∈ U ∧ j ∈ U then δ i j else 0
  let f' := fun i => if i ∈ U then f i else fun _ => 0
  have val (P : Route J k) : P.Valid U d' δ' ↔ P.Valid U d δ := by
    constructor
    · intro hp
      exact ⟨fun i hi => by simpa [d',hi] using hp.1 i hi,
        fun i hi j hj he => by simpa [δ',hi,hj] using hp.2 i hi j hj he⟩
    · intro hp
      exact ⟨fun i hi => by simpa [d',hi] using hp.1 i hi,
        fun i hi j hj he => by simpa [δ',hi,hj] using hp.2 i hi j hj he⟩
  have cost (P : Route J k) :
      ∑ i ∈ U, f' i (P.time i) = ∑ i ∈ U, f i (P.time i) :=
    Finset.sum_congr rfl (fun i hi => by simp [f',hi])
  have op : (chooseRoute k hk U d δ f).Optimal U d' δ' f' := by
    let : Nonempty (Route J k) := ⟨⟨fun _ => ⟨0,hk⟩, fun _ => 0⟩⟩
    exact (Classical.epsilon_spec (exists_optimal k hk U d' δ' f'
      (fun i hi => by simp [δ',hi,self i hi])
      (fun i hi j hj => by simp [δ',hi,hj,symm i hi j hj])
      (fun i hi => by simpa [f',hi] using mono i hi))).2
  refine ⟨(val _).mp op.1, ?_⟩
  intro Q hQ
  rw [← cost, ← cost Q]
  exact op.2 Q ((val Q).mpr hQ)

theorem chooseRoute_valid (k : ℕ) (hk : 0 < k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ) (f : J → ℝ → ℝ)
    (self : ∀ i ∈ U, δ i i = 0) (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i)
    (mono : ∀ i ∈ U, Monotone (f i)) :
    (chooseRoute k hk U d δ f).Valid U d δ :=
  (chooseRoute_optimal k hk U d δ f self symm mono).1

theorem chooseRoute_min (k : ℕ) (hk : 0 < k) (U : Finset J)
    (d : J → ℝ) (δ : J → J → ℝ) (f : J → ℝ → ℝ)
    (self : ∀ i ∈ U, δ i i = 0) (symm : ∀ i ∈ U, ∀ j ∈ U, δ i j = δ j i)
    (mono : ∀ i ∈ U, Monotone (f i)) (P : Route J k) (hP : P.Valid U d δ) :
    ∑ i ∈ U, f i ((chooseRoute k hk U d δ f).time i) ≤ ∑ i ∈ U, f i (P.time i) :=
  (chooseRoute_optimal k hk U d δ f self symm mono).2 P hP

end OnlineTRP
