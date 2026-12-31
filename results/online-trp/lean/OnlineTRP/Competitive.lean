module

public import OnlineTRP.Numerical
public import OnlineTRP.Execution
public import OnlineTRP.Accounting
public import OnlineTRP.Average

/-!
# From the cut laws to termination and the cost bound

The actual algorithm uses no probability law. A law is used only in the
proof that the score of the deterministic finite maximizer is nonnegative.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP.Instance

variable {J : Type*} {k : ℕ} (I : Instance J k) [DecidableEq J]

theorem score_nonneg (S : State J k) (hH : 0 < S.H) (law : HasCutLaws) :
    0 ≤ score (I.U S) (I.N S) I.w I.d (I.plan S).time I.τ S.H (I.R S) := by
  obtain ⟨R,h₁,h₂,hscore⟩ := exists_good_cut (I.U S) (I.N S) I.w I.d
    (I.plan S).time I.τ S.H hH (fun i => (I.hw i).le)
    (fun i hi => ⟨I.hd i,(I.hτ i).trans ((I.mem_U S i).mp hi).2.2,
      (I.plan_valid S hH.le).1 i hi⟩)
    (fun i hi => ((I.mem_N S i).mp hi).2.1) law
  have h := chooseCut_spec (U := I.U S) (N := I.N S) (e := I.τ) (c := (I.plan S).time)
    hH.le (fun i => (I.hw i).le) (fun i _ => I.hd i)
  exact hscore.trans (h.2.2.1 R h₁ h₂)

theorem nonneg (law : HasCutLaws) (n : ℕ) :
    0 ≤ credit I.jobs (I.run n).done I.w I.d I.τ I.offline.time (I.run n).H (I.run n).P := by
  induction n with
  | zero =>
    exact credit_initial (I.mem_start) (fun _ => rfl) I.start_first I.start_pos.le
      (fun i => (I.hw i).le) I.hτ I.offline_valid.1
  | succ n ih =>
    have hf := I.run_feasible n
    have hr := I.bounds (I.run n) hf.1.le
    exact ih.trans (sub_nonneg.mp ((I.score_nonneg _ hf.1 law).trans (credit_step (I.mem_U _) (I.mem_N _) (I.mem_M _) hf.1 hr.1 hr.2
      hf.2.1 (I.ready_of_done _ hf) (fun i => (I.hw i).le) I.hd I.hτ I.offline_valid.1
      (I.plan_valid _ hf.1.le).1 (I.plan_comparison _ hf.1.le))))

theorem clock_growth (n : ℕ) : (n+1 : ℝ)*I.start.H ≤ (I.run n).H := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hr := (I.bounds (I.run n) (I.run_feasible n).1.le).1
    have hg : 0 ≤ (n : ℝ)*I.start.H := mul_nonneg (Nat.cast_nonneg _) I.start_pos.le
    rw [Nat.cast_succ]
    change (↑n+1+1 : ℝ)*I.start.H ≤ I.R (I.run n)
    linarith only [hr,ih,hg]

/-- Every label that is still unmarked after activation is subject to this
bound, which eventually fails because its weight is strictly positive. -/
theorem pending_bound (law : HasCutLaws) (n : ℕ) (j : J) (hj : j ∈ I.jobs)
    (hn : j ∉ (I.run n).done) (ht : I.τ j ≤ (I.run n).H) :
    (I.run n).H * I.w j ≤ K * I.cost I.offline := by
  have hf := I.run_feasible n
  exact sub_nonneg.mp ((I.nonneg law n).trans
    (credit_cap hj hn ht (fun i hi => (I.τ_nonneg i).trans (hf.2.2.2 i hi))
      hf.1.le (fun i => (I.hw i).le)
      (fun i hi => (I.τ_nonneg i).trans (I.offline_valid.1 i hi))))

theorem terminates (law : HasCutLaws) :
    ∃ n : ℕ, ∀ m ≥ n, (I.run m).done = I.jobs := by
  let limit (i : J) := max (I.τ i) (K * I.cost I.offline / I.w i)
  let A := insert 0 (I.jobs.image limit)
  have ha : A.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (A.max' ha / I.start.H)
  refine ⟨n,fun m hm => Finset.Subset.antisymm (I.run_feasible m).2.1 ?_⟩
  have hm' : (n : ℝ) ≤ ↑m + 1 := le_trans (Nat.cast_le.mpr hm) (le_add_of_nonneg_right zero_le_one)
  have hH := ((div_lt_iff₀ I.start_pos).mp (hn.trans_le hm')).trans_le (I.clock_growth m)
  intro j hj
  have hmem : limit j ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem limit hj)
  have h := (A.le_max' (limit j) hmem).trans_lt hH
  obtain ⟨ht,hc⟩ := max_lt_iff.mp h
  by_contra hnj
  exact ((div_lt_iff₀ (I.hw j)).mp hc).not_ge (I.pending_bound law m j hj hnj ht.le)

theorem completed (law : HasCutLaws) (n : ℕ) (hdone : (I.run n).done = I.jobs) :
    (I.run n).P.Valid I.jobs I.τ I.δ ∧
    I.cost (I.run n).P ≤ K * I.cost I.offline := by
  have hs := I.run_feasible n
  have h := I.nonneg law n
  unfold Feasible at hs
  rw [hdone] at hs h
  exact ⟨⟨hs.2.2.2,hs.2.2.1.1.2⟩,credit_final h⟩

/-- The assigned service times satisfy every travel and release constraint.
The bound compares them with *every* feasible offline assignment. -/
theorem competitive (law : HasCutLaws) :
    ∃ n : ℕ, (I.run n).done = I.jobs ∧ (I.run n).P.Valid I.jobs I.τ I.δ ∧
      ∀ Q : Route J k, Q.Valid I.jobs I.τ I.δ →
        I.cost (I.run n).P ≤ (33768656 / 10000000 : ℝ) * I.cost Q := by
  obtain ⟨n,hn⟩ := I.terminates law
  have he := hn n le_rfl
  obtain ⟨hv,hc⟩ := I.completed law n he
  refine ⟨n,he,hv,fun Q hQ => ?_⟩
  have hK : K = (33768656 / 10000000 : ℝ) := by norm_num [K,B]
  rw [← hK]
  exact hc.trans (mul_le_mul_of_nonneg_left (I.offline_min hQ) (by norm_num [K,B]))

end OnlineTRP.Instance

namespace OnlineTRP

/-- Specialization to arbitrary weighted finite inputs on any metric space,
with k servers, individual release dates and a common depot. -/
theorem metric_competitive {J X : Type*} [DecidableEq J] [PseudoMetricSpace X] {k : ℕ}
    (o : X) (pos : J → X) (jobs : Finset J) (w a : J → ℝ)
    (hk : 0 < k) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i) :
    let I := Instance.ofMetric o pos jobs w a hk hw ha
    let τ := fun i => max (a i) (dist o (pos i))
    let δ := fun i j => dist (pos i) (pos j)
    ∃ n : ℕ, (I.run n).done = jobs ∧ (I.run n).P.Valid jobs τ δ ∧
      ∀ Q : Route J k, Q.Valid jobs τ δ →
        (∑ i ∈ jobs, w i * (I.run n).P.time i) ≤
          (33768656 / 10000000 : ℝ) * (∑ i ∈ jobs, w i * Q.time i) :=
  (Instance.ofMetric o pos jobs w a hk hw ha).competitive Certificate.hasCutLaws

end OnlineTRP
