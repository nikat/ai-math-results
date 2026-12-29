module

public import OnlineTRP.Routes
public import OnlineTRP.Phase
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted credit over a finite request set

The credit of a finished job uses its actual appointment. An unfinished job
contributes its potential from activation until the phase that serves it.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP

variable {J : Type*} [DecidableEq J] {k : ℕ}

def credit (jobs done : Finset J) (w d τ opt : J → ℝ) (H : ℝ) (P : Route J k) : ℝ :=
  ∑ i ∈ jobs, w i * (if i ∈ done then K * opt i - P.time i
    else if τ i ≤ H then active H (d i) (opt i) else 0)

variable {jobs done U N M : Finset J} {w d τ opt : J → ℝ} {H R : ℝ} {P Q : Route J k}

theorem credit_initial
    (hzero : ∀ i, i ∈ done ↔ i ∈ jobs ∧ τ i = 0)
    (hP : ∀ i, P.time i = 0) (hfirst : ∀ i ∈ jobs, τ i = 0 ∨ H ≤ τ i)
    (hH : 0 ≤ H) (hw : ∀ i, 0 ≤ w i) (hdτ : ∀ i, d i ≤ τ i)
    (hopt : ∀ i ∈ jobs, τ i ≤ opt i) :
    0 ≤ credit jobs done w d τ opt H P := by
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hw i)
  by_cases h : i ∈ done
  · rw [ite_eq_left h, hP, sub_zero]
    exact mul_nonneg (by norm_num [K,B]) (((hzero i).mp h).2.symm.le.trans (hopt i hi))
  rw [ite_eq_right h]
  split
  · next ht =>
      have hle := (hfirst i hi).resolve_left (fun hz => h ((hzero i).mpr ⟨hi,hz⟩))
      exact first_nonneg hH ((hdτ i).trans ht) (hle.trans (hopt i hi))
  · exact le_rfl

/-- A single unserved active job reserves at least its weight times the
current phase start in the gap to K times the offline cost. -/
theorem credit_cap {j : J} (hj : j ∈ jobs) (hn : j ∉ done) (ht : τ j ≤ H)
    (hP : ∀ i ∈ done, 0 ≤ P.time i)
    (hH : 0 ≤ H) (hw : ∀ i, 0 ≤ w i) (hopt : ∀ i ∈ jobs, 0 ≤ opt i) :
    credit jobs done w d τ opt H P ≤ K * (∑ i ∈ jobs, w i * opt i) - H * w j := by
  let gap (i : J) := K * (w i * opt i) - w i * (if i ∈ done then K * opt i - P.time i
    else if τ i ≤ H then active H (d i) (opt i) else 0)
  have ha (i : J) (hi : i ∈ jobs) (h : i ∉ done) (he : τ i ≤ H) : H * w i ≤ gap i := by
    unfold gap
    rw [ite_eq_right h, ite_eq_left he]
    linarith only [mul_le_mul_of_nonneg_left (active_cap (d := d i) hH (hopt i hi)) (hw i)]
  have hg (i : J) (hi : i ∈ jobs) : 0 ≤ gap i := by
    by_cases h : i ∈ done
    · unfold gap
      rw [ite_eq_left h]
      linarith only [mul_nonneg (hw i) (hP i h)]
    by_cases he : τ i ≤ H
    · exact (mul_nonneg hH (hw i)).trans (ha i hi h he)
    unfold gap
    rw [ite_eq_right h, ite_eq_right he, mul_zero, sub_zero]
    exact mul_nonneg (by norm_num [K,B]) (mul_nonneg (hw i) (hopt i hi))
  have hs := (ha j hj hn ht).trans (Finset.single_le_sum hg hj)
  unfold gap at hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  unfold credit
  linarith only [hs]

theorem credit_final (h : 0 ≤ credit jobs jobs w d τ opt H P) :
    (∑ i ∈ jobs, w i * P.time i) ≤ K * (∑ i ∈ jobs, w i * opt i) := by
  have he : credit jobs jobs w d τ opt H P =
      K * (∑ i ∈ jobs, w i * opt i) - (∑ i ∈ jobs, w i * P.time i) := by
    unfold credit
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left hi, mul_sub, mul_left_comm (w i) K]
  exact sub_nonneg.mp (he ▸ h)

/-- The route comparison and the nonnegative score of the selected cut
pay for all active jobs. Later activations in the phase have zero score. -/
theorem credit_step
    (hU : ∀ i, i ∈ U ↔ i ∈ jobs ∧ i ∉ done ∧ τ i ≤ H)
    (hN : ∀ i, i ∈ N ↔ i ∈ jobs ∧ H < τ i ∧ 100 * τ i ≤ 127 * H)
    (hM : ∀ i, i ∈ M ↔ i ∈ U ∧ mark H R (d i) (Q.time i))
    (hH : 0 < H) (hlo : 2*H ≤ R) (hhi : R ≤ 3*H)
    (_hs : done ⊆ jobs) (hdone : ∀ i ∈ done, τ i ≤ H)
    (hw : ∀ i, 0 ≤ w i) (_hd : ∀ i, 0 ≤ d i) (hdτ : ∀ i, d i ≤ τ i)
    (hopt : ∀ i ∈ jobs, τ i ≤ opt i) (_hQ : ∀ i ∈ U, d i ≤ Q.time i)
    (hroute : (∑ i ∈ U, w i * W H (d i) (Q.time i)) ≤ ∑ i ∈ U, w i * W H (d i) (opt i)) :
    (∑ i ∈ U, w i * oldScore H R (d i) (Q.time i)) +
      (∑ i ∈ N, w i * freshScore H R (τ i)) ≤
      credit jobs (done ∪ M) w d τ opt R (P.join Q M H) - credit jobs done w d τ opt H P := by
  classical
  have hg : (∑ i ∈ U, w i * (oldScore H R (d i) (Q.time i) +
        (W H (d i) (opt i) - W H (d i) (Q.time i)))) ≤
      ∑ i ∈ U, w i * oldGain H R (d i) (Q.time i) (opt i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (oldStep hH.le ((hdτ i).trans ((hU i).mp hi).2.2) hlo) (hw i)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hg
  have hsum : (∑ i ∈ U, w i * oldScore H R (d i) (Q.time i)) +
      (∑ i ∈ N, w i * freshScore H R (τ i)) ≤ (∑ i ∈ U, w i * oldGain H R (d i) (Q.time i) (opt i)) +
      (∑ i ∈ N, w i * freshScore H R (τ i)) := by
    linarith only [hg, hroute]
  have hUs : U ⊆ jobs := fun i hi => ((hU i).mp hi).1
  have hNs : N ⊆ jobs := fun i hi => ((hN i).mp hi).1
  refine hsum.trans ?_
  rw [← Finset.inter_eq_right.mpr hUs, ← Finset.inter_eq_right.mpr hNs,
    ← Finset.sum_ite_mem, ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
  unfold credit
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : i ∈ done
  · have hu : i ∉ U := fun t => ((hU i).mp t).2.1 h
    have hn : i ∉ N := fun t => (not_lt.mpr (hdone i h)) ((hN i).mp t).2.1
    have hm : i ∉ M := fun t => hu ((hM i).mp t).1
    have hd' := Finset.mem_union.mpr (Or.inl (b := i ∈ M) h)
    simp only [ite_eq_right hu, ite_eq_right hn, ite_eq_left hd', ite_eq_left h,
      Route.join_time_of_notMem hm, sub_self, add_zero, le_refl]
  rw [ite_eq_right h]
  by_cases ht : τ i ≤ H
  · have hu := (hU i).mpr ⟨hi, h, ht⟩
    have hn : i ∉ N := fun t => (not_lt.mpr ht) ((hN i).mp t).2.1
    have he := ht.trans (show H ≤ R by linarith only [hH,hlo])
    rw [ite_eq_left hu, ite_eq_right hn, add_zero, ite_eq_left ht, ite_eq_left he,
      ← mul_sub]
    by_cases hm : mark H R (d i) (Q.time i)
    · have hm' := (hM i).mpr ⟨hu,hm⟩
      have hd' := Finset.mem_union.mpr (Or.inr (a := i ∈ done) hm')
      rw [ite_eq_left hd', Route.join_time_of_mem hm']
      simp only [oldGain, ite_eq_left hm, le_refl]
    · have hd' : i ∉ done ∪ M := by
        simp only [Finset.mem_union, h, hM, hm, and_false, or_self, not_false_eq_true]
      rw [ite_eq_right hd']
      simp only [oldGain, ite_eq_right hm, le_refl]
  have hu : i ∉ U := fun t => ht ((hU i).mp t).2.2
  have hm : i ∉ M := fun t => hu ((hM i).mp t).1
  have hd' : i ∉ done ∪ M := fun t => (Finset.mem_union.mp t).elim h hm
  rw [ite_eq_right hu, zero_add, ite_eq_right hd', ite_eq_right ht, mul_zero, sub_zero]
  have hscore' : (if i ∈ N then w i * freshScore H R (τ i) else 0) =
      w i * freshScore H R (τ i) := by
    by_cases hcut : 100 * τ i ≤ 127 * H
    · exact ite_eq_left ((hN i).mpr ⟨hi, lt_of_not_ge ht, hcut⟩)
    · simp only [freshScore, ite_eq_right hcut, mul_zero, ite_self]
  rw [hscore']
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases he : τ i ≤ R
  · rw [ite_eq_left he]
    exact freshStep hH.le (by linarith only [hH,hlo]) hhi (hdτ i) he (hopt i hi)
  · have hcut : ¬ 100 * τ i ≤ 127 * H := by linarith only [hH, hlo, he]
    simp only [freshScore, ite_eq_right he, ite_eq_right hcut, le_refl]

end OnlineTRP
