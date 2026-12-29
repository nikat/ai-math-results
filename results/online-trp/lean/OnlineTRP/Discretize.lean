module

public import OnlineTRP.Law
public import Mathlib.Data.Finset.Max

/-!
# Exact discretization at a finite set of thresholds

For each consecutive pair of thresholds, the atom at the conditional mean
preserves both cumulative moments. Only the two increment inequalities and
the initial atom enter this construction.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP.Certificate

def Step (x y f g l m : ℝ) : Prop :=
  f < g ∧ 2*x*(g-f) < m-l ∧ m-l ≤ 2*y*(g-f)

def ValidSteps (F L : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x y, a ≤ x → x < y → y ≤ b → Step x y (F x) (F y) (L x) (L y)

theorem Step.trans {x y z f g h l m n : ℝ}
    (p : Step x y f g l m) (q : Step y z g h m n)
    (hxy : x ≤ y) (hyz : y ≤ z) : Step x z f h l n := by
  obtain ⟨hp, hp₁, hp₂⟩ := p
  obtain ⟨hq, hq₁, hq₂⟩ := q
  refine ⟨hp.trans hq, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hq.le)]
  · linarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hp.le)]

theorem ValidSteps.glue {F L : ℝ → ℝ} {a b c : ℝ}
    (p : ValidSteps F L a b) (q : ValidSteps F L b c) : ValidSteps F L a c := by
  intro x y hx hxy hy
  rcases le_or_gt y b with h | h
  · exact p x y hx hxy h
  rcases le_or_gt b x with k | k
  · exact q x y k hxy hy
  exact (p x b hx k le_rfl).trans (q b y le_rfl h hy) k.le h.le

private def raw (A : Finset (ℝ × ℝ)) (z : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ A, i.2 * (if i.1 ≤ z then f i.1 else 0)

/-- Add one atom per nonempty interval between successive thresholds.
The induction records the largest threshold and the bound it gives on every atom. -/
private theorem realize {F L : ℝ → ℝ}
    (start : 0 < F (1/2)) (init : L (1/2) = F (1/2))
    (step : ValidSteps F L (1/2) 1)
    (T : Finset ℝ) (hT : ∀ z ∈ T, 1/2 < z ∧ z ≤ 1) :
    ∃ (a : ℝ) (A : Finset (ℝ × ℝ)), a ∈ insert (1/2) T ∧
      (∀ z ∈ insert (1/2) T, z ≤ a) ∧
      (∀ i ∈ A, 1/2 ≤ i.1 ∧ i.1 ≤ a ∧ 0 ≤ i.2) ∧
      ∀ z ∈ insert (1/2) T,
        raw A z (fun _ => 1) = F z ∧ raw A z (fun u => 2*u) = L z := by
  induction T using Finset.induction_on_max with
  | empty =>
      refine ⟨1/2, {(1/2, F (1/2))}, ?_⟩
      norm_num [raw, init, start.le]
  | insert y T hy ih =>
      obtain ⟨a, A, ha, hmax, hA, hmatch⟩ :=
        ih (fun z hz => hT z (Finset.mem_insert_of_mem hz))
      have hy' := hT y (Finset.mem_insert_self y T)
      have hay : a < y := by
        rcases Finset.mem_insert.mp ha with h | h
        · exact h.symm ▸ hy'.1
        · exact hy a h
      have ha₀ := hmax _ (Finset.mem_insert_self _ _)
      obtain ⟨inc, left, right⟩ := step a y ha₀ hay hy'.2
      let w := F y - F a
      let u := (L y - L a) / (2*w)
      have hw : 0 < w := sub_pos.mpr inc
      have hw₂ : 0 < 2*w := by linarith
      have hu : a < u := (lt_div_iff₀ hw₂).mpr (by unfold w; linarith)
      have hu' : u ≤ y := (div_le_iff₀ hw₂).mpr (by unfold w; linarith)
      have hmoment : w * (2*u) = L y - L a := by
        unfold u
        rw [← mul_assoc, mul_comm w 2, mul_div_cancel₀ _ hw₂.ne']
      have hnew : (u,w) ∉ A := fun h => (not_le.mpr hu) (hA _ h).2.1
      rw [Finset.insert_comm]
      refine ⟨y, insert (u,w) A, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact le_rfl
        · exact (hmax z h).trans hay.le
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact ⟨ha₀.trans hu.le, hu', hw.le⟩
        · obtain ⟨lo, hi, pos⟩ := hA i h
          exact ⟨lo, hi.trans hay.le, pos⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · have hraw (f : ℝ → ℝ) : raw A z f = raw A a f := by
            apply Finset.sum_congr rfl
            intro i hi
            have hl := (hA _ hi).2.1
            simp only [ite_eq_left hl, ite_eq_left (hl.trans hay.le)]
          obtain ⟨hF, hL⟩ := hmatch a ha
          have hF' := (hraw _).trans hF
          have hL' := (hraw _).trans hL
          unfold raw at hF' hL' ⊢
          rw [Finset.sum_insert hnew, Finset.sum_insert hnew, hF', hL']
          simp only [ite_eq_left hu', mul_one, hmoment, sub_add_cancel, w, and_self]
        · have hzu := not_le.mpr ((hmax z h).trans_lt hu)
          simpa only [raw, Finset.sum_insert hnew, ite_eq_right hzu, mul_zero, zero_add]
            using hmatch z h

/-- A finite probability law matching the two cumulative functions on all
requested thresholds after division by the total mass. -/
theorem discretize {F L : ℝ → ℝ} (start : 0 < F (1/2)) (init : L (1/2) = F (1/2))
    (step : ValidSteps F L (1/2) 1) (mass : 1 ≤ F 1) (S : Finset ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (l : Law ι),
      ∀ z ∈ insert 1 S, 1/2 ≤ z → z ≤ 1 → F 1 * l.F z = F z ∧ F 1 * l.L z = L z := by
  let T := (insert 1 S).filter (fun z => 1/2 < z ∧ z ≤ 1)
  obtain ⟨a, A, ha, _, hA, hmatch⟩ :=
    realize start init step T (fun _ h => (Finset.mem_filter.mp h).2)
  have ha₁ : a ≤ 1 := by
    rcases Finset.mem_insert.mp ha with h | h
    · rw [h]
      norm_num
    · exact (Finset.mem_filter.mp h).2.2
  have hi (i : ℝ × ℝ) (h : i ∈ A) := (hA i h).2.1.trans ha₁
  have hp : 0 < F 1 := by linarith
  have hsum : (∑ i : ↥A, i.val.2) = F 1 := by
    rw [Finset.sum_coe_sort A (fun i => i.2)]
    refine Eq.trans ?_ (hmatch 1 (by norm_num [T])).1
    apply Finset.sum_congr rfl
    intro i h
    simp only [ite_eq_left (hi i h), mul_one]
  let law : Law ↥A := {
    u := fun i => i.val.1
    p := fun i => i.val.2 / F 1
    lo := fun i => (hA i i.property).1
    hi := fun i => hi i i.property
    pos := fun i => div_nonneg (hA i i.property).2.2 hp.le
    mass := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hp.ne']
  }
  have normalize (z : ℝ) (f : ℝ → ℝ) :
      F 1 * law.avg (fun u => if u ≤ z then f u else 0) = raw A z f := by
    unfold Law.avg raw
    rw [Finset.mul_sum, ← Finset.sum_coe_sort A]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [law]
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  refine ⟨↥A, inferInstance, law, ?_⟩
  intro z hz hlo hhi
  have hz' : z ∈ insert (1/2) T := by
    rcases hlo.eq_or_lt with h | h
    · exact Finset.mem_insert.mpr (.inl h.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, h, hhi⟩)
  obtain ⟨hF, hL⟩ := hmatch z hz'
  exact ⟨(normalize z _).trans hF, (normalize z _).trans hL⟩

end OnlineTRP.Certificate
