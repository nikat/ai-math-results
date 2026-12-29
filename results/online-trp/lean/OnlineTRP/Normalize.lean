module

public import OnlineTRP.Curve

/-!
# From a cumulative curve to a finite cut law

Both score constraints have a nonnegative constant term. A curve with
mass at least one therefore keeps them after normalization. We match
both cumulative moments at the requested thresholds and also at their
debt breakpoints, the right endpoint and the fresh-job test point.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP.Certificate

variable {f g l m : ℝ} {ι : Type*} [Fintype ι]

private theorem debt_eq (p : Law ι) (c : Curve 1 f g l m) {z : ℝ} (hz : z ≤ 1)
    (hx : 1/2 ≤ X z → X z ≤ 1 →
      c.F 1 * p.F (X z) = c.F (X z) ∧ c.F 1 * p.L (X z) = c.L (X z)) :
    c.F 1 * p.J z = J₀ z := by
  change c.F 1 * (B*(1+z)*p.F (X z) - (B-V)*(p.F (X z)+p.L (X z))) = _
  unfold J₀
  by_cases h : 1/2 ≤ X z
  · rw [ite_eq_left h]
    have hxs := X_le hz
    obtain ⟨hF,hL⟩ := hx h (hxs.trans (by norm_num [s]))
    obtain ⟨hF₀,hL₀⟩ := c.init _ h (hxs.trans (by norm_num [s,cut]))
    unfold D
    rw [← hF₀, ← hL₀, ← hF, ← hL]
    ring
  · have zero (k : ℝ → ℝ) : p.avg (fun u => if u ≤ X z then k u else 0) = 0 := by
      refine Eq.trans ?_ (p.avg_const 0)
      exact p.avg_congr fun _ hu _ => ite_eq_right (fun ht => h (hu.trans ht))
    rw [ite_eq_right h, Law.F, Law.L, zero (fun _ => 1), zero (fun u => 2*u)]
    ring

private theorem normalize_old (p : Law ι) (c : Curve 1 f g l m)
    (hm : 1 ≤ c.F 1) {z : ℝ} (hlo : 1/2 ≤ z) (hhi : z ≤ 1)
    (hF : c.F 1 * p.F z = c.F z) (hL : c.F 1 * p.L z = c.L z) :
    0 ≤ p.A z := by
  have hb : 0 ≤ B*(2*z-1)+V-2*max (z-s) 0 := by
    rcases le_total z s with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      norm_num [B,V]
      linarith only [hlo]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      norm_num [B,V,s]
      linarith only [hlo]
  have ha := c.old z hlo hhi
  unfold A₀ at ha
  rw [← hF, ← hL] at ha
  apply nonneg_of_mul_nonneg_right _ (zero_lt_one.trans_le hm)
  unfold Law.A
  linarith only [ha, mul_nonneg (sub_nonneg.mpr hm) hb]

private theorem normalize_late (p : Law ι) (c : Curve 1 f g l m)
    (hm : 1 ≤ c.F 1) {z : ℝ} (hlo : s ≤ z) (hhi : z ≤ 1)
    (hL : c.F 1 * p.L z = c.L z) (hJ : c.F 1 * p.J z = J₀ z) :
    0 ≤ p.C z := by
  have ht : 0 ≤ T z := by
    apply le_min <;> norm_num [B,V,s] at hlo ⊢ <;> linarith only [hlo]
  have hc := c.late z hlo hhi
  rw [← hJ, ← hL] at hc
  apply nonneg_of_mul_nonneg_right _ (zero_lt_one.trans_le hm)
  change 0 ≤ c.F 1 * (T z - p.L z - p.J z)
  linarith only [hc, mul_nonneg (sub_nonneg.mpr hm) ht]

private theorem normalize_fresh (p : Law ι) (c : Curve 1 f g l m)
    (hm : 1 ≤ c.F 1) (hF : c.F 1 * p.F q = c.F q) (hL : c.F 1 * p.L q = c.L q) :
    (B-V)*(2*q*p.F q - p.L q) ≤ B*(27/100) := by
  obtain ⟨hf,hl⟩ := c.fresh (by norm_num [q])
  rw [← hF] at hf
  rw [← hL] at hl
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
  norm_num [B,V,q] at hf hl ⊢
  linarith only [hm,hf,hl]

theorem laws_of_good (h : Good 1 f g l m) (hf : 1 ≤ f) : HasCutLaws := by
  classical
  obtain ⟨c⟩ := h
  have hm := hf.trans c.bounds.1
  intro Z
  let Y := insert (1 : ℝ) Z
  let S := insert q (Y ∪ Y.image X)
  obtain ⟨ι,inst,p,matchAt⟩ := discretize c.start.1 c.start.2 c.steps hm S
  have direct (z : ℝ) (hz : z ∈ Y) : z ∈ insert (1 : ℝ) S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  have late (z : ℝ) (hz : z ∈ Y) (hlo : s ≤ z) (hhi : z ≤ 1) : 0 ≤ p.C z := by
    have hx : X z ∈ insert (1 : ℝ) S := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem X hz)))
    exact normalize_late p c hm hlo hhi
      (matchAt z (direct z hz) ((by norm_num [s] : (1:ℝ)/2 ≤ s).trans hlo) hhi).2
      (debt_eq p c hhi (matchAt _ hx))
  refine ⟨ι,inst,p,?_,fun z hz => late z (Finset.mem_insert_of_mem hz),
    late 1 (Finset.mem_insert_self _ _) (by norm_num [s]) le_rfl,?_⟩
  · intro z hz hlo hhi
    obtain ⟨hF,hL⟩ := matchAt z (direct z (Finset.mem_insert_of_mem hz)) hlo hhi
    exact normalize_old p c hm hlo hhi hF hL
  · obtain ⟨hF,hL⟩ := matchAt q (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by norm_num [q]) (by norm_num [q])
    exact normalize_fresh p c hm hF hL

end OnlineTRP.Certificate
