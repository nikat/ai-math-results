import HeapBounds.Raw

/-!
# Ordinary comparisons above height five

The two sums in a single layer count retained directions and ascent
tests, respectively. Both use the same scalar recursion, with different
starting denominators. All charges are normalized by the number of
external leaves, i.e. by 2^(K+1) on a perfect tree of height K.
-/

namespace HeapBounds.Truncation

open Finset
noncomputable section

/-- Expected cost of one merge, counted down to the height-five boundary. -/
def fixedLayer (h : ℕ) : ℝ :=
  let d := h - 5
  (d : ℝ) - (2^d - d - 1) / (2^h - 1) +
    (2^(d+1) - d - 3) / (2^(h+1) - 1)

/-- The second line of the ordinary price, `fixed(5, K)` in bound.py. -/
def fixed (K : ℕ) : ℝ :=
  ∑ h ∈ Ico 6 (K+1), fixedLayer h / 2^(h+1)

/-- The depth-i probability with initial denominator 2^j-1. Use j=h
for a retained direction and j=h+1 for the ascent statistic. -/
def pathProb (j i : ℕ) : ℝ := (2^i - 1) / (2^j - 1)

theorem pathProb_zero (j : ℕ) : pathProb j 0 = 0 := by simp [pathProb]

theorem pathProb_one (j : ℕ) : pathProb j 1 = 1 / (2^j - 1) := by
  norm_num [pathProb]

theorem pathProb_step (j i : ℕ) (hi : i < j) :
    pathProb j (i+1) = pathProb j i + (1 - pathProb j i) / (2^(j-i) - 1) := by
  have h₁ : 0 < (2 : ℝ)^j - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have h₂ : 0 < (2 : ℝ)^(j-i) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hm : (2 : ℝ)^i * 2^(j-i) = 2^j := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  unfold pathProb
  rw [pow_succ]
  field_simp
  linarith only [hm]

/-- The scalar recursion identifies the probabilities uniquely even
when specified only through a finite stopping depth. -/
theorem pathProb_unique (j d : ℕ) (hd : d ≤ j) (q : ℕ → ℝ) (hz : q 0 = 0)
    (hs : ∀ i < d, q (i+1) = q i + (1 - q i) / (2^(j-i) - 1)) :
    ∀ i ≤ d, q i = pathProb j i := by
  intro i hi
  induction i with
  | zero => rw [hz, pathProb_zero]
  | succ i ih =>
    rw [hs i hi, pathProb_step j i (by omega), ih (by omega)]

theorem pathProb_mem (j i : ℕ) (hj : 0 < j) (hi : i ≤ j) :
    pathProb j i ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ : 0 < (2 : ℝ)^j - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hj.ne')
  exact ⟨div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) h₁.le,
    (div_le_one h₁).mpr (sub_le_sub (pow_le_pow_right₀ (by norm_num) hi) le_rfl)⟩

/-- Consecutive depth probabilities telescope after summing the
geometric progression. -/
theorem pathProb_sum (j n t : ℕ) :
    ∑ i ∈ range n, pathProb j (i+t) = (2^(n+t) - 2^t - (n : ℝ)) / (2^j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pathProb, ← add_div, Nat.succ_add, pow_succ]
    push_cast
    ring

/-- The two ranges have length d-1, starting at depths one and two. -/
theorem fixedLayer_breakdown (h : ℕ) (hh : 6 ≤ h) :
    fixedLayer h = ((h-5 : ℕ) : ℝ) -
      (∑ i ∈ range (h-6), pathProb h (i+1)) +
      (∑ i ∈ range (h-6), pathProb (h+1) (i+2)) := by
  have hd : h-5 = (h-6) + 1 := by omega
  rw [fixedLayer, pathProb_sum, pathProb_sum]
  dsimp only
  rw [hd]
  push_cast
  ring

/-- If the upper path has the two conditional step laws, its expected
charge is the closed expression. Both sequences include a zero at depth
zero. The first step consequently has probability 1/(2^j-1). -/
theorem fixedLayer_of_recursions (h : ℕ) (hh : 6 ≤ h)
    (p q : ℕ → ℝ) (p₀ : p 0 = 0) (q₀ : q 0 = 0)
    (pr : ∀ i < h-6, p (i+1) = p i + (1 - p i) / (2^(h-i) - 1))
    (qr : ∀ i < h-5, q (i+1) = q i + (1 - q i) / (2^(h+1-i) - 1)) :
    fixedLayer h = ((h-5 : ℕ) : ℝ) -
      (∑ i ∈ range (h-6), p (i+1)) + (∑ i ∈ range (h-6), q (i+2)) := by
  have ep : ∑ i ∈ range (h-6), p (i+1) = ∑ i ∈ range (h-6), pathProb h (i+1) := by
    apply sum_congr rfl
    intro i hi
    exact pathProb_unique h (h-6) (by omega) p p₀ pr (i+1) (mem_range.mp hi)
  have eq : ∑ i ∈ range (h-6), q (i+2) = ∑ i ∈ range (h-6), pathProb (h+1) (i+2) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact pathProb_unique (h+1) (h-5) (by omega) q q₀ qr (i+2) (by omega)
  rw [ep, eq, fixedLayer_breakdown h hh]

private theorem pathProb_sum_mem (j n t : ℕ) (hj : 0 < j) (hn : n+t ≤ j+1) :
    (∑ i ∈ range n, pathProb j (i+t)) ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  have hm (i : ℕ) (hi : i ∈ range n) : pathProb j (i+t) ∈ Set.Icc (0 : ℝ) 1 := by
    have hi' := mem_range.mp hi
    exact pathProb_mem j _ hj (by omega)
  refine ⟨sum_nonneg (fun i hi => (hm i hi).1), ?_⟩
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum (fun i hi => (hm i hi).2)
    _ = n := by simp

theorem fixedLayer_mem (h : ℕ) (hh : 6 ≤ h) :
    fixedLayer h ∈ Set.Icc (1 : ℝ) (2 * ((h-5 : ℕ) : ℝ) - 1) := by
  obtain ⟨a,b⟩ := pathProb_sum_mem h (h-6) 1 (by omega) (by omega)
  obtain ⟨c,d⟩ := pathProb_sum_mem (h+1) (h-6) 2 (by omega) (by omega)
  rw [fixedLayer_breakdown h hh]
  have hd : ((h-5 : ℕ) : ℝ) = ((h-6 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show h-5 = h-6+1 by omega)
  constructor <;> linarith only [hd,a,b,c,d]

/-- Counting 2^(K-h) merges at height h before the one global
normalization gives the same charge. -/
theorem fixed_eq_counts (K : ℕ) :
    fixed K = (∑ h ∈ Ico 6 (K+1), 2^(K-h) * fixedLayer h) / 2^(K+1) := by
  unfold fixed
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro h hh
  have hi := (mem_Ico.mp hh).2
  have he : (2 : ℝ)^(K+1) = 2^(K-h) * 2^(h+1) := by
    rw [← pow_add, show K-h+(h+1) = K+1 by omega]
  rw [he, ← div_eq_mul_inv]
  field_simp

theorem fixed_delta (h : ℕ) (hh : 5 ≤ h) :
    fixed (h+1) - fixed h = fixedLayer (h+1) / 2^(h+2) := by
  unfold fixed
  rw [sum_Ico_succ_top (show 6 ≤ h+1 by omega), add_sub_cancel_left]

theorem fixed_step_of_five (h : ℕ) (hh : 5 ≤ h) :
    |fixed (h+1) - fixed h| ≤ (2 * ((h:ℝ) + 1)) / 2^(h+2) := by
  obtain ⟨lb,ub⟩ := fixedLayer_mem (h+1) (by omega)
  rw [fixed_delta h hh, abs_of_nonneg (div_nonneg (by linarith only [lb]) (by positivity))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd : ((h+1-5 : ℕ) : ℝ) ≤ (h:ℝ) + 1 := by
    exact_mod_cast (show h+1-5 ≤ h+1 by omega)
  linarith only [hd,ub]

theorem fixed_step (h : ℕ) (hh : 50 ≤ h) :
    |fixed (h+1) - fixed h| ≤ (2 * ((h:ℝ) + 1)) / 2^(h+2) :=
  fixed_step_of_five h (by omega)

end
end HeapBounds.Truncation

