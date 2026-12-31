import HeapBounds.Inventory

namespace HeapBounds.Inventory
open Filter Topology Finset
noncomputable section

theorem avg_sum {k : ℕ} {ι : Type} [Fintype ι] (X : ι → Sample k → ℝ) :
    avg (fun s => ∑ i, X i s) = ∑ i, avg (X i) := by
  unfold avg
  rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

/-- Only cross moments are needed. Independence of the complete inventory
is not assumed. Include zero terms for inactive potential pairs. -/
theorem sum_variance {k : ℕ} {ι : Type} [Fintype ι] (X : ι → Sample k → ℝ)
    {B : ℝ} (bounded : ∀ i s, |X i s| ≤ B)
    (off : ∀ i j, i ≠ j → avg (fun s => X i s * X j s) ≤ 0) :
    avg (fun s => (∑ i, X i s)^2) ≤ (Fintype.card ι : ℝ)*B^2 := by
  classical
  have d : ∀ i j, avg (fun s => X i s * X j s) ≤ if i = j then B^2 else 0 := by
    intro i j
    split
    · rename_i eq
      subst j
      rw [← avg_const (k := k) (B^2)]
      apply avg_mono
      intro s
      rw [← sq]
      exact sq_le_sq.mpr ((bounded i s).trans (le_abs_self _))
    · exact off _ _ (by assumption)
  have eq : (fun s => (∑ i, X i s)^2) = fun s => ∑ i, ∑ j, X i s * X j s := by
    funext s
    rw [sq, sum_mul]
    simp only [mul_sum]
  rw [eq,avg_sum (fun i s => ∑ j, X i s * X j s)]
  have h' : ∀ i, avg (fun s => ∑ j, X i s * X j s) ≤ B^2 := by
    intro i
    rw [avg_sum (fun j s => X i s * X j s)]
    exact (sum_le_sum (s := univ) fun j _ => d i j).trans_eq (by simp)
  exact (sum_le_sum (s := univ) fun i _ => h' i).trans_eq (by simp)

structure Noise where
  term : ∀ k : ℕ, Fin (2^k) → Sample k → ℝ
  bound : ℝ
  bounded : ∀ k i s, |term k i s| ≤ bound
  centered : ∀ k i, avg (term k i) = 0
  off : ∀ k i j, i ≠ j → avg (fun s => term k i s * term k j s) ≤ 0

def Noise.value (X : Noise) : Count :=
  fun k s => (∑ i, X.term k i s) / (2:ℝ)^k

theorem Noise.second (X : Noise) (k : ℕ) :
    avg (fun s => (X.value k s)^2) ≤ X.bound^2/(2:ℝ)^k := by
  have e := sum_variance (X.term k) (X.bounded k) (X.off k)
  simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at e
  have eq : (fun s => (X.value k s)^2) =
      fun s => (((2:ℝ)^k) ^ (2:ℕ))⁻¹ * (∑ i, X.term k i s)^2 := by
    funext s
    rw [Noise.value, div_pow, div_eq_inv_mul]
  rw [eq, avg_scale]
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by field_simp)

theorem Noise.tracks (X : Noise) : Tracks X.value 0 := by
  unfold Tracks
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => X.bound^2/(2:ℝ)^k) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) _
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with k hk
  have hp : 2*ε*error X.value 0 k ≤ avg (fun s => (X.value k s)^2) + ε^2 := by
    unfold error
    rw [← avg_scale,← avg_const (k := k) (ε^2),← avg_add]
    apply avg_mono
    intro s
    simp only [sub_zero]
    nlinarith [sq_nonneg (|X.value k s| - ε),sq_abs (X.value k s)]
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (error_nonneg _ _ _)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ε by positivity)
  linarith [X.second k]

/-- A layer consists of its deterministic conditional prediction, an
orthogonal fluctuation and a bounded number of changes due to rounding. -/
structure Update (Y X : Count) where
  noise : Noise
  round : ℝ
  budget : ∀ᶠ k in atTop, ∀ s,
    |Y k s - (X k s + noise.value k s)| ≤ round / (2:ℝ)^k

theorem Update.tracks {Y X : Count} {x : ℝ}
    (p : Update Y X) (h : Tracks X x) : Tracks Y x := by
  have hc : Tracks (fun k s => X k s + p.noise.value k s) x := by
    simpa using h.add p.noise.tracks
  exact hc.perturb (Tendsto.const_div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)) _) p.budget

end
end HeapBounds.Inventory
