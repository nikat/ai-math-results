import HeapBounds.TwoHeights

/-! The offset refers to the limiting sums. Finite inventories
contribute an additional bounded error to the program mean. -/
namespace HeapBounds.TwoHeights
open Truncation Truncation.Routing Terminal Upper.Nav
open Truncation.Concrete Truncation.Concrete.Boundary Pricing ShortGrid Amortized
open Filter Topology
noncomputable section

/-- The tail in total comparisons after subtracting the height. -/
def offset (k : ℕ) : ℝ := 2^(k+1)*(coefficient-kernels.series.sum k) - k

def offsetRadius (k : ℕ) : ℝ := 128*((k:ℝ)+34)/2^k

/-- An estimator for the constant using only two finite sums. -/
def estimate (k : ℕ) : ℝ :=
  2^(k+1)*(kernels.series.sum k-kernels.series.sum (k-1)) - k + 2

theorem offset_step (k : ℕ) (hk : 8 ≤ k) :
    |offset (k+1)-offset k| ≤ offsetRadius k-offsetRadius (k+1) := by
  have e : offset (k+1)-offset k =
      (2:ℝ)^(k+1)*(coefficient-corrected (k+1)) := by
    simp only [offset,corrected,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(k+1))]
  apply (mul_le_mul_of_nonneg_left (accelerated (k+1) (by omega))
    (by positivity : (0:ℝ) ≤ 2^(k+1))).trans
  rw [offsetRadius,offsetRadius,show (4:ℝ)^(k+1) = 2^(k+1)*2^(k+1) by
      rw [←mul_pow]; norm_num,Nat.cast_succ,pow_succ 2 k]
  exact le_of_eq (by field_simp; ring)

theorem offset_bound (k : ℕ) (hk : 9 ≤ k) :
    |estimate k-offset k| ≤ 256*((k:ℝ)+32)/2^k := by
  have e : estimate k-offset k = (2:ℝ)^(k+1)*(corrected k-coefficient) := by
    rw [estimate,offset,corrected,pow_succ]
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(k+1)),abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (accelerated k hk)
    (by positivity : (0:ℝ) ≤ 2^(k+1))).trans
  rw [show (4:ℝ)^k = 2^k*2^k by rw [←mul_pow]; norm_num,pow_succ 2 k]
  exact le_of_eq (by field_simp; ring)

/-- A single constant in the tail of the limiting sum, with a
two-height enclosure that does not use the unknown coefficient. -/
theorem constant_term : ∃ β : ℝ, Tendsto offset atTop (𝓝 β) ∧
    (∀ k : ℕ, 8 ≤ k → |offset k-β| ≤ 128*((k:ℝ)+34)/2^k) ∧
    (∀ k : ℕ, 9 ≤ k → |estimate k-β| ≤ 128*(3*(k:ℝ)+98)/2^k) := by
  obtain ⟨β,h⟩ := Terminal.nested (fun j => offset (8+j)) (fun j => offsetRadius (8+j))
    (fun j => by unfold offsetRadius; positivity) (fun j => by
      rw [←Nat.add_assoc]
      exact offset_step _ (by omega))
  have b (k : ℕ) (hk : 8 ≤ k) : |offset k-β| ≤ offsetRadius k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact h i
  refine ⟨β,?_,b,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have z := ordinary_tail_zero.const_mul 128
    rw [mul_zero] at z
    apply squeeze_zero' (Eventually.of_forall (fun k => dist_nonneg)) _ z
    filter_upwards [eventually_ge_atTop 8] with k hk
    rw [Real.dist_eq]
    apply (b _ hk).trans
    rw [offsetRadius,ordinaryTail,pow_succ]
    field_simp
    linarith
  · intro k hk
    apply (abs_sub_le _ (offset k) _).trans
    apply (add_le_add (offset_bound k hk) (b k (by omega))).trans
    unfold offsetRadius
    exact le_of_eq (by ring)

end
end HeapBounds.TwoHeights
