import HeapBounds.Fluctuation

namespace HeapBounds.Inventory
open Filter Topology Finset
noncomputable section

/-- Proportional quotas. The denominator may vanish on exceptional
permutations. It is enough to bound the quotient. -/
theorem Tracks.quotient {X D Q : Count} {x d A : ℝ} (hx : Tracks X x)
    (hd : Tracks D d) (hp : 0 < d) (hb : ∀ k s, |Q k s| ≤ A)
    (eq : ∀ k s, Q k s * D k s = X k s) : Tracks Q (x / d) := by
  apply hx.combine (a := 1 / d) (b := A / d) hd
  intro k s
  apply le_of_mul_le_mul_right _ hp
  have he : (Q k s-x/d)*d = (X k s-x)-Q k s*(D k s-d) := by
    rw [sub_mul,div_mul_cancel₀ _ hp.ne', ← eq]
    ring
  rw [show |Q k s - x / d| * d = |(Q k s - x / d) * d| by rw [abs_mul,abs_of_pos hp], he]
  have hu := (abs_sub (X k s-x) (Q k s*(D k s-d)))
  rw [abs_mul] at hu
  refine hu.trans ?_
  have hl := mul_le_mul_of_nonneg_right (hb k s) (abs_nonneg (D k s-d))
  rw [add_mul,mul_right_comm (1/d),mul_right_comm (A/d),
    div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', one_mul]
  exact add_le_add le_rfl hl

theorem Tracks.product_quota {X Y D : Count} {x y d : ℝ}
    (hx : Tracks X x) (hy : Tracks Y y) (hd : Tracks D d) (hp : 0 < d)
    (h : ∀ k s, 0 ≤ X k s ∧ X k s ≤ 1 ∧ 0 ≤ Y k s ∧ Y k s ≤ D k s) :
    Tracks (fun k s => X k s * Y k s / D k s) (x*y/d) := by
  have hb : ∀ k s, |X k s| ≤ 1 := by
    intro k s
    rw [abs_of_nonneg (h k s).1]
    exact (h k s).2.1
  apply (hx.mul hy hb).quotient hd hp (A := 1)
  · intro k s
    obtain ⟨a,b,c,e⟩ := h k s
    rcases (c.trans e).eq_or_lt with q|q
    · rw [← q]; simp
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ q).mpr (by rw [one_mul]; nlinarith)
  · intro k s
    obtain ⟨a,b,c,e⟩ := h k s
    rcases (c.trans e).eq_or_lt with q|q
    · have hu : Y k s = 0 := by linarith
      simp [hu]
    exact div_mul_cancel₀ _ q.ne'

def down (k : ℕ) (x : ℝ) : ℝ := (⌊2^k*x⌋₊ : ℝ)/2^k

theorem rounding {x : ℝ} (k : ℕ) (hx : 0 ≤ x) :
    down k x ≤ x ∧ x - 1/(2:ℝ)^k ≤ down k x := by
  have hk : (0:ℝ) < 2^k := by positivity
  unfold down
  constructor
  · apply (div_le_iff₀ hk).mpr
    rw [mul_comm x]
    exact Nat.floor_le (by positivity)
  · apply (le_div_iff₀ hk).mpr
    rw [sub_mul,div_mul_cancel₀ _ hk.ne']
    linarith [Nat.lt_floor_add_one ((2:ℝ)^k*x)]

theorem Tracks.down {X : Count} {x : ℝ} (hx : Tracks X x)
    (h : ∀ k s, 0 ≤ X k s) : Tracks (fun k s => Inventory.down k (X k s)) x := by
  apply hx.perturb (d := fun k => 1/(2:ℝ)^k)
    (Tendsto.const_div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) _)
  apply Eventually.of_forall
  intro k s
  obtain ⟨a,b⟩ := rounding k (h k s)
  rw [abs_le]
  constructor <;> linarith

theorem cumulative_error {x y : ℝ} (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(down k y - down k x) - (y - x)| ≤ 1/(2:ℝ)^k := by
  obtain ⟨a,b⟩ := rounding k hx
  obtain ⟨c,d⟩ := rounding k hy
  rw [abs_le]
  constructor <;> linarith

end
end HeapBounds.Inventory
