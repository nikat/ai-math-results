import MSSC.ProfileRateRegion

/-! Entropy identities for undoing the cancellations in the first
three work bounds. The conventions at zero are part of the proofs. -/

namespace MSSC.Edition2.Profile
noncomputable section

def weight (a : ℝ) := a * lg a

private theorem expand_term {a s : ℝ} (h : 0 ≤ a) (p : 0 < s) :
    a * lg (s / a) = a * lg s - weight a := by
  rcases h.eq_or_lt with e|ha
  · simp [← e,weight]
  rw [lg_div p ha,mul_sub,weight]

theorem H_expanded {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    H a b c = weight (a+b+c) - weight a - weight b - weight c := by
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0
  · simp [H,weight,h.1,h.2.1,h.2.2]
  have p : 0 < a+b+c := by by_contra! bad; exact h ⟨by linarith,by linarith,by linarith⟩
  rw [H,expand_term ha p,expand_term hb p,expand_term hc p]
  unfold weight
  ring

theorem H_AC {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    H a b c = H b (a+c) 0 + H a c 0 := by
  rw [H_expanded ha hb hc,H_expanded hb (add_nonneg ha hc) le_rfl,H_expanded ha hc le_rfl,
    add_zero,add_zero,show b+(a+c)=a+b+c by ring,show weight 0 = 0 by simp [weight]]
  ring

theorem H_XY {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    H x y z = H (x+y) z 0 + H x y 0 := by
  rw [H_expanded hx hy hz,H_expanded (add_nonneg hx hy) hz le_rfl,H_expanded hx hy le_rfl,
    add_zero,add_zero,show weight 0 = 0 by simp [weight]]
  ring

theorem H_cover {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    H (a+x) (b+y) (c+z) - H a b c - H x y z =
    H (a+b+c) (x+y+z) 0 - H a x 0 - H b y 0 - H c z 0 := by
  rw [H_expanded (add_nonneg ha hx) (add_nonneg hb hy) (add_nonneg hc hz),
    H_expanded ha hb hc,H_expanded hx hy hz,
    H_expanded (by positivity : 0 ≤ a+b+c) (by positivity : 0 ≤ x+y+z) le_rfl,
    H_expanded ha hx le_rfl,H_expanded hb hy le_rfl,H_expanded hc hz le_rfl]
  simp only [add_zero, show weight 0 = 0 by simp [weight],
    show a+x+(b+y)+(c+z) = a+b+c+(x+y+z) by ring]
  ring

theorem H_binary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : H a b 0 ≤ a+b := by
  have z := H_le_tangent ha hb le_rfl (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) le_rfl (by intro; norm_num) (by intro; norm_num) id
  norm_num [tangent,lg_two] at z
  exact z

end
end MSSC.Edition2.Profile
