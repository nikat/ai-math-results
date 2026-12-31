import MSSC.ProfileRateRound

/-! Logarithms of finite factorials and binomial coefficients.
Telescoping the increments of x log x suffices at logarithmic precision.
No asymptotic factorial formula is required. -/

namespace MSSC.Edition2.Profile
noncomputable section

def kappa : ℝ := 1 / Real.log 2

theorem kappa_pos : 0 < kappa := div_pos one_pos logTwo

theorem kappa_le : kappa ≤ 2 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at a
  exact (div_le_iff₀ logTwo).mpr (by linarith only [a])

theorem lg_one : lg 1 = 0 := by simp [lg]

theorem lg_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (lg y - lg x) ≤ (y-x)*kappa := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hx' : x*(y/x-1) = y-x := by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one]
  have e := mul_le_mul_of_nonneg_left h hx.le
  rw [hx'] at e
  unfold lg kappa
  rw [← sub_div,← mul_div_assoc,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right e logTwo.le

def gap (n : ℕ) : ℝ := lg n.factorial - weight n + n*kappa

theorem gap_step (n : ℕ) (hn : 0 < n) :
    gap n ≤ gap (n+1) ∧ gap (n+1) ≤ gap n + (lg (n+1) - lg n) := by
  have hp : (0:ℝ) < n := by positivity
  have f := lg_step hp (by positivity : (0:ℝ) < n+1)
  have b := lg_step (by positivity : (0:ℝ) < n+1) hp
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [gap,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,weight,
    lg_mul (by positivity : (0:ℝ) < n+1) hf]
  constructor <;> linarith only [f,b]

theorem gap_pos (n : ℕ) (hn : 0 < n) :
    0 ≤ gap n ∧ gap n ≤ kappa + lg n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa [gap,weight,lg_one] using kappa_pos.le
    obtain ⟨h₀,h₁⟩ := ih (Nat.pos_of_ne_zero h)
    obtain ⟨g₀,g₁⟩ := gap_step n (Nat.pos_of_ne_zero h)
    refine ⟨h₀.trans g₀,?_⟩
    push_cast
    linarith only [h₁,g₁]

def bill (n : ℕ) : ℝ := 2 + lg ((n:ℝ)+1)

theorem two_le_bill (n : ℕ) : 2 ≤ bill n :=
  le_add_of_nonneg_right (lg_nonneg (by simp))

theorem bill_mono {m n : ℕ} (h : m ≤ n) : bill m ≤ bill n :=
  add_le_add_right (lg_mono (by positivity) (by gcongr)) _

theorem gap_range {n m : ℕ} (h : n ≤ m) : 0 ≤ gap n ∧ gap n ≤ bill m := by
  rcases n.eq_zero_or_pos with e|p
  · subst n
    have a := two_le_bill m
    simp [gap,weight,lg_one]
    linarith
  have le := gap_pos n p
  exact ⟨le.1,le.2.trans (add_le_add kappa_le
    (lg_mono (by positivity) (le_trans (by exact_mod_cast h : (n:ℝ) ≤ m)
      (le_add_of_nonneg_right zero_le_one))))⟩

theorem log_binomial {a b m : ℕ} (h : a+b ≤ m) :
    |lg ((a+b).choose a) - H a b 0| ≤ 2*bill m := by
  have exactCount : (a+b).choose a * a.factorial * b.factorial = (a+b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial
      (show a ≤ a+b from Nat.le_add_right a b)
  have eq := congrArg (fun n : ℕ => lg n) exactCount
  have p : (0:ℝ) < (a+b).choose a := by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have u : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have v : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  simp only [Nat.cast_mul,lg_mul p u,lg_mul (mul_pos p u) v] at eq
  have ga := gap_range (show a ≤ m by omega)
  have gb := gap_range (show b ≤ m by omega)
  have gc := gap_range h
  simp only [gap,Nat.cast_add] at ga gb gc
  rw [H_expanded (by positivity) (by positivity) le_rfl,
    add_zero,show weight 0 = 0 by simp [weight]]
  apply abs_le.mpr
  constructor <;> linarith only [ga.1,ga.2,gb.1,gb.2,gc.1,gc.2,eq,two_le_bill m]

end
end MSSC.Edition2.Profile
