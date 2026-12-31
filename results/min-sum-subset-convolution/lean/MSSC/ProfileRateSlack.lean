import MSSC.ProfileRateBudget

/-! Absorbing logarithmic costs by a fixed block size and an integer
polynomial. A single tangent of the logarithm suffices. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

theorem lg_le {x : ℝ} (hx : 0 < x) : lg x ≤ 2*x := by
  have h : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  calc
    _ = Real.log x * kappa := by rw [lg,kappa,mul_one_div]
    _ ≤ x*kappa := mul_le_mul_of_nonneg_right h kappa_pos.le
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right kappa_le hx.le

theorem bill_sublinear {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → a * bill n < δ*n := by
  let y := 8*(a+1)/δ
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (2*a*(2+lg y)/δ)
  refine ⟨m+1,fun n hn => ?_⟩
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have t := (div_lt_iff₀ hd).mp (hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega)))
  have h := lg_le (div_pos (by positivity : 0 < (n:ℝ)+1) hy)
  rw [lg_div (by positivity) hy] at h
  have s : 2*a * (2 * (((n:ℝ)+1)/y)) ≤ δ*n := by
    rw [← mul_div_assoc,← mul_div_assoc]
    apply (div_le_iff₀ hy).mpr
    rw [show δ*n*y = 8*(a+1)*n by unfold y; field_simp]
    have u := mul_le_mul_of_nonneg_left (show (n:ℝ)+1 ≤ 2*n by linarith only [p]) ha
    linarith only [u,p]
  have r := mul_le_mul_of_nonneg_left h ha
  unfold bill
  linarith only [r,s,t]

theorem lg_plus (n : ℕ) :
    1 ≤ lg ((n:ℝ)+2) ∧ lg ((n:ℝ)+2) ≤ bill n ∧ bill n ≤ 3 * lg ((n:ℝ)+2) := by
  have a := lg_mono (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [lg_two] at a
  have b := lg_mono (show (0:ℝ) < n+2 by positivity)
    (show (n:ℝ)+2 ≤ 2*(n+1) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [lg_mul (by norm_num) (by positivity),lg_two] at b
  have c := lg_mono (show (0:ℝ) < n+1 by positivity) (show (n:ℝ)+1 ≤ n+2 by linarith)
  unfold bill
  exact ⟨a,by linarith only [b],by linarith only [a,c]⟩

theorem lg_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg x ≤ lg y ↔ x ≤ y := by
  rw [lg,lg,div_le_div_iff_of_pos_right logTwo,Real.log_le_log_iff hx hy]

theorem lg_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg x < lg y ↔ x < y := by
  rw [← not_le,lg_le_iff hy hx,not_le]

theorem unit_pos : 0 < rateUnit := by decide
def slack : ℝ := 1 / (2*rateUnit : ℝ)
theorem slack_pos : 0 < slack := by have := unit_pos; unfold slack; positivity

def exponent (a n : ℕ) := a*n/rateUnit + n/(2*rateUnit)
def budget (a d n : ℕ) := (n+2)^d * 2^(exponent a n)

theorem exponent_floor (a n : ℕ) :
    (n:ℝ)*a/rateUnit + slack*n ≤ (exponent a n:ℝ) + 2 := by
  have h := unit_pos
  have u := (floor_pair (a*n) rateUnit h).2
  have v := (floor_pair n (2*rateUnit) (by omega)).2
  rw [Nat.cast_mul,mul_comm (a:ℝ)] at u
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  unfold exponent slack
  rw [Nat.cast_add,one_div,inv_mul_eq_div]
  linarith only [u,v]

theorem budget_pos (a d n : ℕ) : 0 < budget a d n := by unfold budget; positivity

theorem budget_log (a d n : ℕ) :
    lg (budget a d n) = d * lg ((n:ℝ)+2) + (exponent a n:ℝ) := by
  rw [budget,lg_product (by positivity) (by positivity),lg_power,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,lg_pow]

end
end MSSC.Edition2.Profile
