import MSSC.ProfileRateFactorial

/-! The modulus used for changing integer block and suffix sizes.
The estimate is valid at zero as well as at positive coordinates. -/
namespace MSSC.Edition2.Profile
noncomputable section

private theorem weight_floor {x : ℝ} (hx : 0 ≤ x) : -2 ≤ weight x := by
  rcases hx.eq_or_lt with e|h
  · simp [← e,weight]
  have a := lg_step h one_pos
  rw [lg_one] at a
  unfold weight
  linarith only [a,kappa_le,mul_nonneg h.le kappa_pos.le]

private theorem weight_change {x y t : ℝ} {n : ℕ} (hy : 0 ≤ y) (h : y ≤ x)
    (u : x ≤ (n:ℝ)) (ht : x-y ≤ t) :
    |weight x - weight y| ≤ (t+1)*bill n := by
  have hx := hy.trans h
  have b := two_le_bill n
  have tp : 0 ≤ t := le_trans (sub_nonneg.mpr h) ht
  have htb : 2 ≤ (t+1)*bill n := by
    nlinarith only [b,tp,mul_nonneg tp (by linarith only [b] : 0 ≤ bill n)]
  rcases hx.eq_or_lt with ex|px
  · have ey : y = 0 := by linarith
    rw [ey,← ex,sub_self,abs_zero]
    linarith only [htb]
  refine abs_le.mpr ⟨?_,?_⟩
  · by_cases h1 : 1 ≤ x
    · have lb : weight y ≤ weight x := by
        rcases hy.eq_or_lt with ey|py
        · rw [← ey,weight,zero_mul,weight]
          exact mul_nonneg hx (lg_nonneg h1)
        exact (mul_le_mul_of_nonneg_left (lg_mono py h) hy).trans
          (mul_le_mul_of_nonneg_right h (lg_nonneg h1))
      linarith only [htb,lb]
    have ly : lg y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hy (by linarith)) logTwo.le
    have by0 : weight y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy ly
    linarith only [weight_floor hx,by0,htb]
  · have inc : y*(lg x-lg y) ≤ (x-y)*kappa := by
      rcases hy.eq_or_lt with ey|py
      · rw [← ey,zero_mul,sub_zero]
        exact mul_nonneg hx kappa_pos.le
      exact lg_step py px
    have z : lg x ≤ lg ((n:ℝ)+1) := lg_mono px (by linarith)
    have up : weight x - weight y ≤ (x-y)*bill n := by
      have q := mul_le_mul_of_nonneg_left (add_le_add z kappa_le) (sub_nonneg.mpr h)
      unfold weight bill
      linarith only [q,inc]
    exact up.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem weight_close {x y t : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ (n:ℝ)) (uy : y ≤ (n:ℝ)) (ht : |x-y| ≤ t) :
    |weight x - weight y| ≤ (t+1)*bill n := by
  rcases le_total y x with h|h
  · exact weight_change hy h ux ((le_abs_self _).trans ht)
  rw [abs_sub_comm] at ht ⊢
  exact weight_change hx h uy ((le_abs_self _).trans ht)

private theorem sum_close {x y z a b c t : ℝ} (hx : |x-a| ≤ t)
    (hy : |y-b| ≤ t) (hz : |z-c| ≤ t) : |(x+y+z)-(a+b+c)| ≤ 3*t := by
  rw [abs_le] at *
  constructor <;> linarith

theorem H_close {x y z a b c t : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : x+y+z ≤ (n:ℝ)) (v : a+b+c ≤ (n:ℝ))
    (e : |x-a| ≤ t) (f : |y-b| ≤ t) (g : |z-c| ≤ t) :
    |H x y z - H a b c| ≤ (6*t+4)*bill n := by
  have total := weight_close (by positivity) (by positivity) u v (sum_close e f g)
  have i := weight_close (n:=n) hx ha (by linarith) (by linarith) e
  have j := weight_close (n:=n) hy hb (by linarith) (by linarith) f
  have k := weight_close (n:=n) hz hc (by linarith) (by linarith) g
  rw [H_expanded hx hy hz,H_expanded ha hb hc]
  rw [abs_le] at total i j k ⊢
  constructor <;> linarith only [total.1,total.2,i.1,i.2,j.1,j.2,k.1,k.2]

end
end MSSC.Edition2.Profile
