import MSSC.PackRowBound
import MSSC.ProfileRateCover

/-! Integer bound on all projected row counts for every address
prefix. The polynomial factor is explicit, including at n=0. -/
namespace MSSC.Edition2.Masks.Outer
open Binary MSSC.Edition2.Profile Covering.Quota

variable (z : Zone) (r b e t : Nat)

theorem mean :
    (2:ℝ)^(z.i+z.l) * meanCost z.K ≤ ((z.n:ℝ)+2)^6 * ways z.n z.j := by
  have h : z.j+(z.i+z.l) = z.n := by unfold Zone.n;omega
  have f : ways z.n z.j = subsets z.j (z.i+z.l) := by rw [subsets,h]
  have a := mean_pos z.K
  have b := subsets_pos z.j (z.i+z.l)
  rw [f,← lg_le_iff (by positivity) (by positivity),lg_mul (by positivity) a,
    lg_mul (by positivity) (by positivity),lg_pow,lg_pow_real,kernel_log,Nat.cast_add]
  have g := (abs_le.mp (subsets_gap h.le)).1
  rw [Nat.cast_add] at g
  norm_num
  linarith only [g,(lg_plus z.n).2.2]

theorem polynomial (good : z.K.Charge (Cost.constant r) b (image (t:=t) e))
    (ht : t ≤ z.i+z.l) :
    kernels z (r*b) e t ≤ (1+4*(z.n+2)^6)*ways z.n z.j := by
  have c : (2:ℝ)^z.n * (((kernels z (r*b) e t:ℝ)-ways z.n z.j)*z.K.scale)
      ≤ (2^t-1)*4*z.K.score.total := by
    exact_mod_cast charge z r b e t good
  have pos := z.K.positive
  have est : (kernels z (r*b) e t:ℝ)-ways z.n z.j ≤ ((2:ℝ)^t-1)*4*meanCost z.K := by
    rw [meanCost,← mul_div_assoc,le_div_iff₀ (by positivity)]
    convert c using 1
    ring
  have s : (2:ℝ)^t - 1 ≤ 2^(z.i+z.l) :=
    le_trans (sub_le_self _ zero_le_one) (pow_le_pow_right₀ (by norm_num) ht)
  have u := mul_le_mul_of_nonneg_right s (mean_pos z.K).le
  have p : (kernels z (r*b) e t:ℝ) ≤ (1+4*((z.n:ℝ)+2)^6)*ways z.n z.j := by
    linarith only [est,u,mean z]
  exact_mod_cast p

theorem row_bound (good : z.K.Charge (Cost.constant r) b (image (t:=t) e))
    (ht : t ≤ z.i+z.l) :
    rows z (r*b) e t ≤ (1+4*(z.n+2)^6)*ways z.n z.j*2^(z.i+z.l-t) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
  rw [row_price,mul_assoc,← pow_add,Nat.sub_add_cancel ht]
  exact Nat.mul_le_mul_right _ (polynomial z r b e t good ht)

end MSSC.Edition2.Masks.Outer
