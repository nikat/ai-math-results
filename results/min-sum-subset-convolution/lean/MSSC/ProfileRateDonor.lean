import MSSC.ProfileRateWidths

import MSSC.PackProfileMap

/-! The exact uniform mean of the integer scores, normalized by the
weight of a counted pair. The all-blank case has its own unit score. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

open MSSC.Edition2.Binary MSSC.Edition2.Binary.Site

def meanCost {n : ℕ} (q : Cost n) : ℝ := (q.score.total:ℝ) / (2^n * q.scale)

theorem total_pos {n : ℕ} (q : Cost n) : 0 < (q.score.total:ℝ) := by
  exact_mod_cast (show 0 < q.score.total from q.score.pos)

theorem mean_pos {n : ℕ} (q : Cost n) : 0 < meanCost q := by
  have := q.positive
  exact div_pos (total_pos q) (by positivity)

theorem lg_mean {n : ℕ} (q : Cost n) (u : Weights)
    (e : q.score.f = u.score) :
    lg (meanCost q) = n * lg (↑(u.off+u.on:ℕ)) - n - lg q.scale := by
  have := q.positive
  rw [meanCost,lg_div (total_pos q) (by positivity),lg_mul (by positivity) (by positivity),lg_pow]
  have r : q.score.total = ↑((u.off+u.on)^n : ℕ) := by
    rw [Metric.total,e,Weights.total]
    simp
  rw [r,Int.cast_natCast,lg_power]
  ring

theorem lg_pow_real (x : ℝ) (n : ℕ) : lg (x^n) = n*lg x := by
  rw [lg,Real.log_pow,mul_div_assoc,lg]

private theorem lg_colour (i : ℕ) :
    lg ↑((2*(i*i))^i:ℕ) = i * (1+2*lg i) := by
  by_cases h : i = 0
  · simp [h,lg_one]
  have p : (0:ℝ) < i := by positivity
  rw [lg_power,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,lg_mul (by norm_num) (mul_pos p p),
    lg_mul p p,lg_two,two_mul]

private theorem lg_blank {i j l : ℕ} (h : 0 < i+l) :
    lg ↑((blankWeight i j l)^j:ℕ) = j * (lg j + lg ((i:ℝ)+l)) := by
  rw [lg_power]
  by_cases e : j = 0
  · simp [e]
  rw [blankWeight,ite_eq_right (not_le.mpr h),Nat.cast_mul,
    lg_mul (by positivity) (by positivity),Nat.cast_add]

private theorem donor_price {i j l : ℕ} (h : 0 < i+l) :
    lg (donorWeight i j l) = j*(lg j + lg ((i:ℝ)+l)) +
      (i*(1+2*lg i)+l*(1+2*lg l)) := by
  have t := MSSC.Edition2.Binary.Site.donor_pos i j l
  unfold donorWeight at t ⊢
  have u := Nat.pos_of_mul_pos_right t
  have v := Nat.pos_of_mul_pos_left t
  rw [lg_product u v,lg_product (Nat.pos_of_mul_pos_right v) (Nat.pos_of_mul_pos_left v),
    lg_colour,lg_colour,lg_blank h]

private theorem donor_mass {i j l : ℕ} (h : 0 < i+l) :
    lg ↑((donor i j l).off+(donor i j l).on:ℕ) =
      1 + lg ((i:ℝ)+l) + lg ((i:ℝ)+j+l) := by
  have eq : (donor i j l).off+(donor i j l).on = 2*(i+l)*(i+j+l) := by
    unfold donor
    rw [ite_eq_right (not_le.mpr h)]
    dsimp
    ring
  have a : 0 < i+j+l := by omega
  rw [eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,lg_mul (by positivity) (by positivity),
    lg_mul (by norm_num) (by positivity),lg_two,Nat.cast_add,Nat.cast_add,Nat.cast_add]

private theorem donor_formula (i j l : ℕ) :
    ↑(i+j+l:ℕ) * lg ↑((donor i j l).off+(donor i j l).on:ℕ) - ↑(i+j+l:ℕ) -
      lg (donorWeight i j l) = 2*H i j l - (H j ((i:ℝ)+l) 0 + ((i:ℝ)+l)) := by
  rw [H_expanded (by positivity) (by positivity) (by positivity),
    H_expanded (by positivity) (by positivity) le_rfl,add_zero,
    show (j:ℝ)+(i+l)=i+j+l by ring,show weight 0 = 0 by simp [weight]]
  rcases (Nat.zero_le (i+l)).eq_or_lt with e|h
  · have hi : i = 0 := by omega
    have hl : l = 0 := by omega
    simp [hi,hl,donor,donorWeight,blankWeight,lg_two,lg_one,weight]
  rw [donor_mass h,donor_price h,Nat.cast_add,Nat.cast_add]
  unfold weight
  ring

theorem donor_log (z : Zone) :
    lg (meanCost z.M) = 2*H z.i z.j z.l - (H z.j ((z.i:ℝ)+z.l) 0 + ((z.i:ℝ)+z.l)) := by
  rw [lg_mean _ (donor z.i z.j z.l) rfl]
  exact donor_formula ..

theorem right_log (z : Zone) : lg (meanCost z.R) = z.n * lg (5/2) := by
  rw [lg_mean _ right rfl]
  have h : (↑(right.off+right.on:ℕ):ℝ) = 5 := by norm_num [right]
  rw [h,show z.R.scale=1 by rfl,Nat.cast_one,lg_one,lg_div (by norm_num) (by norm_num),lg_two]
  ring

end
end MSSC.Edition2.Profile
