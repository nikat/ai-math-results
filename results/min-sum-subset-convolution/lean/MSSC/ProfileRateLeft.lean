import MSSC.ProfileRateDonor

/-! The other two weighted rows, including empty colours. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

open MSSC.Edition2.Binary MSSC.Edition2.Binary.Site

private theorem left_price (z : Zone) :
    lg z.L.scale = ((z.j:ℝ)+z.l)*lg z.D + z.i*lg z.U +
      (((z.i:ℝ)+z.j)*lg z.D + z.l*lg z.V) := by
  have a := z.d
  have b := z.u
  have c := z.v
  change lg (leftWeight z.i z.j z.l z.D z.U z.V) = _
  rw [leftWeight,lg_product (by positivity) (by positivity),lg_product (by positivity) (by positivity),
    lg_product (by positivity) (by positivity),lg_power,lg_power,lg_power,lg_power,
    Nat.cast_add,Nat.cast_add]

private theorem left_mass (u v : ℕ) :
    lg ↑((left scale u v).off+(left scale u v).on:ℕ) =
      (maskBase u v).val + 1 + 2*lg scale := by
  rw [maskBase,Formula.val_log,lg_div (by have := scale_pos; positivity)
    (by have := scale_pos; positivity),lg_product (by have := scale_pos; positivity) scale_pos,
    lg_product (by decide) scale_pos,Nat.cast_ofNat,lg_two]
  have eq : (left scale u v).off+(left scale u v).on =
      2*scale*scale+u*scale+v*scale+u*v := by simp only [left]; ring
  rw [eq]; ring

theorem left_log (z : Zone) (h : z.D = scale) :
    lg (meanCost z.L) = z.n * (maskBase z.U z.V).val -
      z.i*lg ((z.U:ℝ)/scale) - z.l*lg ((z.V:ℝ)/scale) := by
  have a := z.u
  have b := z.v
  have c := scale_pos
  rw [lg_mean _ (left z.D z.U z.V) rfl,left_price,h,left_mass,
    lg_div (by positivity) (by positivity),lg_div (by positivity) (by positivity)]
  simp only [Zone.n,Nat.cast_add]
  ring

private theorem lg_ker_charge (a : ℕ) :
    lg ↑((2*a)^a:ℕ) = a * (1 + lg a) := by
  by_cases h : a = 0
  · simp [h,lg_one]
  rw [lg_power,lg_product (by decide) (by omega),Nat.cast_ofNat,lg_two]

private theorem lg_kernel {i j l : ℕ} (h : 0 < i+j+l) :
    lg (kerWeight i j l) = ((i:ℝ)+l)*(1+lg ((i:ℝ)+l)) + j*lg j := by
  have a : 0 < (2*(i+l))^(i+l) := by
    by_cases e : i+l=0
    · simp [e]
    exact Nat.pow_pos (by omega)
  have b : 0 < j^j := by
    by_cases e : j=0
    · simp [e]
    exact Nat.pow_pos (by omega)
  rw [kerWeight,inWeight,ite_eq_right (not_le.mpr h),lg_product a b,lg_ker_charge,
    lg_power,Nat.cast_add]

theorem kernel_log (z : Zone) :
    lg (meanCost z.K) = H z.j ((z.i:ℝ)+z.l) 0 - ((z.i:ℝ)+z.l) := by
  rw [lg_mean _ (kernel z.i z.j z.l) rfl,show z.K.scale=kerWeight z.i z.j z.l by rfl,
    H_expanded (by positivity) (by positivity) le_rfl,add_zero,
    show (z.j:ℝ)+(z.i+z.l)=z.i+z.j+z.l by ring]
  rcases (Nat.zero_le z.n).eq_or_lt with e|h
  · unfold Zone.n at e
    have i : z.i=0 := by omega
    have j : z.j=0 := by omega
    have l : z.l=0 := by omega
    simp [Zone.n,i,j,l,kerWeight,lg_one,weight]
  have e : (kernel z.i z.j z.l).off+(kernel z.i z.j z.l).on = 2*z.n := by
    unfold Zone.n at h ⊢
    simp only [kernel,ite_eq_right (not_le.mpr h)]
    ring
  rw [e,lg_product (by decide) h,Nat.cast_ofNat,lg_two,lg_kernel (i:=z.i) (j:=z.j) (l:=z.l) h]
  simp only [Zone.n,Nat.cast_add,weight]
  ring

end
end MSSC.Edition2.Profile
