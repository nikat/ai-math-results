import MSSC.PackDispatchCost

/-! The matrix is computed once per histogram. Its rows use at
most the rounded address width, and the number of columns is at
most the input dimension. The ideal space inequality pays for
their combined exponent without a rounding loss. -/
namespace MSSC.Edition2.Profile
noncomputable section
variable {D : Design} {c digit : ℕ}

namespace Sample
variable (s : Sample D)

theorem pool_bound : pool D s.N s.r s.i s.l s.j ≤ s.n := by
  change s.m + s.r*s.b ≤ _
  have h := s.full_length
  rw [Nat.add_mul,front,Rows.form_length] at h
  change s.m + (_ + (_ + ((s.z1+s.z2+s.z3)*s.b+_))) = _ at h
  have := Nat.mul_le_mul_right s.b s.width_room.2.1.le
  omega

theorem width_ideal : (s.w:ℝ) ≤ s.p.k0 (recipe D) := by
  have hx : (recipe D).HX.val ≤ (recipe D).sumX := by
    rw [Recipe.HX,Formula.val_ent,Nat.cast_zero,Recipe.sumX,Nat.cast_add]
    exact H_binary (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (s.rounded.t.1.trans s.ref.prices.2.1).trans
  rw [Mass.K,Mass.k0,mul_comm s.p.l]
  exact add_le_add (H_binary s.ref.x s.ref.y) (mul_le_mul_of_nonneg_right hx s.ref.ln)

theorem address_bits : s.w+s.n ≤ D.spaceRate*s.n/rateUnit := by
  have e := s.ref.prices.2.2.2.2.2.2.2.2.2.2.2.2
  rw [s.pn] at e
  have h := (add_le_add (le_refl (s.n:ℝ)) s.width_ideal).trans e
  rw [add_comm,mul_comm] at h
  apply (Nat.le_div_iff_mul_le unit_pos).mpr
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr unit_pos)).mp h

theorem address_bound : price D s.N s.i s.l s.j ≤ 2^(D.spaceRate*s.n/rateUnit) :=
  Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left s.pool_bound s.w).trans s.address_bits)

end Sample

private theorem rate_order (D : Design) (valid : D ∈ designs) : D.spaceRate ≤ D.timeRate := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

namespace Fixed
variable (F : Fixed D c digit)

theorem address_time (k : ℕ) (s : Sample D) :
    price D s.N s.i s.l s.j ≤ F.dispatchTime k s.n := by
  apply s.address_bound.trans
  unfold dispatchTime budget
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.pow_le_pow_right (by decide) ((Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (rate_order D s.hd))).trans (Nat.le_add_right ..))

end Fixed
end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Fixed.address_time
