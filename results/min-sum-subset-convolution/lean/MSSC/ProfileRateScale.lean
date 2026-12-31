import MSSC.ProfileRateBridge

/-! Normalize the checked costs to the actual input length. -/

namespace MSSC.Edition2.Profile
noncomputable section
namespace Mass

def times (p : Mass) (c : ℝ) : Mass :=
  ⟨c*p.A,c*p.B,c*p.C,c*p.x,c*p.y,c*p.z,c*p.t,c*p.l,c*p.f,c*p.n⟩

variable (p : Mass) (c : ℝ) (v : Recipe)
theorem times_a : (p.times c).a = c*p.a := by simp [a,times,mul_add]
theorem times_d : (p.times c).d = c*p.d := by simp [d,times,mul_add]
theorem times_m : (p.times c).m = c*p.m := by simp [m,times,mul_add]
theorem times_p1 : (p.times c).p1 v = c*p.p1 v := by simp only [p1,times]; ring
theorem times_p2 : (p.times c).p2 v = c*p.p2 v := by simp only [p2,times]; ring
theorem times_p3 : (p.times c).p3 v = c*p.p3 v := by simp only [p3,times]; ring

private theorem bin (a b : ℝ) : H (c*a) (c*b) 0 = c * H a b 0 := by
  simpa only [mul_zero] using H_scale c a b 0

theorem times_hp : (p.times c).hp v = c*p.hp v := by
  simp only [hp,times_p1,times_p2,times_p3,H_scale]
theorem times_hg : (p.times c).hg = c*p.hg := H_scale c _ _ _
theorem times_hy : (p.times c).hy = c*p.hy := H_scale c _ _ _
theorem times_b0 : (p.times c).b0 = c*p.b0 := by rw [b0,b0,times_a]; exact bin c _ _
theorem times_s0 : (p.times c).s0 = c*p.s0 := by simp only [s0,times,← mul_add,bin]
theorem times_xy : (p.times c).xy = c*p.xy := bin c _ _
theorem times_mp : (p.times c).mp v = c*p.mp v := by
  rw [mp,mp,times_m]
  simp only [times]; ring
theorem times_k0 : (p.times c).k0 v = c*p.k0 v := by simp only [k0,times]; ring
theorem times_K : (p.times c).K v = c*p.K v := by
  rw [K,K,times_xy]
  simp only [times]; ring
theorem times_cells : (p.times c).cells v = c*p.cells v := by
  rw [cells,cells,times_hg,times_s0]
  simp only [times]; ring
theorem times_task : (p.times c).task v = c*p.task v := by
  rw [task,task,times_hp,times_hg,times_hy]
  simp only [times]; ring
theorem times_split : (p.times c).splitCost v = c*p.splitCost v := by
  rw [splitCost,splitCost,times_task]
  simp only [times]; ring
theorem times_m0 : (p.times c).m0 = c*p.m0 := by
  rw [m0,m0,times_hg,times_b0,times_a]
  ring
theorem times_ell (u w : ℕ) : (p.times c).ell u w = c*p.ell u w := by
  rw [ell,ell,times_m]
  simp only [times]; ring

theorem Rates.times {p : Mass} {u w : ℕ} {c T S : ℝ} {v : Recipe}
    (h : p.Rates v u w T S) (hc : 0 ≤ c) :
    (p.times c).Rates v u w (c*T) (c*S) := by
  unfold Rates
  simp only [times_a,times_b0,times_d,times_mp,times_m,times_k0,times_K,times_cells,
    times_task,times_split,times_s0,times_m0,times_ell,
    show (p.times c).l = c*p.l from rfl,show (p.times c).t = c*p.t from rfl,
    show (p.times c).n = c*p.n from rfl]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left h1 hc
  · exact mul_le_mul_of_nonneg_left h2 hc
  · simpa only [mul_add,mul_sub,mul_assoc,mul_max_of_nonneg _ _ hc,mul_zero] using mul_le_mul_of_nonneg_left h3 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h4 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h5 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h6 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h7 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h8 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h9 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h10 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h11 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h12 hc
  · simpa only [mul_add,mul_sub,mul_assoc] using mul_le_mul_of_nonneg_left h13 hc
end Mass

end
end MSSC.Edition2.Profile
