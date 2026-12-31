import MSSC.PackDispatchCostPrice

/-! Translate the finite real charges into integer bounds on the
actual counts. In particular the cover of each letter enters once
per copy, before summing over the outer orders. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
variable {D : Design} (s : Sample D) {a c d k : ℕ}

theorem within.le {s : Sample D} {x : ℝ} (h : s.within a c d x) :
    x ≤ (budget a d s.n : ℝ) := by
  by_cases p : 0 ≤ x
  · have u : (1:ℝ) ≤ s.overhead c := by exact_mod_cast s.overhead_pos c
    exact (le_mul_of_one_le_right p u).trans h
  exact le_trans (le_of_not_ge p) (Nat.cast_nonneg _)

theorem cells_charge (hc : 2 ≤ c) :
    (s.cellLoad : ℝ) ≤ s.space1 * s.overhead c := by
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) (s.cut_bound hc) s.b
  rw [mul_pow] at b
  have eq : s.overhead c = (s.factorPoly c)^s.b := Nat.pow_mul ..
  rw [cellLoad,Nat.cast_mul,Nat.cast_pow,space1,eq,Nat.cast_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)

theorem menu_charge (pos : 0 < k) (large : s.height k ^ 2 ≤ s.n)
    {x : ℕ} (cap : s.A * x ≤ (budget a d s.n : ℝ)) :
    (s.menu large).count * x ≤ s.n^s.height k * 2^(s.n/k) * budget a d s.n := by
  have h := mul_le_mul_of_nonneg_right (s.menu_bound pos large) (Nat.cast_nonneg (α:=ℝ) x)
  rw [mul_assoc] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))

theorem menu_tensor (sized : s.Sized c d) (pos : 0 < k) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.tensorLoad ≤
      s.n^s.height k * 2^(s.n/k) * budget D.timeRate d s.n := by
  apply s.menu_charge pos large
  have h := sized.1.le
  simpa only [tensorLoad,work1,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

theorem menu_stream (sized : s.Sized c d) (pos : 0 < k) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.streamLoad ≤
      s.n^s.height k * 2^(s.n/k) * budget D.timeRate d s.n := by
  apply s.menu_charge pos large
  have h := sized.2.2.2.1.le
  simpa only [streamLoad,work4,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

theorem menu_cells (hc : 2 ≤ c) (sized : s.Sized c d) (pos : 0 < k)
    (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.cellLoad ≤
      s.n^s.height k * 2^(s.n/k) * budget D.timeRate d s.n := by
  apply s.menu_charge pos large
  refine (mul_le_mul_of_nonneg_left (s.cells_charge hc) s.A_pos.le).trans ?_
  have h := sized.2.2.2.2.2.1
  rw [space1,mul_comm (s.C:ℝ)]
  simpa only [within,work6,taskCount,mul_assoc] using h

theorem menu_width (sized : s.Sized c d) (pos : 0 < k) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * 2^(s.n+s.k0) ≤
      s.n^s.height k * 2^(s.n/k) * budget D.timeRate d s.n := by
  apply s.menu_charge pos large
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have u : s.A ≤ s.taskCount := le_mul_of_one_le_right s.A_pos.le (one_le_pow₀ s.Q_one)
  exact (mul_le_mul_of_nonneg_right u (by positivity)).trans sized.2.2.2.2.2.2.1.le

theorem space_cells (hc : 2 ≤ c) (sized : s.Sized c d) :
    s.cellLoad ≤ budget D.spaceRate d s.n :=
  Nat.cast_le (α:=ℝ) |>.mp ((s.cells_charge hc).trans sized.2.2.2.2.2.2.2.1)

theorem space_tensor (sized : s.Sized c d) :
    2^(s.b*s.phi+s.d+s.k0) ≤ budget D.spaceRate d s.n := by
  have h := sized.2.2.2.2.2.2.2.2.1.le
  unfold space2 at h
  exact_mod_cast h

theorem space_width (sized : s.Sized c d) :
    2^(s.n+s.k0) ≤ budget D.spaceRate d s.n := by
  have h := sized.2.2.2.2.2.2.2.2.2.2.le
  unfold space4 at h
  exact_mod_cast h

end
end MSSC.Edition2.Profile.Sample
