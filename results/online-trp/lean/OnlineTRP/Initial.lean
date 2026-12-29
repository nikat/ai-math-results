module

public import OnlineTRP.Curve

/-! The initial piece saturates the first moment inequality. -/
@[expose] public section
noncomputable section
namespace OnlineTRP.Certificate

private theorem exp_step {x y f g l m d p t : ℝ} (xy : x < y)
    (hp : 0 < p)
    (hx : f+d = p * Real.exp ((x-t)/s))
    (hy : g+d = p * Real.exp ((y-t)/s))
    (hm : m-l = 2*d*(y-x)+2*(y-s)*g-2*(x-s)*f) :
    Step x y f g l m := by
  have hs : 0 < s := by norm_num [s]
  have grow : f < g := by
    have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (div_lt_div_of_pos_right (show x-t < y-t by linarith) hs)) hp
    linarith
  have a1 : (g+d)*((x-y)/s+1) < f+d := by
    rw [hx, hy, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hp
    calc
      _ < Real.exp ((y-t)/s) * Real.exp ((x-y)/s) :=
        mul_lt_mul_of_pos_left (Real.add_one_lt_exp
          (div_ne_zero (sub_ne_zero.mpr xy.ne) hs.ne')) (Real.exp_pos _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have a2 : (f+d)*((y-x)/s+1) ≤ g+d := by
    rw [hx, hy, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc
      _ ≤ Real.exp ((x-t)/s) * Real.exp ((y-x)/s) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  field_simp at a1 a2
  exact ⟨grow, by linarith only [a1, hm], by linarith only [a2, hm]⟩

theorem init_F : F₀ (1/2) = a := by
  norm_num [F₀, first, s]

theorem init_L : L₀ (1/2) = F₀ (1/2) := by
  unfold L₀ A₀
  rw [init_F]
  norm_num [B, V, a, s]

theorem at_s {z : ℝ} (hz : s ≤ z) : F₀ z = second z := by
  rcases hz.eq_or_lt with rfl|lt
  · simp [F₀, second]
  · exact ite_eq_right lt.not_ge

theorem start_steps : ValidSteps F₀ L₀ (1/2) cut := by
  apply ValidSteps.glue (b := s)
  · intro x y _ hxy hy
    have hx := hxy.le.trans hy
    apply exp_step (d := B) (t := 1/2) (p := B+a) hxy
    · norm_num [a, B, V, s]
    · simp [F₀, hx, first]
    · simp [F₀, hy, first]
    · unfold L₀ A₀
      rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
      ring
  · intro x y hx hxy _
    have hy := hx.trans hxy.le
    apply exp_step (d := B-1) (t := s) (p := B-1+first s) hxy
    · have h := Real.add_one_le_exp ((s-1/2)/s)
      unfold first
      norm_num [a, B, V, s] at h ⊢
      linarith
    · simp [at_s hx, second]
    · simp [at_s hy, second]
    · unfold L₀ A₀
      rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
      ring

theorem init_pos : 0 < F₀ (1/2) := by rw [init_F]; norm_num [a,V,s]

theorem D_le {z y : ℝ} (hz : z ≤ 1) (hy : 1/2 ≤ y) (hy' : y ≤ s) :
    D z y ≤ J₀ z := by
  have ht : s ≤ cut := by norm_num [s,cut]
  have hX := X_le hz
  have hpos : 0 < B-V := by norm_num [B,V]
  have he : V+B*z = 2*(B-V)*X z := by unfold X; field_simp; ring
  unfold J₀ D
  rw [he]
  split
  next hx =>
    rcases lt_trichotomy (X z) y with h|h|h
    · have k := (start_steps _ _ hx h (hy'.trans ht)).2.1
      linarith only [mul_lt_mul_of_pos_left k hpos]
    · rw [h]
    · have k := (start_steps _ _ hy h (hX.trans ht)).2.2
      linarith only [mul_le_mul_of_nonneg_left k hpos.le]
  next hx =>
    have k : 0 ≤ F₀ y ∧ F₀ y ≤ L₀ y := by
      rcases hy.eq_or_lt with rfl|hl
      · exact ⟨init_pos.le, init_L.ge⟩
      · have w := start_steps _ _ le_rfl hl (hy'.trans ht)
        exact ⟨init_pos.le.trans w.1.le, by linarith [init_L, w.2.1]⟩
    have aux : 2*X z*F₀ y ≤ L₀ y := by
      linarith only [k.2, mul_le_mul_of_nonneg_right (le_of_not_ge hx) k.1]
    linarith only [mul_le_mul_of_nonneg_left aux hpos.le]

theorem J_nonneg {z : ℝ} (hz : z ≤ 1) : 0 ≤ J₀ z := by
  by_cases hx : 1/2 ≤ X z
  · apply le_trans _ (D_le hz le_rfl (by norm_num [s]))
    unfold D
    rw [init_L, show V+B*z = 2*(B-V)*X z by unfold X B V; norm_num; ring]
    have h := mul_nonneg (show 0 ≤ B-V by norm_num [B,V])
      (mul_nonneg (sub_nonneg.mpr hx) init_pos.le)
    linarith only [h]
  · rw [J₀, ite_eq_right hx]

theorem J_zero {z : ℝ} (hz : z ≤ cut) : J₀ z = 0 := by
  have h : X z < 1/2 := by
    norm_num [X,B,V,cut] at hz ⊢
    linarith
  exact ite_eq_right h.not_ge

theorem initial_good {f g l m : ℝ} (hf : f ≤ F₀ cut) (hg : F₀ cut ≤ g)
    (hl : l ≤ L₀ cut) (hm : L₀ cut ≤ m) (hg' : g ≤ 1) (hm' : m ≤ B*cut-1) :
    Good cut f g l m := by
  refine ⟨⟨F₀,L₀,⟨le_rfl,by norm_num [cut]⟩,fun _ _ _ => ⟨rfl,rfl⟩,⟨init_pos,init_L⟩,
    start_steps,?_,?_,?_,hf,hg,hl,hm⟩⟩
  · intro z _ _
    unfold L₀ A₀
    linarith
  · intro z hz hz'
    have hhalf : 1/2 ≤ z := le_trans (by norm_num [s]) hz
    have hF : F₀ z ≤ F₀ cut := by
      rcases hz'.eq_or_lt with rfl|hlt
      · exact le_rfl
      · exact (start_steps z cut hhalf hlt le_rfl).1.le
    have hp : 0 ≤ F₀ z := by
      have hh : 1/2 < z := lt_of_lt_of_le (by norm_num [s]) hz
      exact init_pos.le.trans (start_steps _ _ le_rfl hh hz').1.le
    rw [J_zero hz', le_sub_iff_add_le, zero_add]
    apply le_min
    · unfold L₀ A₀
      rw [max_eq_left (sub_nonneg.mpr hz)]
      linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (hF.trans (hg.trans hg')))]
    · have hc := hm.trans hm'
      unfold L₀ A₀ at hc ⊢
      rw [max_eq_left (sub_nonneg.mpr (hz.trans hz'))] at hc
      rw [max_eq_left (sub_nonneg.mpr hz)]
      linarith only [hc, mul_nonneg (show 0 ≤ B-2 by norm_num [B]) (sub_nonneg.mpr hz'),
        mul_nonneg (sub_nonneg.mpr (hz.trans hz')) (sub_nonneg.mpr hF),
        mul_nonneg (sub_nonneg.mpr hz') hp]
  · norm_num [q,cut]

end OnlineTRP.Certificate
