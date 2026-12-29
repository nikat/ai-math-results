module

public import OnlineTRP.Initial

/-! Extend a curve with a piece of constant first-moment slope. -/
@[expose] public section
noncomputable section
namespace OnlineTRP.Certificate

private theorem affine_le {x y z u v : ℝ} (xy : x < y) (xz : x ≤ z) (zy : z ≤ y)
    (h : u*x + v ≤ 0) (k : u*y + v ≤ 0) : u*z + v ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr xy)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr zy) h,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xz) k]

private theorem T_eq {z : ℝ} (hz : cut ≤ z) : T z = B*z-1 := by
  apply min_eq_right
  unfold cut at hz
  unfold B V
  linarith

private theorem interpolate {x y z p m : ℝ} (hx : cut ≤ x) (hy : y ≤ 1)
    (xy : x < y) (xz : x ≤ z) (zy : z ≤ y)
    (h : J₀ x ≤ T x - m) (k : J₀ y ≤ B*y-1 - (m+p*(y-x))) :
    J₀ z ≤ T z - (m+p*(z-x)) := by
  rw [T_eq hx] at h
  rw [T_eq (hx.trans xz)]
  unfold J₀
  split
  next hw =>
    have hs := X_le (zy.trans hy)
    have h₁ := (D_le (xy.le.trans hy) hw hs).trans h
    have h₂ := (D_le hy hw hs).trans k
    unfold D at h₁ h₂ ⊢
    have aux := affine_le (u := B*F₀ (X z)-B+p)
      (v := V*F₀ (X z)-(B-V)*L₀ (X z)+1+m-p*x) xy xz zy
      (by linarith only [h₁]) (by linarith only [h₂])
    linarith only [aux]
  next =>
    have h₁ := (J_nonneg (xy.le.trans hy)).trans h
    have h₂ := (J_nonneg hy).trans k
    have aux := affine_le (u := -B+p) (v := 1+m-p*x) xy xz zy
      (by linarith only [h₁]) (by linarith only [h₂])
    linarith only [aux]

private theorem log_step {x y p t : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hx : t ≤ x) (hxy : x < y) (f l : ℝ) :
    Step x y (f+p/2*Real.log (x/t)) (f+p/2*Real.log (y/t))
      (l+p*(x-t)) (l+p*(y-t)) := by
  have x0 := ht.trans_le hx
  have y0 := x0.trans hxy
  rw [Real.log_div x0.ne' ht.ne', Real.log_div y0.ne' ht.ne']
  have hu := Real.log_lt_sub_one_of_pos (div_pos y0 x0)
    (ne_of_gt ((one_lt_div x0).mpr hxy))
  have hl := Real.log_le_sub_one_of_pos (div_pos x0 y0)
  rw [Real.log_div y0.ne' x0.ne'] at hu
  rw [Real.log_div x0.ne' y0.ne'] at hl
  field_simp at hu hl
  exact ⟨by linarith only [mul_lt_mul_of_pos_left (Real.log_lt_log x0 hxy) hp],
    by linarith only [mul_lt_mul_of_pos_left hu hp],
    by linarith only [mul_le_mul_of_nonneg_left hl hp.le]⟩

private def splice (F : ℝ → ℝ) (x : ℝ) (g : ℝ → ℝ) (z : ℝ) :=
  if z ≤ x then F z else F x + g z

private theorem left {F : ℝ → ℝ} {x z : ℝ} {g : ℝ → ℝ} (h : z ≤ x) :
    splice F x g z = F z := ite_eq_left h

private theorem right {F : ℝ → ℝ} {x z : ℝ} {g : ℝ → ℝ} (h : x ≤ z) (hg : g x = 0) :
    splice F x g z = F x + g z := by
  rcases h.eq_or_lt with rfl|hl
  · rw [left le_rfl,hg,add_zero]
  · exact ite_eq_right hl.not_ge

set_option maxHeartbeats 800000 in
theorem extend {x f g l m y f' g' l' m' p j u v : ℝ}
    (hc : Good x f g l m) (hxy : x < y) (hy : y ≤ 1)
    (hp : 0 < p) (hp' : p ≤ B)
    (hj : J₀ y ≤ j) (hc' : m' + j ≤ B*y-1)
    (hlog : u ≤ Real.log (y/x)) (hlog' : Real.log (y/x) ≤ v)
    (hf : f' ≤ f + p/2*u) (hg : g + p/2*v ≤ g')
    (hl : l' ≤ l + p*(y-x)) (hm : m+p*(y-x) ≤ m')
    (hq : q ≤ x ∨ y < q ∨ (y = q ∧ g' ≤ 721/1000 ∧ 871/1000 ≤ l')) :
    Good y f' g' l' m' := by
  obtain ⟨c⟩ := hc
  have hx := c.range.1
  have hs := le_trans (show s ≤ cut by norm_num [s,cut]) hx
  have hhalf : 1/2 < x := lt_of_lt_of_le (by norm_num [s]) hs
  have x0 : 0 < x := lt_trans (by norm_num) hhalf
  let F := splice c.F x (fun z => p/2*Real.log (z/x))
  let L := splice c.L x (fun z => p*(z-x))
  have keep (z : ℝ) (hz : z ≤ x) : F z = c.F z ∧ L z = c.L z :=
    ⟨left hz,left hz⟩
  have grow (z : ℝ) (hz : x ≤ z) :
      F z = c.F x + p/2*Real.log (z/x) ∧ L z = c.L x+p*(z-x) :=
    ⟨right hz (by simp [div_self x0.ne']),right hz (by simp)⟩
  have step : ValidSteps F L (1/2) y := by
    apply ValidSteps.glue (b := x)
    · intro a b ha hab hb
      obtain ⟨fa,la⟩ := keep a (hab.le.trans hb)
      obtain ⟨fb,lb⟩ := keep b hb
      rw [fa,la,fb,lb]
      exact c.steps a b ha hab hb
    · intro a b ha hab _
      obtain ⟨fa,la⟩ := grow a ha
      obtain ⟨fb,lb⟩ := grow b (ha.trans hab.le)
      rw [fa,la,fb,lb]
      exact log_step x0 hp ha hab _ _
  have bounds : f' ≤ F y ∧ F y ≤ g' ∧ l' ≤ L y ∧ L y ≤ m' := by
    obtain ⟨fy,ly⟩ := grow y hxy.le
    rw [fy,ly]
    obtain ⟨f₁,f₂,l₁,l₂⟩ := c.bounds
    have hp2 : 0 ≤ p/2 := by linarith
    exact ⟨hf.trans (add_le_add f₁ (mul_le_mul_of_nonneg_left hlog hp2)),
      (add_le_add f₂ (mul_le_mul_of_nonneg_left hlog' hp2)).trans hg,
      hl.trans (by linarith),by linarith⟩
  refine ⟨⟨F,L,⟨hx.trans hxy.le,hy⟩,?_,?_,step,?_,?_,?_,bounds⟩⟩
  · intro z hz hz'
    rw [(keep z (hz'.trans hx)).1,(keep z (hz'.trans hx)).2]
    exact c.init z hz hz'
  · rw [(keep _ hhalf.le).1,(keep _ hhalf.le).2]
    exact c.start
  · intro z hz hz'
    rcases le_or_gt z x with h | h
    · rw [(keep z h).1,(keep z h).2]
      exact c.old z hz h
    have hF := (step x z hhalf.le h hz').1
    rw [(keep x le_rfl).1] at hF
    have hxF := c.start.1.trans (c.steps _ _ le_rfl hhalf le_rfl).1
    have hA := c.old x hhalf.le le_rfl
    unfold A₀ at hA ⊢
    rw [max_eq_left (sub_nonneg.mpr hs)] at hA
    rw [max_eq_left (sub_nonneg.mpr (hs.trans h.le)),(grow z h.le).2]
    linarith only [hA,
      mul_nonneg (show 0 ≤ 2*B-2-p by linarith only [hp', show 2 ≤ B by norm_num [B]])
        (sub_nonneg.mpr h.le),
      mul_nonneg (sub_nonneg.mpr (hs.trans h.le)) (sub_nonneg.mpr hF.le),
      mul_nonneg (sub_nonneg.mpr h.le) hxF.le]
  · intro z hz hz'
    rcases le_or_gt z x with h | h
    · rw [(keep z h).2]
      exact c.late z hz h
    rw [(grow z h.le).2]
    apply interpolate hx hy hxy h.le hz' (c.late x hs le_rfl)
    have hL := bounds.2.2.2
    rw [(grow y hxy.le).2] at hL
    linarith only [hL, hj, hc']
  · intro hqy
    rcases hq with h|h|⟨rfl,hg',hl'⟩
    · rw [(keep q h).1,(keep q h).2]
      exact c.fresh h
    · exact (h.not_ge hqy).elim
    · exact ⟨bounds.2.1.trans hg',hl'.trans bounds.2.2.1⟩

end OnlineTRP.Certificate
