module

public import OnlineTRP.Initial

/-! Join cumulative moments, and specialize to a constant first-moment slope. -/
@[expose] public section
noncomputable section
namespace OnlineTRP.Certificate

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
/-- Add a pair of increments vanishing at the join. The old-score constraint
uses only the upper bound on the first moment and monotonicity of the mass.
The debt constraint is supplied on the whole new interval. -/
theorem appendCurve {x f g l m y f' g' l' m' : ℝ}
    (hc : Good x f g l m) (hxy : x < y) (hy : y ≤ 1)
    (u v : ℝ → ℝ) (hu : u x = 0) (hv : v x = 0)
    (hs' : ValidSteps u v x y)
    (cap : ∀ z, x ≤ z → z ≤ y → J₀ z + v z ≤ B*(z-x))
    (hf : f' ≤ f + u y) (hg : g + u y ≤ g')
    (hl : l' ≤ l + v y) (hm : m + v y ≤ m')
    (hq : q ≤ x ∨ y < q ∨ (y = q ∧ g' ≤ 721/1000 ∧ 871/1000 ≤ l')) :
    Good y f' g' l' m' := by
  obtain ⟨c⟩ := hc
  have hx := c.range.1
  have hs := le_trans (show s ≤ cut by norm_num [s,cut]) hx
  have hhalf : 1/2 < x := lt_of_lt_of_le (by norm_num [s]) hs
  let F := splice c.F x u
  let L := splice c.L x v
  have keep (z : ℝ) (hz : z ≤ x) : F z = c.F z ∧ L z = c.L z :=
    ⟨left hz,left hz⟩
  have grow (z : ℝ) (hz : x ≤ z) :
      F z = c.F x + u z ∧ L z = c.L x + v z := ⟨right hz hu,right hz hv⟩
  have step : ValidSteps F L (1/2) y := by
    apply ValidSteps.glue (b := x)
    · intro a b ha hab hb
      obtain ⟨fa,la⟩ := keep a (hab.le.trans hb)
      obtain ⟨fb,lb⟩ := keep b hb
      rw [fa,la,fb,lb]
      exact c.steps a b ha hab hb
    · intro a b ha hab hb
      obtain ⟨fa,la⟩ := grow a ha
      obtain ⟨fb,lb⟩ := grow b (ha.trans hab.le)
      rw [fa,la,fb,lb]
      simpa only [Step, add_lt_add_iff_left, add_sub_add_left_eq_sub] using hs' a b ha hab hb
  have bounds : f' ≤ F y ∧ F y ≤ g' ∧ l' ≤ L y ∧ L y ≤ m' := by
    obtain ⟨fy,ly⟩ := grow y hxy.le
    rw [fy,ly]
    obtain ⟨f₁,f₂,l₁,l₂⟩ := c.bounds
    exact ⟨hf.trans (add_le_add f₁ le_rfl), (add_le_add f₂ le_rfl).trans hg,
      hl.trans (add_le_add l₁ le_rfl), (add_le_add l₂ le_rfl).trans hm⟩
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
    linarith only [hA, cap z h.le hz', J_nonneg (hz'.trans hy),
      mul_nonneg (show 0 ≤ B-2 by norm_num [B]) (sub_nonneg.mpr h.le),
      mul_nonneg (sub_nonneg.mpr (hs.trans h.le)) (sub_nonneg.mpr hF.le),
      mul_nonneg (sub_nonneg.mpr h.le) hxF.le]
  · intro z hz hz'
    rcases le_or_gt z x with h | h
    · rw [(keep z h).2]
      exact c.late z hz h
    rw [(grow z h.le).2]
    linarith only [c.late x hs le_rfl, J_nonneg (hxy.le.trans hy), cap z h.le hz']
  · intro hqy
    rcases hq with h|h|⟨rfl,hg',hl'⟩
    · rw [(keep q h).1,(keep q h).2]
      exact c.fresh h
    · exact (h.not_ge hqy).elim
    · exact ⟨bounds.2.1.trans hg',hl'.trans bounds.2.2.1⟩

set_option maxHeartbeats 800000 in
theorem extend {x f g l m y f' g' l' m' u v : ℝ}
    (hc : Good x f g l m) (hxy : x < y) (hy : y ≤ z₀)
    (hlog : u ≤ Real.log (y/x)) (hlog' : Real.log (y/x) ≤ v)
    (hf : f' ≤ f + B/2*u) (hg : g + B/2*v ≤ g')
    (hl : l' ≤ l + B*(y-x)) (hm : m+B*(y-x) ≤ m')
    (hq : q ≤ x ∨ y < q ∨ (y = q ∧ g' ≤ 721/1000 ∧ 871/1000 ≤ l')) :
    Good y f' g' l' m' := by
  have hx : cut ≤ x := hc.elim fun c => c.range.1
  have x0 := lt_of_lt_of_le (show 0 < cut by norm_num [cut]) hx
  have hp2 := half_pos Bpos
  refine appendCurve hc hxy (hy.trans (by norm_num [z₀]))
    (fun z => B/2*Real.log (z/x)) (fun z => B*(z-x))
    (by simp [div_self x0.ne']) (by simp) ?_ ?_
    (hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hp2.le)))
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog' hp2.le)).trans hg) hl hm hq
  · intro a b ha hab _
    simpa only [zero_add] using log_step x0 Bpos ha hab 0 0
  · intro z _ hz
    rw [J_zero (hz.trans hy),zero_add]

end OnlineTRP.Certificate
