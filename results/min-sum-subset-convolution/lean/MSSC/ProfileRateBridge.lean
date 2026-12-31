import MSSC.ProfileRateMass

/-! Read the checked charges back as inequalities for the seven
work terms and four space terms, before taking any tangents. -/

namespace MSSC.Edition2.Profile
noncomputable section
open Costs Charge Mass Coordinate
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def allowance (rate : ℕ) (r : Ray) : ℝ :=
  (r .count:ℝ) * ((rate * (full/rateUnit) : ℕ) : ℝ)

theorem allowance_eq (rate : ℕ) (r : Ray) :
    allowance rate r = (ofRay r).n * rate / rateUnit := by
  unfold allowance ofRay
  have e : full/rateUnit * rateUnit = full := by decide
  have u : (0:ℝ) < rateUnit := by exact_mod_cast (by decide : 0 < rateUnit)
  rw [eq_div_iff u.ne']
  push_cast
  have eq : (((full/rateUnit : ℕ) : ℝ)) * rateUnit = full := by exact_mod_cast e
  change _ = ((full:ℝ) * r .count)*rate
  rw [← eq]
  ring

private theorem valid_cons (a : Charge) (cs : List Charge) (r : Ray) :
    Valid (a::cs) r ↔ actual r a ≤ 0 ∧ Valid cs r := by
  simp only [Valid,List.mem_cons]
  exact ⟨fun h => ⟨h _ (.inl rfl),fun f hf => h f (.inr hf)⟩,fun ⟨h,j⟩ f hf =>
    hf.elim (fun e => e.symm ▸ h) (j f)⟩

private theorem valid_nil (r : Ray) : Valid [] r := by simp [Valid]

private theorem valid_append (as bs : List Charge) (r : Ray) :
    Valid (as++bs) r ↔ Valid as r ∧ Valid bs r := by
  simp only [Valid,List.mem_append]
  exact ⟨fun h => ⟨fun f hf => h f (.inl hf),fun f hf => h f (.inr hf)⟩,
    fun ⟨h,j⟩ f hf => hf.elim (h f) (j f)⟩

private theorem val_time (D : Design) (r : Ray) :
    actual r (timeFee D) = -allowance D.timeRate r := by
  change (r .count:ℝ) * -((D.timeRate*(full/rateUnit) : ℕ) : ℝ) = _
  rw [mul_neg]; rfl

private theorem val_space (D : Design) (r : Ray) :
    actual r (spaceFee D) = -allowance D.spaceRate r := by
  change (r .count:ℝ) * -((D.spaceRate*(full/rateUnit) : ℕ) : ℝ) = _
  rw [mul_neg]; rfl

private theorem val_pos (r : Ray) (u : Lin) : actual r (pos u) = Lin.get r u := by
  change (Lin.get r u : ℝ)*((1:ℕ):ℝ) = _
  simp

private theorem val_neg (r : Ray) (u : Lin) :
    actual r (negCost u) = - (Lin.get r u : ℝ) := by
  change (Lin.get r u : ℝ)* -((1:ℕ):ℝ) = _
  simp

private theorem val_add (r : Ray) (a b : Charge) :
    actual r (a+b) = actual r a + actual r b := rfl

private theorem val_dot (r : Ray) (u : Lin) (f : Formula) :
    actual r (dot u f) = (Lin.get r u:ℝ)*f.val := rfl

private theorem val_anchor (r s : Ray) (a b c : Lin) :
    actual r (anchor s a b c) = H (Lin.get r a) (Lin.get r b) (Lin.get r c) := rfl

private theorem val_loss (r : Ray) (a b c : Lin) :
    actual r (loss a b c) = - H (Lin.get r a) (Lin.get r b) (Lin.get r c) := rfl

private theorem val_mask (r : Ray) (u w : ℕ) :
    actual r (linearMask u w) = (ofRay r).ell u w := by
  simp only [linearMask,val_add,val_dot,Formula.val_neg,Formula.val_log,mul_neg,sub_eq_add_neg,
    ell,m,ofRay]
  change ((↑(r .A + r .B + r .C):ℝ) * _ + -((r .A:ℝ)*_) + -((r .C:ℝ)*_)) = _
  push_cast
  rfl

private theorem get_add (r : Ray) (u v : Lin) :
    Lin.get r (u+v) = Lin.get r u + Lin.get r v := rfl

private theorem get_zero (r : Ray) : Lin.get r 0 = 0 := rfl

private theorem cap_values {r : Ray} {d : Recipe} (h : Valid (caps d) r) :
    (ofRay r).t ≤ (ofRay r).a ∧ (ofRay r).t ≤ (ofRay r).K d := by
  simp only [caps,valid_cons,valid_nil,and_true,val_add,val_pos,val_neg,val_dot,
    val_loss,Formula.val_neg,mul_neg,Coordinate.a,get_add,get_zero,Nat.cast_add,Nat.cast_zero] at h
  simp only [Mass.a,ofRay,K,xy]
  change ((r .t:ℝ) + -((r .A:ℝ) + r .C) ≤ 0) ∧
    ((r .t:ℝ) + -H (r .x) (r .y) 0 + -((r .lam:ℝ)*d.HX.val) ≤ 0) at h
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem get_mul (r : Ray) (k : ℕ) (u : Lin) :
    Lin.get r (Lin.mul k u) = k*Lin.get r u := rfl

theorem common_values {r s : Ray} {D : Design} {v : Recipe} {c : Charge}
    (h : Valid (common D v s c) r) :
    (ofRay r).Common v (actual r c) (allowance D.timeRate r) (allowance D.spaceRate r) := by
  simp only [common,valid_cons,valid_nil,and_true,val_add,val_anchor,val_time,val_space,val_pos,
    val_neg,val_dot,Formula.val_neg,Formula.val_log,Formula.val_int,
    Coordinate.a,g,dY,get_add,get_mul,get_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
    Nat.cast_ofNat,Nat.cast_one,div_one,mul_neg,← sub_eq_add_neg,sub_nonpos] at h
  simp only [Mass.Common,b0,Mass.a,mp,m,Mass.d,Mass.cells,hg,s0,k0,ofRay]
  exact h

private theorem center_values {D : Design} {v : Recipe} {r : Ray}
    (h : Valid (center D v) r) :
    (ofRay r).Rates v v.nearA v.nearB (allowance D.timeRate r) (allowance D.spaceRate r) := by
  unfold center at h
  rw [valid_append,valid_append] at h
  obtain ⟨⟨hcap,hfirst⟩,rest⟩ := h
  obtain ⟨ht,hk⟩ := cap_values hcap
  have hr := common_values rest
  have he : (ofRay r).splitCost v =
      actual r (anchor (uniform v) (Coordinate.p1 v) (Coordinate.p2 v) (Coordinate.p3 v) +
       loss Coordinate.A Coordinate.B Coordinate.C +
       loss Coordinate.x Coordinate.y Coordinate.z + dot lam (-(v.HZ + v.HX))) := by
    simp only [Mass.split_eq,hp,Mass.p1,Mass.p2,Mass.p3,hg,hy,ofRay,val_add,val_anchor,
      val_loss,val_dot,Formula.val_neg,Formula.val_add,Coordinate.p1,Coordinate.p2,
      Coordinate.p3,get_add,get_mul,Nat.cast_add,Nat.cast_mul,sub_eq_add_neg]
    rfl
  rw [← he] at hr
  simp only [valid_cons,valid_nil,and_true,val_add,val_anchor,val_time,val_pos,val_neg,
    val_dot,val_mask,val_loss,Formula.val_neg,Formula.val_int,Formula.val_sub,Formula.val_add,
    Coordinate.a,Coordinate.p1,Coordinate.p2,Coordinate.p3,dY,
    get_add,get_mul,get_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
    mul_neg,← sub_eq_add_neg,sub_nonpos] at hfirst
  let p := ofRay r
  let T := allowance D.timeRate r
  change
    p.hp v - p.ac - p.s0 + p.l*((v.phi:ℝ)-v.HH.val+v.HX.val) + p.d ≤ T ∧
    p.hp v - p.ac - p.s0 + p.l*((v.phi:ℝ)-v.HH.val+v.HX.val) + p.d +
      p.a - p.t - p.l*v.W ≤ T ∧
    p.hp v + p.ac - p.a - p.xy + p.l*(v.M1.val - v.HZ.val - v.HX.val) + p.t ≤ T ∧
    p.hp v - p.hg + p.ell v.nearA v.nearB + p.t - p.l*v.r ≤ T at hfirst
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hfirst
  have g : p.hg = p.b0 + p.ac := groupG r
  have y : p.hy = p.s0 + p.xy := groupY r
  apply Mass.from_common p ht hk _ _ _ hr
  · rw [Mass.task,K,g,y,add_max]
    apply max_le <;> linarith only [h₀,h₁]
  · rw [Mass.split_eq,m0,g,y]
    linarith only [h₂]
  · rw [Mass.split_eq,K,y]
    linarith only [h₃]

private theorem exterior_values {D : Design} {v : Recipe} {r : Ray}
    (h : Valid (exterior D v) r) (h0 : r .lam = 0) (hf : r .eta = 0) :
    (ofRay r).Rates v outerA outerB (allowance D.timeRate r) (allowance D.spaceRate r) := by
  unfold exterior at h
  rw [valid_append,valid_append] at h
  obtain ⟨⟨hcap,hfirst⟩,rest⟩ := h
  obtain ⟨ht,hk⟩ := cap_values hcap
  have hr := common_values rest
  have he : (ofRay r).splitCost v =
      actual r (anchor (outerAnchor v) g dY 0 + loss Coordinate.A Coordinate.x 0 +
        loss Coordinate.B Coordinate.y 0 + loss Coordinate.C Coordinate.z 0) := by
    rw [outer_cover v r hf h0]
    simp only [val_add,val_anchor,val_loss,g,dY,get_add,get_zero,Nat.cast_add,Nat.cast_zero,
      ← sub_eq_add_neg,m,Mass.d,ofRay]
    rfl
  rw [← he] at hr
  simp only [valid_cons,valid_nil,and_true,val_add] at hfirst
  simp only [val_add] at he
  rw [← he] at hfirst
  simp only [val_anchor,val_time,val_pos,val_neg,
    val_mask,Coordinate.a,dY,get_add,get_zero,Nat.cast_add,Nat.cast_zero,
    ← sub_eq_add_neg,sub_nonpos] at hfirst
  let p := ofRay r
  let T := allowance D.timeRate r
  change
    p.splitCost v + p.b0 + p.a + p.d + (p.x+p.y) - p.t ≤ T ∧
    p.splitCost v + p.b0 + p.ac + p.ac - p.a + p.s0 + p.t ≤ T ∧
    p.splitCost v + p.ell outerA outerB + p.hy + p.t ≤ T at hfirst
  obtain ⟨h₁,h₂,h₃⟩ := hfirst
  have hG : p.hg = p.b0 + p.ac := groupG r
  have hY : p.hy = p.s0 + p.xy := groupY r
  have hl : p.l = 0 := by simp only [p,ofRay,h0,Nat.cast_zero]
  have ha : p.xy ≤ p.x+p.y := H_binary (by unfold p ofRay; positivity) (by unfold p ofRay; positivity)
  apply Mass.from_common p ht hk _ _ _ hr
  · rw [K,hl,zero_mul,zero_mul,zero_mul,sub_zero,max_eq_right (sub_nonneg.mpr ht)]
    rw [splitCost,hl,zero_mul] at h₁
    linarith only [h₁,ha]
  · rw [m0,hG,hl,zero_mul]
    linarith only [h₂]
  · rw [K,hl,zero_mul,zero_mul]
    linarith only [h₃,hY]

def leftU (v : Recipe) (i l j : ℕ) := if central i l j then v.nearA else outerA
def leftW (v : Recipe) (i l j : ℕ) := if central i l j then v.nearB else outerB

/-- Original logarithmic work and storage bounds on the selected ray. -/
theorem ray_rates {D : Design} (hd : D ∈ designs) {i l j : ℕ} (hi : i ≤ l) (hl : l ≤ j) :
    let v := recipe D
    let r := selected v i l j
    let p := ofRay r
    p.Rates v (leftU v i l j) (leftW v i l j)
      (p.n * D.timeRate / rateUnit) (p.n * D.spaceRate / rateUnit) := by
  obtain ⟨_,_,ho,h⟩ := all_profiles hd hi hl
  dsimp only
  rw [← allowance_eq,← allowance_eq]
  unfold leftU leftW
  by_cases hc : central i l j
  · simp only [ite_eq_left hc] at h ⊢
    exact center_values h
  simp only [ite_eq_right hc] at h ⊢
  exact exterior_values h (ho hc).1 (ho hc).2

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.ray_rates
