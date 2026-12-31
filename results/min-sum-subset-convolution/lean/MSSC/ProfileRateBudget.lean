import MSSC.ProfileRateCharges

/-! One constant controls all eleven finite costs on the entire simplex,
independently of the scale multiplier. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample

theorem near_offset : Near (D:=D) (fun s => (↑(s.a+s.n-s.m):ℝ))
    (fun s => s.p.a+s.p.n-s.p.m) := by
  refine (Near.same fun s => ?_).trans ((near_a.add near_n).sub near_m)
  rw [Nat.cast_sub (s.m_le.trans (Nat.le_add_left ..)),Nat.cast_add]

def checks (s : Sample D) (time space : ℝ → Prop) : Prop :=
  time s.work1 ∧ time s.work2 ∧ time s.work3 ∧ time s.work4 ∧
  time s.work5 ∧ time s.work6 ∧ time s.work7 ∧
  space s.space1 ∧ space s.space2 ∧ space s.space3 ∧ space s.space4

theorem checks_mono {s : Sample D} {t u a b : ℝ → Prop}
    (ht : ∀ x, t x → u x) (ha : ∀ x, a x → b x) (h : s.checks t a) :
    s.checks u b := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
  exact ⟨ht _ h₁,ht _ h₂,ht _ h₃,ht _ h₄,ht _ h₅,ht _ h₆,ht _ h₇,
    ha _ h₈,ha _ h₉,ha _ h₁₀,ha _ h₁₁⟩

def logCap (s : Sample D) (a : ℕ) (c x : ℝ) : Prop :=
  0 < x ∧ lg x ≤ (s.n:ℝ)*a/rateUnit + c*s.error

def Uniform (P : ℝ → Sample D → Prop) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ d, c ≤ d → ∀ s, P d s

theorem Uniform.and {P Q : ℝ → Sample D → Prop} (h : Uniform P) (k : Uniform Q) :
    Uniform (fun d s => P d s ∧ Q d s) := by
  obtain ⟨a,u,e⟩ := h
  obtain ⟨b,v,f⟩ := k
  refine ⟨max a b,u.trans (le_max_left ..),fun d hd s => ?_⟩
  exact ⟨e d ((le_max_left ..).trans hd) s,f d ((le_max_right ..).trans hd) s⟩

theorem cap {f g : Sample D → ℝ} {a : ℕ} (cost : Priced f g)
    (h : ∀ s, g s ≤ s.p.n*a/rateUnit) :
    Uniform (fun c s => s.logCap a c (f s)) := by
  obtain ⟨b,hb,e⟩ := cost.near
  refine ⟨b,hb,fun d hd s => ⟨cost.pos s,?_⟩⟩
  have r := (le_abs_self _).trans ((e s).trans (mul_le_mul_of_nonneg_right hd s.error_nn))
  have v := h s
  rw [s.pn] at v
  linarith only [v,r]

theorem work1_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work1) := by
  exact cap ((((cost_A.mul cost_B).mul (Priced.bits (x:=fun s => s.b*s.phi+s.d) near_block)).mul
      cost_K).mul (Priced.bits (x:=loose) near_loose))
    (fun s => by simpa only [sub_eq_add_neg,add_assoc] using s.ref.prices.2.2.1)

theorem work2_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work2) := by
  exact cap ((((cost_task.mul cost_M).mul cost_localM).mul cost_S).mul cost_t)
    (fun s => s.ref.prices.2.2.2.1)

theorem work3_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work3) := by
  exact cap (((((cost_task.mul cost_R).mul cost_left).mul cost_S).mul cost_K).mul cost_t)
    (fun s => s.ref.prices.2.2.2.2.1)

theorem work4_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work4) := by
  exact cap ((cost_A.mul cost_B).mul (Priced.bits (x:=fun s => s.a+s.n-s.m) near_offset))
    (fun s => by simpa only [sub_eq_add_neg,add_assoc] using s.ref.prices.2.2.2.2.2.1)

theorem work5_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work5) := by
  exact cap ((((cost_task.mul (Priced.base (x:=mp) near_mp (a:=5/2) (by norm_num))).mul
      (Priced.bits (x:=d) near_d)).mul cost_right).mul cost_t)
    (fun s => s.ref.prices.2.2.2.2.2.2.1)

theorem work6_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work6) := by
  exact cap (cost_task.mul cost_C)
    (fun s => s.ref.prices.2.2.2.2.2.2.2.1)

theorem work7_cap : Uniform (D:=D) (fun c s => s.logCap D.timeRate c s.work7) := by
  exact cap (cost_task.mul (Priced.bits (x:=fun s => s.n+s.k0) near_last))
    (fun s => by simpa only [sub_eq_add_neg,add_assoc] using s.ref.prices.2.2.2.2.2.2.2.2.1)

theorem space1_cap : Uniform (D:=D) (fun c s => s.logCap D.spaceRate c s.space1) := by
  exact cap (cost_C.mul cost_Q)
    (fun s => s.ref.prices.2.2.2.2.2.2.2.2.2.1)

theorem space2_cap : Uniform (D:=D) (fun c s => s.logCap D.spaceRate c s.space2) := by
  exact cap (Priced.bits (x:=fun s => s.b*s.phi+s.d+s.k0) near_storage)
    (fun s => s.ref.prices.2.2.2.2.2.2.2.2.2.2.1)

theorem space3_cap : Uniform (D:=D) (fun c s => s.logCap D.spaceRate c s.space3) := by
  exact cap (Priced.base (x:=mp) near_mp (a:=3) (by norm_num))
    (fun s => s.ref.prices.2.2.2.2.2.2.2.2.2.2.2.1)

theorem space4_cap : Uniform (D:=D) (fun c s => s.logCap D.spaceRate c s.space4) := by
  exact cap (Priced.bits (x:=fun s => s.n+s.k0) near_last)
    (fun s => s.ref.prices.2.2.2.2.2.2.2.2.2.2.2.2)

theorem finite_log_bounds (D : Design) :
    Uniform (D:=D) (fun c s => s.checks (s.logCap D.timeRate c) (s.logCap D.spaceRate c)) :=
  work1_cap.and (
    work2_cap.and (
    work3_cap.and (
    work4_cap.and (
    work5_cap.and (
    work6_cap.and (
    work7_cap.and (
    space1_cap.and (
    space2_cap.and (
    space3_cap.and (space4_cap))))))))))

end Sample

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.finite_log_bounds
