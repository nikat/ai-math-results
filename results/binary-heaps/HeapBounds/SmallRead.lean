import HeapBounds.SmallValues

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Convert the checked cross products to the signed observation table. -/

def core : Pay → Bool
  | .on | .oi1 | .oi2 | .oa1 | .oa2 => false
  | _ => true

theorem checked {i : ℕ} (h : check i = true) (z : Pay) (hz : core z = true) :
    (data i z : ℝ) = scale * pay z (unrank i) := by
  let x := unrank i
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,hz0⟩,hi1⟩,hi2⟩,hp⟩,hv0⟩,hg0⟩,hg1⟩,hg2⟩,ha1⟩,ha2⟩ := h
  have nn := exact_eq (normV x) hn
  have h0 := exact_eq (hv 0 x) hz0
  have h1 := exact_eq (hv 1 x) hi1
  have h2 := exact_eq (hv 2 x) hi2
  have p := exact_eq (pv x) hp
  have v := exact_eq (vv x) hv0
  have d0 := exact_eq (dv 0 x) hg0
  have d1 := exact_eq (dv 1 x) hg1
  have d2 := exact_eq (dv 2 x) hg2
  have w1 := exact_eq (wv 1 (x,base)) ha1
  have w2 := exact_eq (wv 2 (x,base)) ha2
  push_cast at h1 h2 d1 d2 w1 w2
  have t0 : (data i .g0 : ℝ) = scale * Gk 0 x := by
    rw [Gk,inc,sub_self,mul_zero,sub_zero,d0]
  have t1 : (data i .g1 : ℝ) = scale * Gk 1 x := by
    rw [Gk,base_one]
    linarith only [nn,d1]
  have t2 : (data i .g2 : ℝ) = scale * Gk 2 x := by
    rw [Gk,base_two]
    linarith only [nn,d2]
  change _ = _ * pay z x
  cases z with
  | normal => exact nn
  | zero => exact h0
  | inc1 =>
    rw [pay,inc]
    linarith only [h0,h1]
  | inc2 =>
    rw [pay,inc]
    linarith only [h0,h2]
  | price => exact p
  | vacancy => exact v
  | g0 => exact t0
  | g1 => exact t1
  | g2 => exact t2
  | adj1 =>
    rw [pay,adjust]
    norm_num [Serial.gap]
    linarith only [w1,t0,t1,v]
  | adj2 =>
    rw [pay,adjust]
    norm_num [Serial.gap]
    linarith only [w2,t0,t2,v]
  | on | oi1 | oi2 | oa1 | oa2 => contradiction

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
