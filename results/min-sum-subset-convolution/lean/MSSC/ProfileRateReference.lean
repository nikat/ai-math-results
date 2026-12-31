import MSSC.ProfileRateScale
import MSSC.PackAllocation

/-! A real-valued reference for rounding the actual integer allocations. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass Coordinate

def factor (i l j : ℕ) : ℝ := ((multiple i l j:ℝ) * full)⁻¹

theorem factor_pos (i l j : ℕ) : 0 < factor i l j := by
  have a := multiple_pos i l j
  have b : 0 < full := by decide
  unfold factor
  positivity

def ideal (D : Design) (i l j : ℕ) :=
  (ofRay (selected (recipe D) i l j)).times (factor i l j)

def quota (D : Design) (field : Point → ℕ) (i l j : ℕ) : ℝ :=
  (↑((i+l+j)*field (numer D i l j)) : ℝ) / divisor i l j

structure Nonnegative (p : Mass) : Prop where
  A : 0 ≤ p.A
  B : 0 ≤ p.B
  C : 0 ≤ p.C
  x : 0 ≤ p.x
  y : 0 ≤ p.y
  z : 0 ≤ p.z
  ln : 0 ≤ p.l
  t : 0 ≤ p.t
  f : 0 ≤ p.f
  n : 0 ≤ p.n

structure Reference (D : Design) (i l j : ℕ) (p : Mass) : Prop extends Nonnegative p where
  input : p.n = ((i+l+j : ℕ) : ℝ)
  one : p.p1 (recipe D) = i
  two : p.p2 (recipe D) = j
  three : p.p3 (recipe D) = l
  xf : p.x = quota D Point.x i l j
  yf : p.y = quota D Point.y i l j
  zf : p.z = quota D Point.z i l j
  tf : p.t = quota D Point.t i l j
  ff : p.f = quota D Point.eta i l j
  lf : p.l*scale = quota D Point.lam i l j
  limit : p.l*scale ≤ p.n
  prices : p.Rates (recipe D) (outerU D i l j) (outerV D i l j)
    (p.n * D.timeRate / rateUnit) (p.n * D.spaceRate / rateUnit)

variable {D : Design} {i l j : ℕ}

theorem ideal_rates (hd : D ∈ designs) (hi : i ≤ l) (hl : l ≤ j) :
    let p := ideal D i l j
    p.Rates (recipe D) (outerU D i l j) (outerV D i l j)
      (p.n * D.timeRate / rateUnit) (p.n * D.spaceRate / rateUnit) := by
  have h := (ray_rates hd hi hl).times (factor_pos i l j).le
  rw [← mul_div_assoc,← mul_assoc,← mul_div_assoc,← mul_assoc] at h
  exact h

private theorem quota_eq (hn : 0 < i+l+j) (f : Point → ℕ) :
    factor i l j * (↑(3*scale*f (numer D i l j)):ℝ) = quota D f i l j := by
  have hp := multiple_pos i l j
  have hs : 0 < scale := by decide
  unfold factor quota full
  rw [divisor_eq]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem ideal_nonnegative (D : Design) (i l j : ℕ) : Nonnegative (ideal D i l j) := by
  have hf := factor_pos i l j
  constructor <;> simp only [ideal,times,ofRay] <;> positivity

private theorem cancelFactor (i l j z : ℕ) :
    factor i l j * (↑(multiple i l j * full * z) : ℝ) = z := by
  have ha := multiple_pos i l j
  have hb : 0 < full := by decide
  unfold factor
  rw [Nat.cast_mul,Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]

set_option maxHeartbeats 800000 in
theorem reference (hd : D ∈ designs) (hi : i ≤ l) (hl : l ≤ j) (hn : 0 < i+l+j) :
    Reference D i l j (ideal D i l j) := by
  obtain ⟨_,hm,_,_⟩ := all_profiles hd hi hl
  obtain ⟨hu,hv,hw,hx,hy,hz,ht,he,hc,hn',hb⟩ := hm
  let r := selected (recipe D) i l j
  let v := recipe D
  let p := ideal D i l j
  have h1 : (ofRay r).p1 v = Lin.get r (Coordinate.p1 v) := by
    change _ = ((↑(r .A+r .x+v.h1*r .lam+r .eta):ℝ))
    push_cast
    rfl
  have h2 : (ofRay r).p2 v = Lin.get r (Coordinate.p2 v) := by
    change _ = ((↑(r .B+r .y+v.h2*r .lam):ℝ))
    push_cast
    rfl
  have h3 : (ofRay r).p3 v = Lin.get r (Coordinate.p3 v) := by
    change _ = ((↑(r .C+r .z+v.z3*r .lam):ℝ))
    push_cast
    rfl
  have heq : p.n = ((i+l+j : ℕ) : ℝ) := by
    change factor i l j*((full:ℝ)*r .count) = _
    have e : r .count = multiple i l j*(i+l+j) := hn'
    rw [e,← Nat.cast_mul,← Nat.mul_assoc,Nat.mul_comm full]
    exact cancelFactor i l j _
  refine ⟨ideal_nonnegative D i l j,heq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ideal_rates hd hi hl⟩
  · change ((ofRay r).times _).p1 v = _
    rw [times_p1,h1,show Lin.get r (Coordinate.p1 v) = _ from hu]
    exact cancelFactor _ _ _ _
  · change ((ofRay r).times _).p2 v = _
    rw [times_p2,h2,show Lin.get r (Coordinate.p2 v) = _ from hv]
    exact cancelFactor _ _ _ _
  · change ((ofRay r).times _).p3 v = _
    rw [times_p3,h3,show Lin.get r (Coordinate.p3 v) = _ from hw]
    exact cancelFactor _ _ _ _
  · simp only [ideal,times,ofRay,hx]; exact quota_eq hn _
  · simp only [ideal,times,ofRay,hy]; exact quota_eq hn _
  · simp only [ideal,times,ofRay,hz]; exact quota_eq hn _
  · simp only [ideal,times,ofRay,ht]; exact quota_eq hn _
  · simp only [ideal,times,ofRay,he]; exact quota_eq hn _
  · simp only [ideal,times,ofRay,hc]
    rw [← quota_eq hn]
    push_cast
    ring
  · change factor i l j * (r .lam : ℝ) * scale ≤ factor i l j * ((full:ℝ)*r .count)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (factor_pos i l j).le
    have hr : r .lam ≤ r .count * (3*scale) := by
      rw [show r .count = _ from hn']
      exact hb
    have ht' : r .lam * scale ≤ full * r .count := by
      refine (Nat.mul_le_mul_right scale hr).trans_eq ?_
      unfold full
      ring
    exact_mod_cast ht'

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.reference
