module

public import OnlineTRP.Extend
import Mathlib.Tactic.Positivity.Basic

/-!
# One polynomial interval after the debt breakpoint

In the coordinate w = 1 - z the density is B/2 times p + r*w + t*w².
Subtract a nonnegative multiple of (z - z₀)*(1 - z)³ from the quartic
lower bound on the available increment. The resulting polynomial has
derivative divisible by z. All coefficients follow from the phase constants.
-/

@[expose] public section
noncomputable section
namespace OnlineTRP.Certificate

namespace Tail

def d := 1-z₀
def rate := B/(2*(B-V)*s)
def β := (B+a)*rate/2
def γ := (B+a)*rate^2/6
def δ := 503*(B+a)*rate^3/12000
def P₄ (v : ℝ) := (1-a)*v - β*v^2 - γ*v^3 - δ*v^4
def κ := (1-a+2*β*z₀-3*γ*z₀^2+4*δ*z₀^3)/(1+3*z₀)

def p := 1-a-2*β*d-3*γ*d^2-4*δ*d^3
def r := p+2*β+6*γ*d+12*δ*d^2
def t := 4*(κ-δ)

def M (w : ℝ) := p*w + r*w^2/2 + t*w^3/3
def N (w : ℝ) := M w - (p*w^2/2 + r*w^3/3 + t*w^4/4)
def F (z : ℝ) := B/2*(M d - M (1-z))
def L (z : ℝ) := B*(N d - N (1-z))

theorem coeffs : 0 < p ∧ 0 < r ∧ 0 < t ∧ p+r*d+t*d^2 < 1 ∧ 0 < κ := by
  norm_num [p,r,t,κ,β,γ,δ,rate,a,d,z₀,B,V,s]

set_option maxHeartbeats 800000 in
/-- The primitive in w agrees with the corrected quartic in the paper. -/
theorem L_eq (z : ℝ) :
    L z = B*(P₄ (z-z₀) - κ*(z-z₀)*(1-z)^3) := by
  unfold L
  rw [show z-z₀ = d-(1-z) by unfold d; ring]
  generalize 1-z = w
  norm_num [N,M,p,r,t,P₄,κ,β,γ,δ,rate,a,d,z₀,B,V,s]
  ring

set_option maxHeartbeats 800000 in
/-- Write y = 1 - w and x = y - h. After removing powers of h, the
three differences have positive constant terms and nonnegative coefficients. -/
theorem steps : ValidSteps F L z₀ 1 := by
  intro x y _ hxy hy
  obtain ⟨hp,hr,ht,_⟩ := coeffs
  have hB : 0 < B := by norm_num [B]
  obtain ⟨w,hw,rfl⟩ : ∃ w, 0 ≤ w ∧ y = 1-w := ⟨_,sub_nonneg.mpr hy,(sub_sub_cancel _ y).symm⟩
  obtain ⟨h,hh,rfl⟩ : ∃ h, 0 < h ∧ x = 1-w-h := ⟨_,sub_pos.mpr hxy,(sub_sub_cancel _ x).symm⟩
  let u := p + r*w + t*w^2
  let v := r + 2*t*w
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have mass : 0 < B/2*h*(u+v*h/2+t*h^2/3) := by positivity
  have lo : 0 < B*h^2*(u/2+v*h/6+t*h^2/12) := by positivity
  have hi : 0 < B*h^2*(u/2+v*h/3+t*h^2/4) := by positivity
  unfold u v at mass lo hi
  unfold Step F L
  rw [← sub_pos]
  simp only [← mul_sub, sub_sub_sub_cancel_left]
  unfold N M
  exact ⟨by linarith only [mass], by linarith only [lo], by linarith only [hi]⟩

set_option maxHeartbeats 1000000 in
/-- A fifth-order remainder estimate proves the constraint for
every real point, including z₀ where X z₀ is exactly the initial atom. -/
theorem debt_bound {z : ℝ} (hz : z₀ ≤ z) (hz' : z ≤ 1) :
    J₀ z + L z ≤ B*(z-z₀) := by
  have hx : 1/2 ≤ X z := by norm_num [X,B,V,z₀] at hz ⊢; linarith
  have hs := X_le hz'
  have he := Real.exp_bound' (x := (X z-1/2)/s)
    (div_nonneg (sub_nonneg.mpr hx) (by norm_num [s]))
    ((div_le_iff₀ (by norm_num [s] : 0 < s)).mpr (by linarith only [hs])) (n := 5) (by decide)
  have hc := mul_nonneg (mul_nonneg coeffs.2.2.2.2.le (sub_nonneg.mpr hz))
    (pow_nonneg (sub_nonneg.mpr hz') 3)
  have hj : J₀ z ≤ B*((z-z₀)-P₄ (z-z₀)) := by
    rw [J₀, ite_eq_left hx, D, L₀, A₀, max_eq_right (sub_nonpos.mpr hs), F₀, ite_eq_left hs, first]
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hz
    have hx' : (X (z₀+v)-1/2)/s = rate*v := by norm_num [X,rate,s,z₀,B,V]; ring
    rw [hx'] at he ⊢
    rw [add_sub_cancel_left]
    have hsmall : rate*v ≤ 1/40 := by
      norm_num [rate,s,z₀,B,V] at hz' ⊢
      linarith
    have htail := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (rate*v)^4 by positivity)
    norm_num [Finset.sum_range_succ, Nat.factorial, X,P₄,β,γ,δ,rate,a,z₀,B,V,s] at he htail ⊢
    linarith only [he, htail]
  rw [L_eq]
  linarith only [hj, mul_nonneg (show 0 ≤ B by norm_num [B]) hc]

theorem mass : 100000000041/100000000000 < 96892613987/100000000000 + F 1 := by
  norm_num [F,M,p,r,t,κ,β,γ,δ,rate,a,d,z₀,B,V,s]

end Tail

/-- The old moments, including the fresh-job test at q, are unchanged. -/
theorem polynomial {f g l m : ℝ} (hc : Good z₀ f g l m) :
    Good 1 (f + Tail.F 1) (g + Tail.F 1) (l + Tail.L 1) (m + Tail.L 1) := by
  have h₀ : z₀ < 1 := by norm_num [z₀]
  refine appendCurve hc h₀ le_rfl Tail.F Tail.L (by simp [Tail.F,Tail.d])
    (by simp [Tail.L,Tail.d]) Tail.steps (fun _ => Tail.debt_bound)
    le_rfl le_rfl le_rfl le_rfl (Or.inl (by norm_num [q,z₀]))

end OnlineTRP.Certificate
