import HeapBounds.ShapeCost

/-!
# From the unequal routing recurrence to a digital sum

The parameter s counts the edges left on the incomplete path. At the
current node m = n+1 = 512 * 2^s * (1+x). The parameter t is the expected
number of incoming letters before the vacant fill. See second-order.md.
-/
namespace HeapBounds.ShapeCost.Path
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false

def p (x : ℝ) := 2*x/(1+x)
def ideal (x : ℝ) := (1+digit x)/(2*(1+x))

/-- At a node with s+1 edges left, the fraction of all nonroot keys in
    the perfect child. The child has 512 * 2^(s+digit x) - 1 keys. -/
def share (s : ℕ) (x : ℝ) :=
  (512*2^s*(1+digit x)-1)/(1024*2^s*(1+x)-2)

theorem p_unit {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    0 ≤ p x ∧ p x ≤ 1 := by
  unfold p
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 1+x)]
  linarith

theorem ideal_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    1/3 ≤ ideal x ∧ ideal x ≤ 2/3 := by
  have t : 0 < 2*(1+x) := by positivity
  rw [ideal, le_div_iff₀ t, div_le_iff₀ t]
  unfold digit
  split <;> constructor <;> linarith

theorem conservation {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    p x = ideal x * digit x + (1-ideal x)*p (shift x) := by
  have hy : 0 ≤ shift x := (shift_unit hx hu).1
  unfold p ideal
  field_simp
  unfold shift digit
  split <;> ring

theorem share_bounds (s : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    1/4 ≤ share s x ∧ share s x ≤ 3/4 ∧
    |share s x-ideal x| ≤ 1/(1024*2^s) := by
  have t : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
  have den : 512*2^s ≤ (1024:ℝ)*2^s*(1+x)-2 := by
    nlinarith only [t, mul_nonneg (show 0 ≤ (2:ℝ)^s by positivity) hx]
  have pos : 0 < (1024:ℝ)*2^s*(1+x)-2 := by linarith only [den,t]
  obtain ⟨lo,hi⟩ := ideal_bounds hx hu
  have dif : share s x - ideal x = (2*ideal x-1)/(1024*2^s*(1+x)-2) := by
    have c : 1024*2^s*(1+x)*ideal x = (512:ℝ)*2^s*(1+digit x) := by
      unfold ideal
      field_simp
      ring
    rw [share, div_sub' pos.ne']
    congr 1
    linarith only [c]
  have near : |share s x-ideal x| ≤ 1/(1024*2^s) := by
    rw [dif, abs_div, abs_of_pos pos, div_le_div_iff₀ pos (by positivity)]
    have h : |2*ideal x-1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [den, mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1024*2^s by positivity)]
  have small : 1/((1024:ℝ)*2^s) ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity : 0 < (1024:ℝ)*2^s)]
    linarith
  have gap := abs_le.mp (near.trans small)
  exact ⟨by linarith only [lo,gap.1], by linarith only [hi,gap.2], near⟩

/-- Path and side distances, minus d+2 for each perfect side of depth d. -/
def charge : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | s+1, x, t => 1+t + (s+digit x)*share s x*(1+t) - (s+digit x+2)
        + charge s (shift x) ((1-share s x)*(1+t))

def error (s : ℕ) (x t : ℝ) :=
  charge s x t + orbit s x - t*(s+p x)+x

theorem step (s : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (t : ℝ) :
    error (s+1) x t = error s (shift x) ((1-share s x)*(1+t)) +
      (1+t)*(share s x-ideal x)*(digit x-p (shift x)) := by
  have a := congrArg (fun y : ℝ => (1+t)*y) (conservation hx hu)
  have b : g x = 1+x-p x := by unfold g p; field_simp; ring
  have c : shift x = 2*x - digit x := rfl
  unfold error
  rw [charge, orbit, Nat.cast_succ]
  linarith only [a,b,c]

theorem error_bound (s : ℕ) {x t : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (ht : 0 ≤ t) (hv : t ≤ 3) :
    |error s x t| ≤ 3-1/2^s := by
  induction s generalizing x t with
  | zero =>
    have h := (p_unit hx hu).1
    have b : 3*p x ≤ x+2 := by
      unfold p
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1+x)]
      nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 2-x by linarith)]
    simp only [error,charge,orbit,Nat.cast_zero,pow_zero,div_one,zero_add,zero_sub]
    exact abs_le.mpr ⟨by linarith only [b,mul_le_mul_of_nonneg_right hv h],
      by linarith only [hu,mul_nonneg ht h]⟩
  | succ s ih =>
    obtain ⟨l,u,n⟩ := share_bounds s hx hu
    obtain ⟨hl,hu'⟩ := shift_unit hx hu
    have a : 0 ≤ (1-share s x)*(1+t) :=
      mul_nonneg (by linarith) (by linarith)
    have b : (1-share s x)*(1+t) ≤ 3 := by
      nlinarith only [hv,mul_nonneg (show 0 ≤ share s x-1/4 by linarith)
        (show 0 ≤ 1+t by linarith)]
    have c : |digit x-p (shift x)| ≤ 1 := by
      obtain ⟨lp,up⟩ := p_unit hl hu'
      unfold digit
      split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have v : |1+t| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [step s hx hu t]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih hl hu' a b) _).trans
    · show (3-1/(2:ℝ)^s) + 4*(1/(1024*2^s))*1 ≤ 3-1/2^(s+1)
      rw [pow_succ]
      field_simp
      linarith
    · rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul v n (abs_nonneg _) (by norm_num)) c
        (abs_nonneg _) (by positivity)

/-- The last nine digits correspond to the bounded residual tree. -/
theorem prefix_sum (m s : ℕ) :
    correction m (s+9) = orbit s (residue m (s+9)) + correction m 9 := by
  induction s with
  | zero => simp [orbit]
  | succ s ih =>
    rw [Nat.succ_add,orbit,halve,add_assoc,← ih,← (identify m (s+9+1)).2,orbit,halve,
      (identify m (s+9)).2]

theorem approximation (m s : ℕ) :
    |charge s (residue m (s+9)) 0 + correction m (s+9)| ≤ 12 := by
  obtain ⟨hl,hu⟩ := unit m (s+9)
  have h := abs_le.mp (error_bound s hl hu (le_refl 0) (by norm_num))
  unfold error at h
  rw [zero_mul,sub_zero] at h
  have a := bounds m 9
  norm_num at a
  rw [prefix_sum, abs_le]
  have b : (0:ℝ) ≤ 1/2^s := by positivity
  constructor <;> linarith only [a.1,a.2,h.1,h.2,b,hl,hu]

/-- Integer volumes are the number of keys plus one. For a complete
    tree the volume is additive over the two child trees. -/
def volume (m s : ℕ) := 2^(s+9) + m % (2^(s+9))

def side (m s : ℕ) : ℕ :=
  if residue m (s+1+9) < 1/2 then 2^(s+9) else 2^(s+1+9)

theorem start {m s : ℕ} (h : 2^(s+9) ≤ m) (u : m < 2^(s+1+9)) :
    volume m s = m := by
  rw [Nat.succ_add, pow_succ] at u
  rw [volume, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  omega

theorem volume_real (m s : ℕ) :
    (volume m s : ℝ) = 512*2^s*(1+residue m (s+9)) := by
  unfold volume residue
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem side_real (m s : ℕ) :
    (side m s : ℝ) = 512*2^s*(1+digit (residue m (s+1+9))) := by
  unfold side digit
  split <;> push_cast <;> rw [pow_add] <;> ring

theorem sizes (m s : ℕ) :
    volume m (s+1) = side m s + volume m s ∧
    share s (residue m (s+1+9)) =
      ((side m s:ℝ)-1)/((volume m (s+1):ℝ)-2) := by
  have e : (volume m (s+1) : ℝ) = (side m s:ℝ) + volume m s := by
    rw [volume_real, volume_real, side_real, ← halve m (s+9), Nat.succ_add, shift,
      pow_succ]
    ring
  refine ⟨by exact_mod_cast e,?_⟩
  rw [share,side_real,volume_real,pow_succ]
  ring

#print axioms conservation
#print axioms share_bounds
#print axioms step
#print axioms error_bound
#print axioms approximation
#print axioms start
#print axioms sizes

end
end HeapBounds.ShapeCost.Path
