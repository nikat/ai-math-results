import HeapBounds.NavLength

/-! The navigation cost on the whole upper tree. An affine invariant
for arbitrary incoming words recovers the scalar fixed-price sum. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false


def fee (m : ℕ) (w : Word) : ℝ :=
  1 + w.length + (1 - ph m) * lastHigh w

def total : ℕ → Pay
  | 0 => fun _ => 0
  | d+1 => fun w => fee (2^(d+6)-1) w + 2 * route (2^(d+6)-1) (total d) w

def carry (d : ℕ) : ℝ :=
  d - (2^(d+1) - d - 2) / (2^(d+6) - 1)

theorem high (d : ℕ) : ph (2^(d+6)-1) = 1 / (2^(d+7)-1) := by
  have step : 2*((2:ℕ)^(d+6)-1)+1 = 2^(d+7)-1 := by
    have h : 0 < (2:ℕ)^(d+6) := by positivity
    rw [show d+7 = d+6+1 by omega,pow_succ _ (d+6)]
    omega
  rw [ph,step,Nat.cast_sub (show 0 < (2:ℕ)^(d+7) by positivity)]
  push_cast
  rfl

theorem carry_step (d : ℕ) :
    carry (d+1) = (1 - ph (2^(d+6)-1)) * (1 + carry d) := by
  have h : 1 < (2:ℝ)^(d+6) := one_lt_pow₀ (by norm_num) (by omega)
  rw [high,carry,carry,show d+1+6 = d+6+1 by omega,show d+7 = d+6+1 by omega,
    pow_succ _ (d+6),pow_succ _ (d+1)]
  have j : 0 < (2:ℝ)^(d+6) - 1 := by linarith
  have i : 0 < (2:ℝ)^(d+6) * 2 - 1 := by linarith
  push_cast
  generalize (2:ℝ)^(d+6) = X at *
  generalize (2:ℝ)^(d+1) = Y at *
  rw [mul_comm X 2] at i ⊢
  field_simp [i.ne',j.ne']
  ring

theorem layer (d : ℕ) :
    fixedLayer (d+6) = 1 + (d:ℝ) + carry d * ph (2^(d+6)-1) := by
  have h : 1 < (2:ℝ)^(d+6) := one_lt_pow₀ (by norm_num) (by omega)
  rw [fixedLayer,high,carry]
  dsimp only
  rw [show d+6-5 = d+1 by omega,show d+7 = d+6+1 by omega,pow_succ _ (d+6),pow_succ _ (d+1)]
  have j : 0 < (2:ℝ)^(d+6) - 1 := by linarith
  have i : 0 < (2:ℝ)^(d+6) * 2 - 1 := by linarith
  push_cast
  field_simp
  ring

theorem invariant (d : ℕ) :
    total d = affine (fixed (d+5) * 2^(d+6)) d (carry d) := by
  induction d with
  | zero => funext w; norm_num [total,affine,carry,fixed]
  | succ d ih =>
    funext w
    simp only [total,ih,route_affine,fee,affine,carry_step]
    have h := fixed_delta (d+5) (by omega)
    rw [show d+5+1 = d+6 by omega, layer] at h
    rw [show d.succ+5 = d+5+1 by omega,show d.succ+6 = d+6+1 by omega,
      show fixed (d+5+1) = (1+(d:ℝ)+carry d * ph (2^(d+6)-1))/2^(d+5+2) + fixed (d+5)
        by linarith only [h],show d+5+2 = d+6+1 by omega,pow_succ _ (d+6)]
    push_cast
    field_simp
    ring

theorem normalized (d : ℕ) : total d [] / 2^(d+6) = fixed (d+5) := by
  rw [invariant]
  simp [affine,lastHigh]

#print axioms normalized

end
end HeapBounds.Upper.Nav
