import MSSC.RoleValues
import MSSC.Select

/-!
Mask shifts separate moving donors. No consistency assumption on the
three class masks is needed to bound their signed value or to bound
the bit length of the shifted residual.
-/
namespace MSSC.Covering
variable {n : Nat}

theorem signedPrefix_bound (β : Nat) (f : Table n) (k : Nat) (a : Index n) :
    0 ≤ prefixValue (signedDigits β f) k a ∧ prefixValue (signedDigits β f) k a < 2^k := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have digit : IsDigit (signedDigits β f k a) := digitAtBound (β+1) (f a + 2^β) k
    rw [prefixValue,Int.pow_succ]
    unfold IsDigit at digit
    omega

variable (β : Nat) (f g : Table n) (k : Nat) (h : Table n)

/-- Even for a moving term, exactly one copy of each original role
occurs. Their arguments need not describe a legal cut. -/
theorem roleResidual_components (r : Roles) (L R T : Index n) :
    ∃ a b s : Index n, roleResidual β f g k h r L R T =
      prefixValue (signedDigits β f) k a + prefixValue (signedDigits β g) k b - h s := by
  let arg : Tint → Index n := fun j => if j = 0 then L else if j = 1 then R else complement T
  refine ⟨arg (r.tof 0),arg (r.tof 1),complement (arg (r.tof 2)),?_⟩
  have eq := r.sum_inv fun i => roleValue β f g k h i (arg (r.tof i))
  simp only [r.right] at eq
  rw [roleResidual,roleX,roleY,roleZ,Int.sub_eq_add_neg,Int.neg_neg,Int.sub_eq_add_neg]
  exact eq

variable (r : Roles) (L R T : Index n)
variable (hk : k ≤ β) (hh : ∀ i, 0 ≤ h i ∧ h i < 2^(β+2))

include hk hh in
theorem roleResidual_bound :
    (roleResidual β f g k h r L R T).natAbs < 2^(β+3) := by
  obtain ⟨a,b,s,e⟩ := roleResidual_components β f g k h r L R T
  rw [e]
  have pa := signedPrefix_bound β f k a
  have pb := signedPrefix_bound β g k b
  have ps := hh s
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have cast (j : Nat) : (2 : Int)^j = ↑((2 : Nat)^j) := by rw [Int.natCast_pow]; rfl
  rw [cast] at pa pb ps
  rw [Nat.pow_succ,Nat.pow_succ] at ps
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  omega

private theorem shift_zero_iff (u v : Int) (bound : u.natAbs < 2^(β+3)) :
    u + 2^(β+5) * v = 0 ↔ v = 0 ∧ u = 0 := by
  constructor
  · intro hz
    have small := congrArg Int.natAbs (Int.neg_eq_of_add_eq_zero hz)
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow] at small
    change u.natAbs = 2^(β+5) * v.natAbs at small
    by_cases hv : v = 0
    · exact ⟨hv,by simpa [hv] using hz⟩
    · have le := Nat.mul_le_mul_left (2^(β+5)) (Int.natAbs_pos.mpr hv)
      have pw : 2^(β+3) ≤ 2^(β+5) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · rintro ⟨rfl,rfl⟩
    simp

include hk hh in
theorem shiftedResidual_zero_iff :
    shiftedResidual β f g k h r L R T = 0 ↔
      L.val + R.val = T.val ∧ roleResidual β f g k h r L R T = 0 := by
  rw [shiftedResidual_eq,shift_zero_iff β _ _ (roleResidual_bound β f g k h r L R T hk hh)]
  omega

private theorem shift_magnitude :
    (2^(β+5) * ((L.val : Int) + R.val - T.val)).natAbs < 2^(n+β+6) := by
  have mask : ((L.val : Int) + R.val - T.val).natAbs < 2^(n+1) := by
    have hl : L.val < 2^n := L.isLt
    have hr : R.val < 2^n := R.isLt
    have ht : T.val < 2^n := T.isLt
    rw [Nat.pow_succ]
    omega
  rw [Int.natAbs_mul,Int.natAbs_pow,show n+β+6 = (β+5)+(n+1) by omega,Nat.pow_add 2 (β+5)]
  exact Nat.mul_lt_mul_of_pos_left mask (Nat.two_pow_pos (β+5))

include hk hh in
theorem shiftedResidual_bound :
    (shiftedResidual β f g k h r L R T).natAbs < 2^(n+β+7) := by
  rw [shiftedResidual_eq]
  apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
  have raw := roleResidual_bound β f g k h r L R T hk hh
  have small : 2^(β+3) ≤ 2^(n+β+6) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_lt_add (Nat.lt_of_lt_of_le raw small) (shift_magnitude β L R T)

def roleEvent (weight : Nat) : Select.Event where
  x := shiftedValue β (roleX β f g k h r) L
  y := shiftedValue β (roleY β f g k h r) R
  z := shiftedValue β (roleZ β f g k h r) T
  weight := weight

include hk hh in
theorem roleEvent_small (weight : Nat)
    (bad : L.val + R.val ≠ T.val ∨ roleResidual β f g k h r L R T ≠ 0) :
    Select.Small (n+β+7) (roleEvent β f g k h r L R T weight) := by
  refine ⟨?_,shiftedResidual_bound β f g k h r L R T hk hh⟩
  intro hz
  obtain ⟨pair,zero⟩ := (shiftedResidual_zero_iff β f g k h r L R T hk hh).mp hz
  exact bad.elim (fun ne => ne pair) (fun ne => ne zero)

include hk hh in
theorem movingEvent_small (weight : Nat) {E I : Nat}
    (pairing : L.val + R.val + I = T.val + E) (moving : E ≠ I) :
    Select.Small (n+β+7) (roleEvent β f g k h r L R T weight) :=
  roleEvent_small β f g k h r L R T hk hh weight (.inl (by omega))

end MSSC.Covering
