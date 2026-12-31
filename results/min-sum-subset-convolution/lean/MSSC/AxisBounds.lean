import MSSC.FlowScaled
import MSSC.MovingBound

/-! Every permutation uses the same magnitude allowance. The current
minimum is the sum of two attained prefixes, even at level zero. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k : Nat} {f g h : Table n} {m : Mem}

private theorem mask_pair (u : Fin n → Bool) :
    (mask u).val + (mask (fun i => !u i)).val + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i => u i.succ)
    simp only [mask]
    rw [Nat.pow_succ]
    rcases Bool.eq_false_or_eq_true (u 0) with eq|eq <;> simp [eq] <;> omega

theorem complement_val (i : Index n) : (complement i).val = 2^n-1-i.val := by
  have eq := mask_pair (fun j : Fin n => i.val.testBit j.val)
  have orig : mask (fun j : Fin n => i.val.testBit j.val) = i :=
    index_ext (fun _ => mask_bit _ _)
  rw [orig] at eq
  unfold complement
  omega

def minima (n : Nat) (m : Mem) : Table n := fun i => m (recordAddr n i.val)

theorem minima_bound (scaled : Scale.Scaled β k f g m) (hk : k ≤ β) (i : Index n) :
    0 ≤ minima n m i ∧ minima n m i < 2^(β+2) := by
  obtain ⟨a,_,eq⟩ := (scaled.minima i).1
  have l := signedPrefix_bound β f k a
  have r := signedPrefix_bound β g k (other i a)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have cast (j : Nat) : (2 : Int)^j = ↑((2 : Nat)^j) := by rw [Int.natCast_pow]; rfl
  rw [cast] at l r
  change Refine.pref β k f a + Refine.pref β k g (other i a) = minima n m i at eq
  rw [←eq,Refine.pref,Refine.pref,cast,Nat.pow_succ,Nat.pow_succ]
  omega

private theorem prefix_bound (β : Nat) (f : Table n) {i : Nat} (le : i ≤ β+2) (a : Index n) :
    (prefixValue (signedDigits β f) i a).natAbs ≤ 2^(β+2) := by
  have bound := signedPrefix_bound β f i a
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) le
  rw [show (2:Int)^i = ↑((2:Nat)^i) by rw [Int.natCast_pow]; rfl] at bound
  omega

theorem word_bound (hk : k ≤ β) (f : Table n) (i : Index n) :
    (Scale.word β k f i).natAbs ≤ 2^(β+2) :=
  prefix_bound β f (i:=k+1) (by omega) i

theorem roleValue_bound (f g : Table n) (hk : k ≤ β) (hh : ∀ i, 0 ≤ h i ∧ h i < 2^(β+2))
    (j : Tint) (i : Index n) :
    (roleValue β f g k h j i).natAbs ≤ 2^(β+2) := by
  have all : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases all with rfl | rfl | rfl
  · exact prefix_bound β f (i:=k) (by omega) i
  · exact prefix_bound β g (i:=k) (by omega) i
  · change (-h (complement i)).natAbs ≤ _
    have bound := hh (complement i)
    rw [show (2:Int)^(β+2) = ↑((2:Nat)^(β+2)) by rw [Int.natCast_pow]; rfl] at bound
    omega

theorem shift_bound {v : Table n} (i : Index n) (small : (v i).natAbs ≤ 2^(β+2)) :
    (shiftedValue β v i).natAbs ≤ 2^(n+β+6) := by
  have le : (v i).natAbs ≤ 2^(n+β+5) :=
    Nat.le_trans small (Nat.pow_le_pow_right (by decide) (by omega))
  have mask : ((2:Int)^(β+5)*(i.val:Int)).natAbs ≤ 2^(n+β+5) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      show n+β+5 = β+5+n by omega,Nat.pow_add 2 (β+5) n]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt i.isLt)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add le mask)

variable (f g) (hk : k ≤ β) (hh : ∀ i, 0 ≤ h i ∧ h i < 2^(β+2)) (r : Roles) (i : Index n)

include hk hh in
theorem roleX_bound : (roleX β f g k h r i).natAbs ≤ 2^(β+2) :=
  roleValue_bound f g hk hh _ _

include hk hh in
theorem roleY_bound : (roleY β f g k h r i).natAbs ≤ 2^(β+2) :=
  roleValue_bound f g hk hh _ _

include hk hh in
theorem roleZ_bound : (roleZ β f g k h r i).natAbs ≤ 2^(β+2) := by
  rw [roleZ,Int.natAbs_neg]
  exact roleValue_bound f g hk hh _ _

include hk hh in
theorem shiftedX_bound : (shiftedValue β (roleX β f g k h r) i).natAbs ≤ 2^(n+β+6) :=
  shift_bound i (roleX_bound f g hk hh r i)

include hk hh in
theorem shiftedY_bound : (shiftedValue β (roleY β f g k h r) i).natAbs ≤ 2^(n+β+6) :=
  shift_bound i (roleY_bound f g hk hh r i)

include hk hh in
theorem shiftedZ_bound : (shiftedValue β (roleZ β f g k h r) i).natAbs ≤ 2^(n+β+6) :=
  shift_bound i (roleZ_bound f g hk hh r i)

end MSSC.RAM.Flow.AxisK
