import Std

/-!
# The two-element field

The base field for successive quadratic extensions has two elements.
The element one lies outside the image of x ↦ x² + x.
-/

namespace DualColoring.Binary

open Lean.Grind

inductive Bit where
  | off
  | on
  deriving DecidableEq, Inhabited, Repr

namespace Bit

def plus : Bit → Bit → Bit
  | x, off => x
  | off, on => on
  | on, on => off

def times : Bit → Bit → Bit
  | off, _ => off
  | on, x => x

def numeral : Nat → Bit
  | 0 => off
  | n + 1 => plus (numeral n) on

def power (x : Bit) : Nat → Bit
  | 0 => on
  | n + 1 => times (power x n) x

instance : Field Bit where
  add := plus
  mul := times
  natCast := ⟨numeral⟩
  ofNat n := ⟨numeral n⟩
  nsmul := ⟨fun n x => times (numeral n) x⟩
  npow := ⟨power⟩
  add_zero := by intro x; cases x <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  mul_one := by intro x; cases x <;> rfl
  one_mul := by intro x; rfl
  mul_zero := by intro x; cases x <;> rfl
  right_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_mul := by intro x; rfl
  mul_comm := by intro x y; cases x <;> cases y <;> rfl
  left_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  pow_zero := by intro x; rfl
  pow_succ := by intro x n; rfl
  neg := id
  sub := plus
  intCast := ⟨fun i => numeral i.natAbs⟩
  zsmul := ⟨fun i x => times (numeral i.natAbs) x⟩
  neg_add_cancel := by intro x; cases x <;> rfl
  sub_eq_add_neg := by intro x y; rfl
  neg_zsmul := by
    intro i x
    change times (numeral (-i).natAbs) x = times (numeral i.natAbs) x
    rw [Int.natAbs_neg]
  intCast_neg := by
    intro i
    change numeral (-i).natAbs = numeral i.natAbs
    rw [Int.natAbs_neg]
  inv := id
  div := times
  zpow := ⟨fun x i => power x i.natAbs⟩
  div_eq_mul_inv := by intro x y; rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by
    intro x hx
    cases x with
    | off => exact False.elim (hx rfl)
    | on => rfl
  zpow_zero := by intro x; rfl
  zpow_succ := by intro x n; rfl
  zpow_neg := by
    intro x n
    change power x (-n).natAbs = power x n.natAbs
    rw [Int.natAbs_neg]

end Bit

theorem bit_ct (x : Bit) : x + x = 0 := by cases x <;> rfl

theorem bit_good (x : Bit) : x * x + x ≠ 1 := by cases x <;> decide

def bitValues : List Bit := [0, 1]

theorem bitValues_size : bitValues.length = 2 := rfl

theorem bitValues_nodup : bitValues.Nodup := by decide

theorem mem_bitValues (x : Bit) : x ∈ bitValues := by
  cases x with
  | off => exact .head _
  | on => exact .tail _ (.head _)

end DualColoring.Binary
