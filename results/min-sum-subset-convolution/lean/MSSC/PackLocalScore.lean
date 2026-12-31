import MSSC.PackRepeatScore

/-! A local address of zero has its own count bound. Replacing its
score before taking the Cartesian power prevents a spurious loss
from blocks with no moving contribution. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

theorem zero_offset (n : Nat) : offset (zeroAddr n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem offset_zero_iff {n : Nat} (z : Addr n) : offset z = 0 ↔ z = zeroAddr n := by
  constructor
  · intro h
    exact ix_injective (Fin.ext (h.trans (zero_offset n).symm))
  · intro h; rw [h,zero_offset]

theorem at_zero (n : Nat) (v : Int) :
    addressSum n (fun z => if offset z = 0 then v else 0) = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (fun z : Addr n => if offset (.cons true z) = 0 then v else 0) = fun _ => 0 := by
      funext z
      have := Nat.two_pow_pos n
      rw [offset,ite_eq_right (by omega)]
    rw [addressSum,h,Suffix.sum_zero,Int.add_zero]
    exact ih

namespace Metric
variable {n t : Nat}

def special (a : Metric n) (A : Addr t → Addr n) (z : Nat) (positive : 0 < z) : Metric t where
  f := fun u => if offset u = 0 then z else a.f (A u)
  nonneg := by
    intro u
    split
    · exact Int.natCast_nonneg _
    · exact a.nonneg _
  pos := by
    apply Int.lt_of_lt_of_le _ (sum_pos _ _ _)
    · rw [zero_offset,ite_eq_left rfl]
      exact Int.natCast_pos.mpr positive
    · intro u
      split
      · exact Int.natCast_nonneg _
      · exact a.nonneg _

theorem special_eq (a : Metric n) (A : Addr t → Addr n) (z : Nat) (p : 0 < z) :
    (a.special A z p).total = nonzero (fun u => a.f (A u)) + z := by
  have eq : (a.special A z p).f = fun u =>
      a.f (A u) + (if offset u = 0 then ↑z-a.f (A (zeroAddr t)) else 0) := by
    funext u
    dsimp [special]
    by_cases h : offset u = 0
    · rw [ite_eq_left h,ite_eq_left h,(offset_zero_iff _).mp h]; omega
    · rw [ite_eq_right h,ite_eq_right h,Int.add_zero]
  rw [total,eq,Suffix.sum_add,at_zero,nonzero]
  omega

theorem special_le {a : Metric n} {A : Addr t → Addr n} (good : a.Good A)
    (zero : A (zeroAddr t) = zeroAddr n) (z : Nat) (p : 0 < z) :
    2^n * (a.special A z p).total ≤ (2^t-1)*4*a.total + 2^n*↑z := by
  rw [special_eq,Int.mul_add]
  unfold nonzero
  simp only [zero]
  exact Int.add_le_add_right good _

def constant (t : Nat) : Metric t where
  f := fun _ => 1
  nonneg := fun _ => by decide
  pos := by rw [Columns.sum_const,Int.mul_one]; exact Int.pow_pos (by decide)

theorem total_constant (t : Nat) : (constant t).total = 2^t := by
  simp [total,constant,Columns.sum_const]

end Metric
end MSSC.Edition2.Binary
